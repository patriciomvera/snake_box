import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s27777 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109962102112296) (lf 57349) (lf 57349)) (node (lf 8707709976289488437388) (lf 954875276826345502) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027423944) (lf 139651667968076) (lf 14027423944) (lf 14027423944)) (node (lf 140204444672243) (lf 738668410120208398) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 13356032135) (lf 954873077803057187) (lf 13356032135) (lf 13356032135)) (node (lf 100617327796375) (lf 139646433230888) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820749) (lf 1130511268139532302) (lf 6241820749) (lf 6241820749)) (node (lf 3219847) (lf 738672808166719510) (lf 3219847) (lf 3219847))) (node (node (lf 10182981059645083369476) (lf 819749693805658128) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 8523341879) (lf 7896125293534955274286) (lf 8523341879) (lf 8523341879)) (node (lf 7047274535) (lf 1130531062167699512) (lf 7047274535) (lf 7047274535)) (node (lf 3391803) (lf 8707755005684329529380) (lf 3391803) (lf 3391803))) (node (node (lf 88255274378863047984037892) (lf 16643784720) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874309) (lf 1117004869988352054) (lf 57729796874309) (lf 57729796874309)) (node (lf 17114718439) (lf 7674674271766769500168) (lf 17114718439) (lf 17114718439)) (node (lf 3309943) (lf 140749837828152) (lf 3309943) (lf 3309943)))) (node (node (node (lf 1335431) (lf 94568939257900) (lf 1335431) (lf 1335431)) (node (lf 131403384938639) (lf 136353803845662) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295802005) (lf 16644751446) (lf 14295802005) (lf 14295802005)) (node (lf 9372063017957968232630) (lf 882802293517877262) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1006739467) (lf 14227767363) (lf 1006739467) (lf 1006739467)) (node (lf 1405154423445291048) (lf 100067101294636) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 17047478486) (lf 1130538756333289492) (lf 17047478486) (lf 17047478486)) (node (lf 3326217) (lf 882802294054748182) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 1135002771930857488) (lf 1237015) (lf 1237015)) (node (lf 614467) (lf 1144009971320225838) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 138001997561926) (lf 15503777959) (lf 15503777959)) (node (lf 3227975) (lf 9076843009546522525732) (lf 3227975) (lf 3227975))) (node (node (lf 100617059360903) (lf 900814488306286622) (lf 100617059360903) (lf 100617059360903)) (node (lf 114912455598217) (lf 918844280247222336) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906709681) (lf 140746615881736) (lf 15906709681) (lf 15906709681)) (node (lf 3539327) (lf 1153030368606601272) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4630814725) (lf 819754099167117364) (lf 4630814725) (lf 4630814725)) (node (lf 16308920467) (lf 900819985864507432) (lf 16308920467) (lf 16308920467)) (node (lf 999917328870719638) (lf 1130480481410842632) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1040507) (lf 9076689875064563744782) (lf 1040507) (lf 1040507))) (node (node (lf 13758734477) (lf 963886881576763476) (lf 13758734477) (lf 13758734477)) (node (lf 94905178124558540946620442) (lf 9298077842039919706156) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925349) (lf 1130511269615927332) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 7305658340891777351716) (lf 3440927) (lf 3440927))) (node (node (lf 1237141) (lf 136351656099856) (lf 1237141) (lf 1237141)) (node (lf 125908377215173) (lf 112162266251316) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449976939) (lf 17180876888) (lf 7449976939) (lf 7449976939)) (node (lf 3342681) (lf 8560118003799113007142) (lf 3342681) (lf 3342681))) (node (node (lf 57728185999369) (lf 1135002771930857502) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928820162629) (lf 2031680) (lf 59928820162629) (lf 59928820162629)) (node (lf 1990867) (lf 9076536751577721241612) (lf 1990867) (lf 1990867)) (node (lf 138546786885648) (lf 8560226107782356140102) (lf 138546786885648) (lf 138546786885648)))) (node (node (node (lf 4764803079) (lf 1144021519950659638) (lf 4764803079) (lf 4764803079)) (node (lf 1499191) (lf 1135017065582231592) (lf 1499191) (lf 1499191)) (node (lf 104576584825608356753915930) (lf 1130493675819008012) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358953199) (lf 792724803814735892) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 9346855575561) (lf 4295213072) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094074925) (lf 810743596881182766) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 1130538757541249062) (lf 7315693637) (lf 7315693637)) (node (lf 3440941) (lf 7231952429390097743908) (lf 3440941) (lf 3440941))) (node (node (lf 10551816850382935736334) (lf 954875276826345488) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 963880284776317062) (lf 1144013269855109172) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 130307900154029) (lf 7674584199774221926408) (lf 130307900154029) (lf 130307900154029)) (node (lf 3211625) (lf 936839987864404006) (lf 3211625) (lf 3211625))) (node (node (lf 11068532857727317475340) (lf 136351656099870) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121509793800333) (lf 13422559304) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980418773) (lf 6051207674188580175886) (lf 16980418773) (lf 16980418773)) (lf 1597470)))) (node (node (node (node (lf 90119) (lf 1335336) (lf 90119) (lf 90119)) (node (lf 11142328842320922066958) (lf 1135019264605519902) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 14295916691) (lf 9371900864724097204300) (lf 14295916691) (lf 14295916691)) (node (lf 140204444672215) (lf 792724803412082702) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 40133315338247) (lf 963880284506996808) (lf 40133315338247) (lf 40133315338247)) (node (lf 135801968320663) (lf 783720897457799212) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810645) (lf 140754333843470) (lf 1810645) (lf 1810645)) (node (lf 3318163) (lf 9076536757075279380502) (lf 3318163) (lf 3318163))) (node (node (lf 14295408787) (lf 11543085072) (lf 14295408787) (lf 14295408787)) (node (lf 12819292335) (lf 9371864819434403758126) (lf 12819292335) (lf 12819292335)) (node (lf 7986798663) (lf 140754334187576) (lf 7986798663) (lf 7986798663)) (node (lf 3408193) (lf 936838888352776228) (lf 3408193) (lf 3408193))) (node (node (lf 125905692565637) (lf 139654620758032) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 117659958689846) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203773452463) (lf 7674728314962298044424) (lf 140203773452463) (lf 140203773452463)) (node (lf 3219847) (lf 1044943977013116998) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597579) (lf 1135001675037114412) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715651726) (lf 138555109113886) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 48934106488855) (lf 16912449632) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018103) (lf 1044931880103510030) (lf 17249018103) (lf 17249018103))) (node (node (lf 13624254603) (lf 1597536) (lf 13624254603) (lf 13624254603)) (node (lf 16711622839) (lf 954857684640202796) (lf 16711622839) (lf 16711622839)) (node (lf 1585320401457348696) (lf 138000521674774) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244303) (lf 1044931880640380950) (lf 3244303) (lf 3244303))) (node (node (lf 47832447049751) (lf 12080021520) (lf 47832447049751) (lf 47832447049751)) (node (lf 1663171) (lf 7527091336166825705524) (lf 1663171) (lf 1663171)) (node (lf 1621353597059760168) (lf 1130538759688732742) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3293515) (lf 828759099599945766) (lf 3293515) (lf 3293515))) (node (node (lf 1035923583015338118) (lf 94564442800158) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 936859236700815496) (lf 136352864206912) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17248886993) (lf 792711609138135052) (lf 17248886993) (lf 17248886993)) (node (lf 10939072528) (lf 7674737355146901635140) (lf 10939072528) (lf 10939072528)))) (node (node (node (lf 13221568645) (lf 98966986031156) (lf 13221568645) (lf 13221568645)) (node (lf 93089501971846011145191444) (lf 136351656099880) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9076798001593970114710) (lf 138000521560072) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 6051207677487115059220) (lf 2056427) (lf 2056427))) (node (node (lf 25839664226315) (lf 1135023667417153620) (lf 25839664226315) (lf 25839664226315)) (node (lf 2056381) (lf 16644407340) (lf 2056381) (lf 2056381)) (node (lf 1925351) (lf 1130531060825522212) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 8707610890496253411364) (lf 3195173) (lf 3195173))) (node (node (lf 1515671) (lf 112155286831120) (lf 1515671) (lf 1515671)) (node (lf 8412634141899923931268) (lf 9298077846437966217268) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040943819) (lf 1130538761970434152) (lf 16040943819) (lf 16040943819)) (node (lf 3318163) (lf 7674728331454972461094) (lf 3318163) (lf 3318163))) (node (node (lf 7181017131) (lf 918833285130780702) (lf 7181017131) (lf 7181017131)) (node (lf 100344827939109294114947140) (lf 1135023662652096576) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16309182643) (lf 96766419206156) (lf 16309182643) (lf 16309182643)) (node (lf 95668450738206) (lf 9076861042636729712710) (lf 95668450738206) (lf 95668450738206)))) (node (node (node (lf 2617434119) (lf 548928) (lf 2617434119) (lf 2617434119)) (node (lf 65424767508519) (lf 136353132675112) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056413) (lf 1130511268005314572) (lf 2056413) (lf 2056413)) (node (lf 9445881521099734106302) (lf 8560036929110215540756) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1224988445433233416) (lf 6442696720) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1548469) (lf 100067235512366) (lf 1548469) (lf 1548469)) (node (lf 15638241477) (lf 138001998282822) (lf 15638241477) (lf 15638241477)) (node (lf 3195187) (lf 8560118002699601379364) (lf 3195187) (lf 3195187))) (node (node (lf 303139) (lf 1144026463994478608) (lf 303139) (lf 303139)) (node (lf 1646665) (lf 12214337590) (lf 1646665) (lf 1646665)) (node (lf 16980484301) (lf 792724803009429512) (lf 16980484301) (lf 16980484301)) (node (lf 3342697) (lf 9076734924254977064998) (lf 3342697) (lf 3342697))) (node (node (lf 95119232770189) (lf 524318) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 7896161336625625464904) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135043461781422260) (lf 7305586271203111387150) (lf 1135043461781422260) (lf 1135043461781422260)) (lf 13087014942)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939531304) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105015240155303) (lf 786462) (lf 105015240155303) (lf 105015240155303)) (node (lf 48933972369429) (lf 1135043459230433356) (lf 48933972369429) (lf 48933972369429)) (node (lf 136905775308983) (lf 7674593210272011567118) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 79791760605864921497911300) (lf 13691805772) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 9076626847213796245654) (lf 783720899605282860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 1130504671472320532) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 7305658333195195957270) (lf 3482023) (lf 3482023))) (node (node (lf 1482901) (lf 1135001672419213328) (lf 1482901) (lf 1482901)) (node (lf 1441187619047702584) (lf 16644423726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577798375) (lf 107760394633284) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 9076734923155465437220) (lf 3547567) (lf 3547567))) (node (node (lf 1026919682161262724) (lf 4295295006) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333745161) (lf 139650191573046) (lf 57730333745161) (lf 57730333745161)) (node (lf 17248936169) (lf 7674737322161552801800) (lf 17248936169) (lf 17248936169)) (node (lf 3441021) (lf 114361021169744) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1409359877) (lf 918829992434565166) (lf 1409359877) (lf 1409359877)) (node (lf 11879694508) (lf 900814488306286632) (lf 11879694508) (lf 11879694508)) (node (lf 135804116164807) (lf 139654889193596) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956299961) (lf 7674674275065304383502) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1155085) (lf 16912449571) (lf 1155085) (lf 1155085)) (node (lf 499755) (lf 7527172396562072010796) (lf 499755) (lf 499755)) (node (lf 843877) (lf 137998776336406) (lf 843877) (lf 843877)) (node (lf 3195157) (lf 7674737329858134196246) (lf 3195157) (lf 3195157))) (node (node (lf 10256777044239291965446) (lf 1135006070465789968) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 55531042086981) (lf 9297978767246163886132) (lf 55531042086981) (lf 55531042086981)) (node (lf 1621353596925313064) (lf 1130533262801600592) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3244369) (lf 96768164036646) (lf 3244369) (lf 3244369))) (node (node (lf 22542605918217) (lf 819750793317302302) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044949476249731208) (lf 954875276826345536) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1153052362330144976) (lf 6125057699778824273932) (lf 1153052362330144976) (lf 1153052362330144976)) (node (lf 10939269136) (lf 936856480538820676) (lf 10939269136) (lf 10939269136)))) (node (node (node (lf 11074183301) (lf 900819991971561526) (lf 11074183301) (lf 11074183301)) (node (lf 99517816152213) (lf 6442975272) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549287205854937160) (lf 1130517864806744072) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1711436586065559612) (lf 6789140490831622602772) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 9961448974183116652550) (lf 139648916504672) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466539) (lf 9298113870836938735660) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 1130504672680280102) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 828759099465728036) (lf 3162407) (lf 3162407))) (node (node (lf 12416360585) (lf 16643522576) (lf 12416360585) (lf 12416360585)) (node (lf 12027736550504451858498) (lf 16644472884) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 68726792478765) (lf 140754334613612) (lf 68726792478765) (lf 68726792478765)) (node (lf 3490145) (lf 8781532975879558823974) (lf 3490145) (lf 3490145))) (node (node (lf 15772000427) (lf 1135006070465789982) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114897932) (lf 139646433230912) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16980533461) (lf 1153035863212032012) (lf 16980533461) (lf 16980533461)) (node (lf 107214597963806) (lf 9076861048134287851600) (lf 107214597963806) (lf 107214597963806)))) (node (node (node (lf 10134560903) (lf 138549404860480) (lf 10134560903) (lf 10134560903)) (node (lf 65424633159703) (lf 786472) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 1130531059214909452) (lf 1728715) (lf 1728715)) (node (lf 141304359002361) (lf 1153035863748902932) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 12013707411) (lf 98959536488464) (lf 12013707411) (lf 12013707411)) (node (lf 2072765) (lf 954858784151830574) (lf 2072765) (lf 2072765)) (node (lf 15906676901) (lf 138004548419692) (lf 15906676901) (lf 15906676901)) (node (lf 3359031) (lf 7305793448880598712356) (lf 3359031) (lf 3359031))) (node (node (lf 1351843) (lf 2031632) (lf 1351843) (lf 1351843)) (node (lf 40136939708425) (lf 1135007169977516086) (lf 40136939708425) (lf 40136939708425)) (node (lf 139104127393965) (lf 1153012773199069192) (lf 139104127393965) (lf 139104127393965)) (node (lf 3162479) (lf 140748629147686) (lf 3162479) (lf 3162479))) (node (node (lf 130304007577741) (lf 138546787123230) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1135043458961997896) (lf 1712209) (lf 1712209)) (node (lf 1135043460841767092) (lf 8781325797102559870990) (lf 1135043460841767092) (lf 1135043460841767092)) (lf 138551552344094)))) (node (node (node (node (lf 1335429) (lf 138549404860456) (lf 1335429) (lf 1335429)) (node (lf 131403519221903) (lf 116554675683358) (lf 131403519221903) (lf 131403519221903)) (node (lf 14295916741) (lf 16644735060) (lf 14295916741) (lf 14295916741)) (node (lf 140204310323383) (lf 8781397854696597929998) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 13490004103) (lf 112163273048140) (lf 13490004103) (lf 13490004103)) (node (lf 35737953558581) (lf 810742497369554988) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523604055) (lf 137998642118676) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 8781397859094644441110) (lf 3211529) (lf 3211529))) (node (node (lf 14295670933) (lf 900815587817930768) (lf 14295670933) (lf 14295670933)) (node (lf 175926223028280) (lf 9371900848231422787630) (lf 175926223028280) (lf 175926223028280)) (node (lf 16040911047) (lf 1130534361507938372) (lf 16040911047) (lf 16040911047)) (node (lf 3260741) (lf 1071946878650351652) (lf 3260741) (lf 3260741))) (node (node (lf 88858040197222780681601030) (lf 138546786926622) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035271) (lf 136351656443958) (lf 128107132035271) (lf 128107132035271)) (node (lf 17248936113) (lf 936823495189987336) (lf 17248936113) (lf 17248936113)) (node (lf 3359103) (lf 7305793459875714990136) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483134469) (lf 136351119163427) (lf 2483134469) (lf 2483134469)) (node (lf 12148170899) (lf 95663954444328) (lf 12148170899) (lf 12148170899)) (node (lf 122609976533143) (lf 9372081013107238862932) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712016057) (lf 891790797451083790) (lf 16712016057) (lf 16712016057))) (node (node (lf 11610988683) (lf 17046986878) (lf 11610988683) (lf 11610988683)) (node (lf 516139) (lf 112161729380396) (lf 516139) (lf 516139)) (node (lf 827427) (lf 140754333909014) (lf 827427) (lf 827427)) (node (lf 3277079) (lf 9076861016248450646038) (lf 3277079) (lf 3277079))) (node (node (lf 14429642887) (lf 918834384642424848) (lf 14429642887) (lf 14429642887)) (node (lf 97926681115941660810297348) (lf 98962489475124) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712016101) (lf 138004279394392) (lf 16712016101) (lf 16712016101)) (node (lf 3539285) (lf 140749300875302) (lf 3539285) (lf 3539285))) (node (node (lf 57727112241161) (lf 954858784151683102) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053954476615417994) (lf 1144026463994478656) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1153052362061512880) (lf 7305649320498383061004) (lf 1153052362061512880) (lf 1153052362061512880)) (node (lf 548880) (lf 140750642413636) (lf 548880) (lf 548880)))) (node (node (node (lf 1105927) (lf 107214598307894) (lf 1105927) (lf 1105927)) (node (lf 12416622757) (lf 954873077803057192) (lf 12416622757) (lf 12416622757)) (node (lf 761931) (lf 1130534357481406472) (lf 761931) (lf 761931)) (node (lf 9445872513899808129212) (lf 738671708655091732) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 9597698182) (lf 94560953024528) (lf 9597698182) (lf 9597698182)) (node (lf 1548349) (lf 1144008871808598060) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 137999850078246) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 96768029818916) (lf 3326247) (lf 3326247))) (node (node (lf 1220749) (lf 109957605818384) (lf 1220749) (lf 1220749)) (node (lf 12027736550504384708614) (lf 9298113875234985246772) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484331) (lf 792711608869699592) (lf 16980484331) (lf 16980484331)) (node (lf 3195235) (lf 8560181054193896308774) (lf 3195235) (lf 3195235))) (node (node (lf 1417261) (lf 918834384642424862) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 7822338331533634011208) (lf 121510062301381) (lf 121510062301381)) (node (lf 16980582581) (lf 6051198666989325418510) (lf 16980582581) (lf 16980582581)) (node (lf 109964249595934) (lf 9076870070726705397868) (lf 109964249595934) (lf 109964249595934)))) (node (node (node (lf 11208351879) (lf 918844280247222339) (lf 11208351879) (lf 11208351879)) (node (lf 105015777091751) (lf 136353669611560) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810525) (lf 738668406630473742) (lf 1810525) (lf 1810525)) (node (lf 141304291885304) (lf 6789140491931134230550) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 46732801122309) (lf 327696) (lf 46732801122309) (lf 46732801122309)) (node (lf 4362592287) (lf 7527172397661583638574) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 1130511270958104632) (lf 1892455) (lf 1892455)) (node (lf 3211577) (lf 9076680879959936892964) (lf 3211577) (lf 3211577))) (node (node (lf 1351717) (lf 136353669611536) (lf 1351717) (lf 1351717)) (node (lf 57730333745223) (lf 1117002670965063734) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503584176538450182190) (lf 1044931879700856840) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3309935) (lf 891813893100847160) (lf 3309935) (lf 3309935))) (node (node (lf 8707709976289488486564) (lf 136352864206878) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53331750363153) (lf 117661435084876) (lf 53331750363153) (lf 53331750363153)) (node (lf 65428660084791) (lf 6789140487533087719438) (lf 65428660084791) (lf 65428660084791)) (lf 95668450738216))))) (node (node (node (node (node (lf 90117) (lf 109964249595944) (lf 90117) (lf 90117)) (node (lf 1433647) (lf 963882476215304222) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 954875277631717452) (lf 5839167571) (lf 5839167571)) (node (lf 136905775538391) (lf 8560027918612425900046) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 7305658333200028598407) (lf 954873085252239432) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 135801968418983) (lf 138555109113896) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369941) (lf 1130512367651176462) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 8560027923010472411158) (lf 3260675) (lf 3260675))) (node (node (lf 1243039680132456452) (lf 94562295316496) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 4228243487) (lf 918829987938271278) (lf 4228243487) (lf 4228243487)) (node (lf 7986864231) (lf 1130533261190987832) (lf 7986864231) (lf 7986864231)) (node (lf 3506491) (lf 8781541981979301953572) (lf 3506491) (lf 3506491))) (node (node (lf 88255274414891845003001860) (lf 138546787385360) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120437257) (lf 9298077847537477845046) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911023) (lf 8560117987306438590472) (lf 16040911023) (lf 16040911023)) (node (lf 3342711) (lf 891820490170613828) (lf 3342711) (lf 3342711)))) (node (node (node (lf 1597575) (lf 11544059948) (lf 1597575) (lf 1597575)) (node (lf 7010555477762724118670) (lf 1144031961552699422) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 990909030104334484) (lf 138552827412566) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9150697582724241866934) (lf 891809492772634638) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5033271307) (lf 14362001475) (lf 5033271307) (lf 5033271307)) (node (lf 1405158271937331240) (lf 819749696624312364) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 53332690018385) (lf 140754333892628) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195149) (lf 891809493309505558) (lf 3195149) (lf 3195149))) (node (node (lf 30238650327059) (lf 1144009971319816208) (lf 30238650327059) (lf 30238650327059)) (node (lf 680003) (lf 1144050656471924782) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 1130531063107223622) (lf 1908841) (lf 1908841)) (node (lf 3260743) (lf 1153049058962374692) (lf 3260743) (lf 3260743))) (node (node (lf 127005875364007) (lf 11543085086) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595131529) (lf 13422362688) (lf 128106595131529) (lf 128106595131529)) (node (lf 17248919761) (lf 1153049057083326472) (lf 17248919761) (lf 17248919761)) (node (lf 1335363) (lf 140749837107256) (lf 1335363) (lf 1335363)))) (node (node (node (lf 9463472261) (lf 98966985769012) (lf 9463472261) (lf 9463472261)) (node (lf 8929043885775664726162) (lf 12214255656) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108007568553951382) (lf 1130484879457419272) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2072827) (lf 1153035863346249742) (lf 2072827) (lf 2072827))) (node (node (lf 918828891447050372) (lf 116554675683395) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1564861) (lf 9371864818334892130348) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 1130512369127571492) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 7674593222366639472676) (lf 3473695) (lf 3473695))) (node (node (lf 10134659209) (lf 1135007169977434128) (lf 10134659209) (lf 10134659209)) (node (lf 117111747289221) (lf 7822338320538517733428) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449960523) (lf 17181925464) (lf 7449960523) (lf 7449960523)) (node (lf 3359067) (lf 8781478932684030279718) (lf 3359067) (lf 3359067))) (node (node (lf 10920724715757726105608) (lf 1144009971319816222) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 44535388872717) (lf 16912449600) (lf 44535388872717) (lf 44535388872717)) (node (lf 1990835) (lf 792724803277864972) (lf 1990835) (lf 1990835)) (node (lf 138549404860432) (lf 1153035867104346182) (lf 138549404860432) (lf 138549404860432)))) (node (node (node (lf 1543626759) (lf 112161125400640) (lf 1543626759) (lf 1543626759)) (node (lf 31339772796967) (lf 1144024264971190312) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827037) (lf 1130494775330652172) (lf 1827037) (lf 1827037)) (node (lf 140204310388927) (lf 7231871355800711905300) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 44531361898509) (lf 112155286552592) (lf 44531361898509) (lf 44531361898509)) (node (lf 8389107765) (lf 9297969756748374245422) (lf 8389107765) (lf 8389107765)) (node (lf 7315693605) (lf 140754334040102) (lf 7315693605) (lf 7315693605)) (node (lf 3457325) (lf 7305739405685070168100) (lf 3457325) (lf 3457325))) (node (node (lf 10551960982613777399830) (lf 112156629106704) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1035937878814244998) (lf 9372080995515052818484) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16980484325) (lf 738665111585325064) (lf 16980484325) (lf 16980484325)) (node (lf 3228009) (lf 8560226090190170095654) (lf 3228009) (lf 3228009))) (node (node (lf 11068532865973856059404) (lf 1135007169977434142) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 130305886822541) (lf 16644636744) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980418741) (lf 6124994650483552600078) (lf 16980418741) (lf 16980418741)) (lf 116553870237726)))) (node (node (node (node (lf 155655) (lf 116561319460904) (lf 155655) (lf 155655)) (node (lf 11142328850567594819598) (lf 1144026463994478622) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309215443) (lf 1117010369022967884) (lf 16309215443) (lf 16309215443)) (node (lf 140204444672183) (lf 6789149494732342476814) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 40134926016521) (lf 1135017070347386952) (lf 40134926016521) (lf 40134926016521)) (node (lf 7010591510958326464662) (lf 7527055302971760164908) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980353229) (lf 1130485979774369812) (lf 16980353229) (lf 16980353229)) (node (lf 3326211) (lf 1153011674626949142) (lf 3326211) (lf 3326211))) (node (node (lf 12147925139) (lf 954857684640038928) (lf 12147925139) (lf 12147925139)) (node (lf 17114325175) (lf 116559910174766) (lf 17114325175) (lf 17114325175)) (node (lf 7986798631) (lf 1130512371275055172) (lf 7986798631) (lf 7986798631)) (node (lf 3473729) (lf 8560226089090658467876) (lf 3473729) (lf 3473729))) (node (node (lf 810742502000967812) (lf 1144052852273938448) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57730333810761) (lf 12214599734) (lf 57730333810761) (lf 57730333810761)) (node (lf 1144045712696983726) (lf 882780299661443080) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3375485) (lf 1062958375522631750) (lf 3375485) (lf 3375485)))) (node (node (node (lf 7158066364012550996100) (lf 810743601377476654) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959783715618958) (lf 139654620758046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426915254295) (lf 17046683744) (lf 65426915254295) (lf 65426915254295)) (node (lf 16712130793) (lf 1062946278613024782) (lf 16712130793) (lf 16712130793))) (node (node (lf 11476787339) (lf 2031779) (lf 11476787339) (lf 11476787339)) (node (lf 16711622837) (lf 963864884029161516) (lf 16711622837) (lf 16711622837)) (node (lf 1585320401457348688) (lf 1130504671606538262) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457297) (lf 1062946279149895702) (lf 3457297) (lf 3457297))) (node (node (lf 10256632915856606773254) (lf 954862082686615568) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1728707) (lf 100067638165556) (lf 1728707) (lf 1728707)) (node (lf 13282128667113555558440) (lf 140754334302278) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3391821) (lf 882802295128490022) (lf 3391821) (lf 3391821))) (node (node (lf 1035927981061849222) (lf 136350984929310) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560226109437932765320) (lf 1135017065582231616) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 17248886961) (lf 6051198665889813790732) (lf 17248886961) (lf 17248886961)) (node (lf 94568939094032) (lf 891820484265033796) (lf 94568939094032) (lf 94568939094032)))) (node (node (node (lf 10000375941) (lf 107214464090164) (lf 10000375941) (lf 10000375941)) (node (lf 11363464596172608782372) (lf 1135007169977434152) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 53332287348821) (lf 1130504670667014152) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072701) (lf 792716007721582612) (lf 2072701) (lf 2072701))) (node (node (lf 17043571204103) (lf 1144030862041055299) (lf 17043571204103) (lf 17043571204103)) (node (lf 1564851) (lf 138550008840236) (lf 1564851) (lf 1564851)) (node (lf 1990887) (lf 1130538757407031332) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 8781397866791225835556) (lf 3260709) (lf 3260709))) (node (node (lf 12416376969) (lf 524304) (lf 12416376969) (lf 12416376969)) (node (lf 8412670170696942895236) (lf 9371864822732938641460) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444023324234301610) (lf 140754334580840) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375457) (lf 882796792335859750) (lf 3375457) (lf 3375457))) (node (node (lf 90068884478223274941366282) (lf 12080021534) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344237589254090412032012) (lf 1144030862041055296) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980582643) (lf 140749300662284) (lf 16980582643) (lf 16980582643)) (node (lf 98966985670686) (lf 1044949469739286608) (lf 98966985670686) (lf 98966985670686)))) (node (node (node (lf 4764917767) (lf 1597504) (lf 4764917767) (lf 4764917767)) (node (lf 65424767508503) (lf 1135019264605519912) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827027) (lf 1130512367516958732) (lf 1827027) (lf 1827027)) (node (lf 9445881521099733975230) (lf 8781397857995132813332) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1225023080250851340) (lf 16643244048) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16980091061) (lf 819750796135940142) (lf 16980091061) (lf 16980091061)) (node (lf 15638241445) (lf 138002669371472) (lf 15638241445) (lf 15638241445)) (node (lf 3391797) (lf 8707691955289546227748) (lf 3391797) (lf 3391797))) (node (node (lf 319523) (lf 14227767312) (lf 319523) (lf 319523)) (node (lf 44535120453701) (lf 954863182198341686) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980484269) (lf 6789149491433807593480) (lf 16980484269) (lf 16980484269)) (node (lf 3195245) (lf 1153035864956862502) (lf 3195245) (lf 3195245))) (node (node (lf 103915728511141) (lf 116553870213150) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132620) (lf 1117010368754532424) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1135043461781291188) (lf 7674521152677973508110) (lf 1135043461781291188) (lf 1135043461781291188)) (lf 16643547166)))) (node (node (node (node (lf 1106053) (lf 13087014952) (lf 1106053) (lf 1106053)) (node (lf 97318524477583) (lf 2031646) (lf 97318524477583) (lf 97318524477583)) (node (lf 48933972254741) (lf 1144050658485190732) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310421719) (lf 747675609374965774) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 9740205152082650513412) (lf 954875276826345539) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 9076653869361651826838) (lf 7527082324569524437036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338135) (lf 1130511268542185492) (lf 6510338135) (lf 6510338135)) (node (lf 3547567) (lf 7674593214670058078230) (lf 3547567) (lf 3547567))) (node (node (lf 1745045) (lf 1144008871808172048) (lf 1745045) (lf 1745045)) (node (lf 1441187619047702584) (lf 138550143057966) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257863) (lf 138001863344196) (lf 15638257863) (lf 15638257863)) (node (lf 3178821) (lf 1153035864822644772) (lf 3178821) (lf 3178821))) (node (node (lf 8412526040113556504708) (lf 109955994943518) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912455614661) (lf 1117009268034928694) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040927441) (lf 891787498916200456) (lf 16040927441) (lf 16040927441)) (node (lf 3473789) (lf 17181311064) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2483101701) (lf 11678277678) (lf 2483101701) (lf 2483101701)) (node (lf 3691421747) (lf 918828887084204072) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 1144030862041153620) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456441) (lf 1153022669206519822) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 42334217707533) (lf 16912769148) (lf 42334217707533) (lf 42334217707533)) (node (lf 499739) (lf 109962706092076) (lf 499739) (lf 499739)) (node (lf 876645) (lf 1130531059885998102) (lf 876645) (lf 876645)) (node (lf 3277077) (lf 1153030366324899862) (lf 3277077) (lf 3277077))) (node (node (lf 12282159251) (lf 1144013269854748688) (lf 12282159251) (lf 12282159251)) (node (lf 46734412128261) (lf 900818886352961588) (lf 46734412128261) (lf 46734412128261)) (node (lf 16712016103) (lf 1130534362313244752) (lf 16712016103) (lf 16712016103)) (node (lf 3391829) (lf 1044931881714122790) (lf 3391829) (lf 3391829))) (node (node (lf 57727112241189) (lf 95661806960670) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175328511995280900106) (lf 112156629106752) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1153052362330144944) (lf 792723703766220812) (lf 1153052362330144944) (lf 1153052362330144944)) (node (lf 109964249595920) (lf 8560226106682844512324) (lf 109964249595920) (lf 109964249595920)))) (node (node (node (lf 13221666949) (lf 12215148598) (lf 13221666949) (lf 13221666949)) (node (lf 12148170917) (lf 16643522600) (lf 12148170917) (lf 12148170917)) (node (lf 1549291054346977352) (lf 137997836812296) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 14020088513050138345532) (lf 7231862348601457147924) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 9961448981879765196810) (lf 139646433230915) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 2056371) (lf 9371900847131911159852) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 1130511269750145062) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 882802294994272292) (lf 3211559) (lf 3211559))) (node (node (lf 1515657) (lf 138546787123216) (lf 1515657) (lf 1515657)) (node (lf 12027664485213765386246) (lf 138550545711156) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 68726792429613) (lf 140754334629998) (lf 68726792429613) (lf 68726792429613)) (node (lf 3514795) (lf 9076680881059448520742) (lf 3514795) (lf 3514795))) (node (node (lf 11745452171) (lf 1144013269854748702) (lf 11745452171) (lf 11745452171)) (node (lf 114912724082885) (lf 138555109113920) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980533429) (lf 140746884317196) (lf 16980533429) (lf 16980533429)) (node (lf 10939269150) (lf 140753058463832) (lf 10939269150) (lf 10939269150)))) (node (node (node (lf 11208302727) (lf 139648916504640) (lf 11208302727) (lf 11208302727)) (node (lf 93696104730989123407855654) (lf 2031656) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056403) (lf 1130533258238197772) (lf 2056403) (lf 2056403)) (node (lf 17249067261) (lf 9076861015148939018260) (lf 17249067261) (lf 17249067261))) (node (node (lf 945853788350218387) (lf 100059182333968) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1564735) (lf 136351119310894) (lf 1564735) (lf 1564735)) (node (lf 1876165) (lf 138004682637422) (lf 1876165) (lf 1876165)) (node (lf 3408183) (lf 7674728330355460833316) (lf 3408183) (lf 3408183))) (node (node (lf 1368227) (lf 16912449552) (lf 1368227) (lf 1368227)) (node (lf 48933703852103) (lf 1144014369366474806) (lf 48933703852103) (lf 48933703852103)) (node (lf 9298226494919463764140) (lf 828759097586679816) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3211631) (lf 1153049059096592422) (lf 3211631) (lf 3211631))) (node (node (lf 103915460010125) (lf 139646432968734) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750395977) (lf 1144050658216755272) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 9076473702282449567758) (lf 2023543) (lf 2023543)) (lf 139648916504606)))) (node (node (node (node (lf 1597573) (lf 139648916504616) (lf 1597573) (lf 1597573)) (node (lf 96218744414351) (lf 136353669611550) (lf 96218744414351) (lf 96218744414351)) (node (lf 117112149942421) (lf 138552693194836) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204310192311) (lf 9076545759876487626766) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 13490004101) (lf 1135019267223158860) (lf 13490004101) (lf 13490004101)) (node (lf 31339772813353) (lf 9297969755648862617644) (lf 31339772813353) (lf 31339772813353)) (node (lf 6376054815) (lf 1130531059751780372) (lf 6376054815) (lf 6376054815)) (node (lf 3227913) (lf 9076545764274534137878) (lf 3227913) (lf 3227913))) (node (node (lf 12147925125) (lf 954858784151683088) (lf 12147925125) (lf 12147925125)) (node (lf 175926223011896) (lf 963865984212058158) (lf 175926223011896) (lf 175926223011896)) (node (lf 16040911015) (lf 1130538759554515012) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 1107975676206186532) (lf 3342661) (lf 3342661))) (node (node (lf 88859811084653856798556166) (lf 139646432772126) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912455614601) (lf 1144014369366736950) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040730801) (lf 8560226073697495678984) (lf 16040730801) (lf 16040730801)) (node (lf 3383707) (lf 8560172056890246201400) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 1135002774548742190) (lf 4630618117) (lf 4630618117)) (node (lf 16308936883) (lf 900818886352863272) (lf 16308936883) (lf 16308936883)) (node (lf 135804653068439) (lf 1144050659156279382) (lf 135804653068439) (lf 135804653068439)) (node (lf 141303956185273) (lf 8560181040999756775438) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 13758472331) (lf 17046683715) (lf 13758472331) (lf 13758472331)) (node (lf 516123) (lf 7896125292435443646508) (lf 516123) (lf 516123)) (node (lf 876579) (lf 1130494776941264932) (lf 876579) (lf 876579)) (node (lf 3326231) (lf 792724804888477732) (lf 3326231) (lf 3326231))) (node (node (lf 14429905047) (lf 12214255632) (lf 14429905047) (lf 14429905047)) (node (lf 117111747322053) (lf 7896107282434980642868) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241481) (lf 138004547862616) (lf 15638241481) (lf 15638241481)) (node (lf 3178841) (lf 7231952430489609371686) (lf 3178841) (lf 3178841))) (node (node (lf 31338833158153) (lf 963865983540641822) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 14227767360) (lf 1679437) (lf 1679437)) (node (lf 1153051262549885104) (lf 7674584201973245181964) (lf 1153051262549885104) (lf 1153051262549885104)) (node (lf 13087014928) (lf 1153049061109858372) (lf 13087014928) (lf 13087014928)))) (node (node (node (lf 1006706695) (lf 136351656099875) (lf 1006706695) (lf 1006706695)) (node (lf 103915996881045) (lf 963880277192015912) (lf 103915996881045) (lf 103915996881045)) (node (lf 761883) (lf 1130538755527983112) (lf 761883) (lf 761883)) (node (lf 2089087) (lf 8560027921910960783380) (lf 2089087) (lf 2089087))) (node (node (lf 95667109314694) (lf 95660598870032) (lf 95667109314694) (lf 95667109314694)) (node (lf 4362575925) (lf 1135043457082949676) (lf 4362575925) (lf 4362575925)) (node (lf 7315726437) (lf 1130531060959739942) (lf 7315726437) (lf 7315726437)) (node (lf 3457321) (lf 1044931881579905060) (lf 3457321) (lf 3457321))) (node (node (lf 1548437) (lf 136352864206864) (lf 1548437) (lf 1548437)) (node (lf 127008023060679) (lf 9371900851529957670964) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726093) (lf 6125057697579801018376) (lf 15906726093) (lf 15906726093)) (node (lf 3309923) (lf 8707755006783841157158) (lf 3309923) (lf 3309923))) (node (node (lf 59926403964965) (lf 12214255646) (lf 59926403964965) (lf 59926403964965)) (node (lf 130306155323589) (lf 7896125307828606435400) (lf 130306155323589) (lf 130306155323589)) (node (lf 16711983317) (lf 6124985643284297842702) (lf 16711983317) (lf 16711983317)) (node (lf 112161125400606) (lf 1153056760375722092) (lf 112161125400606) (lf 112161125400606)))) (node (node (node (lf 13355835527) (lf 918844288233209928) (lf 13355835527) (lf 13355835527)) (node (lf 101717107859607) (lf 117654187327528) (lf 101717107859607) (lf 101717107859607)) (node (lf 6510321749) (lf 738668412469018638) (lf 6510321749) (lf 6510321749)) (node (lf 3162371) (lf 7231862349700968775702) (lf 3162371) (lf 3162371))) (node (node (lf 1243022085866012676) (lf 6442778640) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 8523358271) (lf 109962840309806) (lf 8523358271) (lf 8523358271)) (node (lf 7449944167) (lf 1130512370469748792) (lf 7449944167) (lf 7449944167)) (node (lf 3277113) (lf 7674737337554715590692) (lf 3277113) (lf 3277113))) (node (node (lf 29140078370853) (lf 1135023662652096528) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933166964745) (lf 112162400469046) (lf 48933166964745) (lf 48933166964745)) (node (lf 1648378493627318318) (lf 140749300629512) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 3482023) (lf 101166881636408) (lf 3482023) (lf 3482023))) (node (node (lf 8707655931444491223180) (lf 1135017065582231582) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1513254010118275088) (lf 13690994764) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 69826975162455) (lf 7231862345302922264590) (lf 69826975162455) (lf 69826975162455)) (lf 98966985670696))))) (node (node (node (node (node (lf 155653) (lf 112161125400616) (lf 155653) (lf 155653)) (node (lf 61026049777679) (lf 112156629106718) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430150867) (lf 1117009269511323724) (lf 14430150867) (lf 14430150867)) (node (lf 136905775538359) (lf 8781388847497343172622) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1122313) (lf 963880277192015907) (lf 1122313) (lf 1122313)) (node (lf 105015642742935) (lf 139654620758056) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369933) (lf 1130531059349127182) (lf 8389369933) (lf 8389369933)) (node (lf 3285391) (lf 8707601875600417259542) (lf 3285391) (lf 3285391))) (node (node (lf 1220755) (lf 900814488306286608) (lf 1220755) (lf 1220755)) (node (lf 8523341871) (lf 1117004869451481134) (lf 8523341871) (lf 8523341871)) (node (lf 7449927751) (lf 1130534360702631992) (lf 7449927751) (lf 7449927751)) (node (lf 3350935) (lf 9076689887159191650340) (lf 3350935) (lf 3350935))) (node (node (lf 99517413499013) (lf 139646433230864) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745221) (lf 9371864823832450269238) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114718383) (lf 1153022668803866632) (lf 17114718383) (lf 17114718383)) (node (lf 3449251) (lf 936857585956028486) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1204363) (lf 963864884029186092) (lf 1204363) (lf 1204363)) (node (lf 8781505959783715651750) (lf 138546787385374) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1761367) (lf 139652339056726) (lf 1761367) (lf 1761367)) (node (lf 9372063017957162926262) (lf 936845489046421518) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 5033287691) (lf 1335392) (lf 5033287691) (lf 5033287691)) (node (lf 12416639157) (lf 9297978762848117375020) (lf 12416639157) (lf 12416639157)) (node (lf 53332555800657) (lf 1130493676490096662) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244301) (lf 936845489583292438) (lf 3244301) (lf 3244301))) (node (node (lf 47830836371475) (lf 819754091852234768) (lf 47830836371475) (lf 47830836371475)) (node (lf 1614019) (lf 9372080992216517935150) (lf 1614019) (lf 1614019)) (node (lf 57731139051561) (lf 1130533262130511942) (lf 57731139051561) (lf 57731139051561)) (node (lf 3293511) (lf 8781713118765142343716) (lf 3293511) (lf 3293511))) (node (node (lf 819750800901554310) (lf 954857684640038942) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 128107132035209) (lf 954873077803057216) (lf 128107132035209) (lf 128107132035209)) (node (lf 17248919729) (lf 9076861008551869251592) (lf 17248919729) (lf 17248919729)) (node (lf 10938990608) (lf 1153049060304551992) (lf 10938990608) (lf 10938990608)))) (node (node (node (lf 10000343173) (lf 900827139937992756) (lf 10000343173) (lf 10000343173)) (node (lf 1482805) (lf 963870381587218472) (lf 1482805) (lf 1482805)) (node (lf 1108003719927611542) (lf 1130493675550572552) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089211) (lf 140747018534926) (lf 2089211) (lf 2089211))) (node (node (lf 1171471) (lf 116561319559252) (lf 1171471) (lf 1171471)) (node (lf 1548467) (lf 116559775957036) (lf 1548467) (lf 1548467)) (node (lf 1876163) (lf 1130517866685792292) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 747687704002871332) (lf 3490079) (lf 3490079))) (node (node (lf 12416376981) (lf 1144014369366392848) (lf 12416376981) (lf 12416376981)) (node (lf 8412670172896167502018) (lf 918833286473154612) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040960235) (lf 1130533264412213352) (lf 16040960235) (lf 16040960235)) (node (lf 3391835) (lf 1153022670817132582) (lf 3391835) (lf 3391835))) (node (node (lf 1400875) (lf 819754091852234782) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 17046683712) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880275) (lf 828759097855115276) (lf 16577880275) (lf 16577880275)) (node (lf 139648916504592) (lf 1044943972181147718) (lf 139648916504592) (lf 139648916504592)))) (node (node (node (lf 2617368583) (lf 112155286855744) (lf 2617368583) (lf 2617368583)) (node (lf 34638441930775) (lf 13690830888) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810643) (lf 138000521592844) (lf 1810643) (lf 1810643)) (node (lf 140204310257855) (lf 7305658332095684329492) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 44531361898505) (lf 245776) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389107757) (lf 9371756733043346669614) (lf 8389107757) (lf 8389107757)) (node (lf 6778560549) (lf 138001058758712) (lf 6778560549) (lf 6778560549)) (node (lf 3359023) (lf 7674674287159932289060) (lf 3359023) (lf 3359023))) (node (node (lf 10551960982613777399822) (lf 136353132675088) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8486466154191170060422) (lf 900819985864589366) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906676941) (lf 8560027915313891016712) (lf 15906676941) (lf 15906676941)) (node (lf 3260777) (lf 8707800042780114944038) (lf 3260777) (lf 3260777))) (node (node (lf 11068532865973856010252) (lf 1144014369366392862) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707854109071898132676) (lf 138551887888456) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980287669) (lf 792716007318929422) (lf 16980287669) (lf 16980287669)) (lf 117653516083230)))) (node (node (node (node (lf 286727) (lf 117653515862051) (lf 286727) (lf 286727)) (node (lf 97318524510375) (lf 14227767326) (lf 97318524510375) (lf 97318524510375)) (node (lf 14430134419) (lf 1135019264605683788) (lf 14430134419) (lf 14430134419)) (node (lf 136905775440087) (lf 7231871352502177021966) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 9740061023700435124228) (lf 1144024264971190339) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 9076653869361651925158) (lf 7822203208151649861676) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810637) (lf 1130494775867523092) (lf 1810637) (lf 1810637)) (node (lf 3350935) (lf 792724803948953622) (lf 3350935) (lf 3350935))) (node (node (lf 14295408787) (lf 94564442800144) (lf 14295408787) (lf 14295408787)) (node (lf 17114325167) (lf 117659421818926) (lf 17114325167) (lf 17114325167)) (node (lf 6912794663) (lf 1130517868833275972) (lf 6912794663) (lf 6912794663)) (node (lf 3506497) (lf 8707800041680603316260) (lf 3506497) (lf 3506497))) (node (node (lf 1026919682631049378) (lf 94560953106462) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 48933703852041) (lf 16644489270) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040960233) (lf 8560172030501967134728) (lf 16040960233) (lf 16040960233)) (node (lf 3391869) (lf 1071965574777389126) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1089541) (lf 95661806960675) (lf 1089541) (lf 1089541)) (node (lf 8781505959233624260750) (lf 1144052852273938462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426781003799) (lf 16913465468) (lf 65426781003799) (lf 65426781003799)) (node (lf 16712130745) (lf 140749300678670) (lf 16712130745) (lf 16712130745))) (node (node (lf 13624270987) (lf 2031683) (lf 13624270987) (lf 13624270987)) (node (lf 136351858475188) (lf 136350985093164) (lf 136351858475188) (lf 136351858475188)) (node (lf 1585320401457315920) (lf 1130511268676403222) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522833) (lf 1071953478404653078) (lf 3522833) (lf 3522833))) (node (node (lf 10256777031044682629126) (lf 98962489376784) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1613893) (lf 819754094670823476) (lf 1613893) (lf 1613893)) (node (lf 13282128667113555558440) (lf 138002668650576) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457357) (lf 891809494383247398) (lf 3457357) (lf 3457357))) (node (node (lf 8486322024707295297670) (lf 1135001672419213342) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1044945627757707400) (lf 1144024264971190336) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638077617) (lf 6051207673089068548108) (lf 15638077617) (lf 15638077617)) (node (lf 98966985670672) (lf 8560181070686570725444) (lf 98966985670672) (lf 98966985670672)))) (node (node (node (lf 11074117765) (lf 100059853537315) (lf 11074117765) (lf 11074117765)) (node (lf 11363464596172608782356) (lf 109955995140136) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 53332287348809) (lf 1130511267736879112) (lf 53332287348809) (lf 53332287348809)) (node (lf 1711436586065690716) (lf 6125057704176870785044) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 25840603766799) (lf 117654187327555) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564843) (lf 139649520484396) (lf 1564843) (lf 1564843)) (node (lf 1892547) (lf 140754334023716) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 9076545771971115532324) (lf 3309861) (lf 3309861))) (node (node (lf 1220745) (lf 116553870213136) (lf 1220745) (lf 1220745)) (node (lf 8412670172895966150788) (lf 116560312827956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941613) (lf 1130534364192292972) (lf 1941613) (lf 1941613)) (node (lf 3408225) (lf 8560172046994641551398) (lf 3408225) (lf 3408225))) (node (node (lf 11745468587) (lf 98962489376798) (lf 11745468587) (lf 11745468587)) (node (lf 100344827885064449117683724) (lf 136353803845696) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16712098005) (lf 7674674273965792755724) (lf 16712098005) (lf 16712098005)) (node (lf 107214463729694) (lf 140751447720016) (lf 107214463729694) (lf 107214463729694)))) (node (node (node (lf 4765048839) (lf 10939531328) (lf 4765048839) (lf 4765048839)) (node (lf 30239992635415) (lf 1144026463994478632) (lf 30239992635415) (lf 30239992635415)) (node (lf 1827019) (lf 1130517865075179532) (lf 1827019) (lf 1827019)) (node (lf 9445881521099197104318) (lf 828759098391986196) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1225023080250834952) (lf 138546786844688) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1548461) (lf 918829986595995694) (lf 1548461) (lf 1548461)) (node (lf 1941733) (lf 16845766744) (lf 1941733) (lf 1941733)) (node (lf 3424565) (lf 9076626836764408348708) (lf 3424565) (lf 3424565))) (node (node (lf 352291) (lf 14362001424) (lf 352291) (lf 352291)) (node (lf 48933166964805) (lf 100062001102902) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906480301) (lf 747672310840082440) (lf 15906480301) (lf 15906480301)) (node (lf 3244397) (lf 1044926379995103270) (lf 3244397) (lf 3244397))) (node (node (lf 97318390243469) (lf 117653516058654) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 9298122893429356281928) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1117025763797401780) (lf 675618015336906766) (lf 1117025763797401780) (lf 1117025763797401780)) (lf 138549404860446)))) (node (node (node (node (lf 1138821) (lf 16644333608) (lf 1138821) (lf 1138821)) (node (lf 131403519221927) (lf 16912449566) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544200349672429731908) (lf 9372081008709192351820) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 140204310421687) (lf 8560036925811680657422) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 9740205152083120300038) (lf 963882476215304259) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 9076653868811560468630) (lf 98967589650476) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523620447) (lf 1130512368053829652) (lf 8523620447) (lf 8523620447)) (node (lf 3383707) (lf 8560036930209727168534) (lf 3383707) (lf 3383707))) (node (node (lf 12147925125) (lf 819750793317302288) (lf 12147925125) (lf 12147925125)) (node (lf 1441187619047702584) (lf 1117009267498057774) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257831) (lf 1130531062973005892) (lf 15638257831) (lf 15638257831)) (node (lf 3195205) (lf 1044925280483475492) (lf 3195205) (lf 3195205))) (node (node (lf 1368103) (lf 6442778654) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 9298113876334496874550) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927409) (lf 8560181037701221892104) (lf 16040927409) (lf 16040927409)) (node (lf 3506557) (lf 140753059053672) (lf 3506557) (lf 3506557)))) (node (node (node (lf 4630585349) (lf 95668451147822) (lf 4630585349) (lf 4630585349)) (node (lf 92487031301390908245950482) (lf 136350984929320) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 135804116164759) (lf 1135043459767304276) (lf 135804116164759) (lf 135804116164759)) (node (lf 17249018089) (lf 7305793436785970806798) (lf 17249018089) (lf 17249018089))) (node (node (lf 81000834017446539126980612) (lf 16912449603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1007677) (lf 900814489917128748) (lf 1007677) (lf 1007677)) (node (lf 942181) (lf 1130534358420930582) (lf 942181) (lf 942181)) (node (lf 3293461) (lf 1153035863883120662) (lf 3293461) (lf 3293461))) (node (node (lf 14429642899) (lf 100059853537296) (lf 14429642899) (lf 14429642899)) (node (lf 97926090784102505085681668) (lf 12080119860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257865) (lf 1130538760359821392) (lf 15638257865) (lf 15638257865)) (node (lf 3424597) (lf 1071953479478394918) (lf 3424597) (lf 3424597))) (node (node (lf 31338833174537) (lf 918829986595848222) (lf 31338833174537) (lf 31338833174537)) (node (lf 15772262603) (lf 136353132675136) (lf 15772262603) (lf 15772262603)) (node (lf 1071986469257216176) (lf 6789140486433576091660) (lf 1071986469257216176) (lf 1071986469257216176)) (node (lf 112163272884240) (lf 1153035866970128452) (lf 112163272884240) (lf 112163272884240)))) (node (node (node (lf 13221798021) (lf 954870335600754742) (lf 13221798021) (lf 13221798021)) (node (lf 103916265447589) (lf 918844280247222312) (lf 103916265447589) (lf 103916265447589)) (node (lf 1549291054346960968) (lf 1130531058946473992) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 17249050861) (lf 7305649324896429572116) (lf 17249050861) (lf 17249050861))) (node (node (lf 9961448981879765196806) (lf 1144052854756982908) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 2056363) (lf 1117010366875484204) (lf 2056363) (lf 2056363)) (node (lf 1990819) (lf 1130512369261789222) (lf 1990819) (lf 1990819)) (node (lf 3260711) (lf 891809494249029668) (lf 3260711) (lf 3260711))) (node (node (lf 101165137297544) (lf 139646432968720) (lf 101165137297544) (lf 101165137297544)) (node (lf 12027736542807803314182) (lf 139650057355316) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 68726792233005) (lf 140754334695542) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539297) (lf 7674737338654227218470) (lf 3539297) (lf 3539297))) (node (node (lf 15772016811) (lf 100059853537310) (lf 15772016811) (lf 15772016811)) (node (lf 112713566560397) (lf 1144052852273938496) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980582629) (lf 9076861010750892507148) (lf 16980582629) (lf 16980582629)) (node (lf 4496818206) (lf 1108015258624950360) (lf 4496818206) (lf 4496818206)))) (node (node (node (lf 13355786375) (lf 139651063988288) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123407855638) (lf 16912449576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056395) (lf 1130538755796418572) (lf 2056395) (lf 2056395)) (node (lf 17249067257) (lf 6125057705276382412822) (lf 17249067257) (lf 17249067257))) (node (node (lf 1220629) (lf 109955994943504) (lf 1220629) (lf 1220629)) (node (lf 4362592311) (lf 1135002771931004974) (lf 4362592311) (lf 4362592311)) (node (lf 1876133) (lf 138005219508342) (lf 1876133) (lf 1876133)) (node (lf 3424567) (lf 882795692824231972) (lf 3424567) (lf 3424567))) (node (node (lf 1400995) (lf 17046683664) (lf 1400995) (lf 1400995)) (node (lf 57729796874311) (lf 109963377180726) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 936845488643768328) (lf 1957999) (lf 1957999)) (node (lf 3244399) (lf 9076861025044543668262) (lf 3244399) (lf 3244399))) (node (node (lf 130303739076749) (lf 13422362654) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388905489) (lf 9372081006510169096264) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826975260759) (lf 6125057700878335901710) (lf 69826975260759) (lf 69826975260759)) (lf 139651063988254)))) (node (node (node (node (lf 1138823) (lf 139651063988264) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 1135023662652096542) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832804037) (lf 139652204838996) (lf 14832804037) (lf 14832804037)) (node (lf 9372063017957968363734) (lf 1153012773601722382) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 109960357789828) (lf 1144026466477916236) (lf 109960357789828) (lf 109960357789828)) (node (lf 35737953558569) (lf 7379517379178834346028) (lf 35737953558569) (lf 35737953558569)) (node (lf 8523603999) (lf 1130533258775068692) (lf 8523603999) (lf 8523603999)) (node (lf 3260681) (lf 1153012774138593302) (lf 3260681) (lf 3260681))) (node (node (lf 14295408773) (lf 95663954444304) (lf 14295408773) (lf 14295408773)) (node (lf 565315) (lf 136351119573038) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 140754334285892) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 140748494929956) (lf 3162439) (lf 3162439))) (node (node (lf 88859811120682653817520134) (lf 819749693805658142) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 128106595147913) (lf 1135043457754038326) (lf 128106595147913) (lf 128106595147913)) (node (lf 17248919785) (lf 1153035862943596552) (lf 17248919785) (lf 17248919785)) (node (lf 3408255) (lf 1153029269094957112) (lf 3408255) (lf 3408255)))) (node (node (node (lf 2483200005) (lf 1144009973803499566) (lf 2483200005) (lf 2483200005)) (node (lf 12282388627) (lf 98962489376808) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 139654620758112) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315186360) (lf 8707754993589701623822) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11610988677) (lf 17047249022) (lf 11610988677) (lf 11610988677)) (node (lf 1007679) (lf 918828888426643500) (lf 1007679) (lf 1007679)) (node (lf 106994141370981130044981282) (lf 138000521789476) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 6789149506826970382372) (lf 3359007) (lf 3359007))) (node (node (lf 118209782145171) (lf 954863182198259728) (lf 118209782145171) (lf 118209782145171)) (node (lf 125907840344261) (lf 900818887963639860) (lf 125907840344261) (lf 125907840344261)) (node (lf 16712016073) (lf 138004682096728) (lf 16712016073) (lf 16712016073)) (node (lf 3211609) (lf 7305739406784581795878) (lf 3211609) (lf 3211609))) (node (node (lf 57728185999397) (lf 95663954444318) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535388921925) (lf 14362001472) (lf 44535388921925) (lf 44535388921925)) (node (lf 1990771) (lf 738667310608580620) (lf 1990771) (lf 1990771)) (node (lf 16643285008) (lf 9076861041537218084932) (lf 16643285008) (lf 16643285008)))) (node (node (node (lf 1543577607) (lf 1135007169977434147) (lf 1543577607) (lf 1543577607)) (node (lf 12148056213) (lf 109957605818408) (lf 12148056213) (lf 12148056213)) (node (lf 778315) (lf 140754333794312) (lf 778315) (lf 778315)) (node (lf 14093884496544902398014) (lf 9076536755975767752724) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 11678113930) (lf 98959536406544) (lf 11678113930) (lf 11678113930)) (node (lf 4362575917) (lf 9372080991117006307372) (lf 4362575917) (lf 4362575917)) (node (lf 7047258181) (lf 1130533259983028262) (lf 7047258181) (lf 7047258181)) (node (lf 3195179) (lf 1062946280089419812) (lf 3195179) (lf 3195179))) (node (node (lf 1548429) (lf 1135017065582231568) (lf 1548429) (lf 1548429)) (node (lf 118210990497927) (lf 136351522226228) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906726061) (lf 792723703497785352) (lf 15906726061) (lf 15906726061)) (node (lf 3342691) (lf 8781541983078813581350) (lf 3342691) (lf 3342691))) (node (node (lf 59926403915789) (lf 954863182198259742) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 1117004871196311624) (lf 114912724033677) (lf 114912724033677)) (node (lf 16711983285) (lf 792714907807285262) (lf 16711983285) (lf 16711983285)) (lf 1335326))) (node (node (node (lf 11208417415) (lf 13422362691) (lf 11208417415) (lf 11208417415)) (node (lf 135802102669479) (lf 136353803845672) (lf 135802102669479) (lf 135802102669479)) (node (lf 6510321741) (lf 1130494775464869902) (lf 6510321741) (lf 6510321741)) (node (lf 3187075) (lf 7305649325995941199894) (lf 3187075) (lf 3187075))) (node (node (lf 1243039678052057092) (lf 16643325968) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4228309039) (lf 112161863598126) (lf 4228309039) (lf 4228309039)) (node (lf 7986815079) (lf 1130517868027969592) (lf 7986815079) (lf 7986815079)) (node (lf 3309881) (lf 891802892078989348) (lf 3309881) (lf 3309881))) (node (node (lf 29140078338053) (lf 1144030862041055248) (lf 29140078338053) (lf 29140078338053)) (node (lf 57729259986953) (lf 7822338321638029361206) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718443) (lf 7231952413996934955016) (lf 17114718443) (lf 17114718443)) (node (lf 3252619) (lf 1044936280431722552) (lf 3252619) (lf 3252619))) (node (node (lf 8707709976289488486540) (lf 1144024264971190302) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1513262256791027728) (lf 16644669516) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 69826975031351) (lf 7305649321597894688782) (lf 69826975031351) (lf 69826975031351)) (lf 100066497314856))))) (node (node (node (node (node (lf 548869) (lf 112163272884264) (lf 548869) (lf 548869)) (node (lf 11142112669538808283150) (lf 136353132675102) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 16309199059) (lf 9298113888429124780108) (lf 16309199059) (lf 16309199059)) (node (lf 140204444672231) (lf 9076536752677232869390) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 22541129293831) (lf 963880282359513160) (lf 22541129293831) (lf 22541129293831)) (node (lf 135802505322663) (lf 1144052852273938472) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832804045) (lf 1130533258372415502) (lf 14832804045) (lf 14832804045)) (node (lf 3293443) (lf 8781388851895389683734) (lf 3293443) (lf 3293443))) (node (node (lf 12147925139) (lf 918828887084204048) (lf 12147925139) (lf 12147925139)) (node (lf 8523341855) (lf 9298077843139431333934) (lf 8523341855) (lf 8523341855)) (node (lf 7449927719) (lf 1130538758749208632) (lf 7449927719) (lf 7449927719)) (node (lf 3375425) (lf 1153030367264423972) (lf 3375425) (lf 3375425))) (node (node (lf 125906229502117) (lf 138555109113872) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933166948361) (lf 116560447045686) (lf 48933166948361) (lf 48933166948361)) (node (lf 140203773485231) (lf 7305793433487435923464) (lf 140203773485231) (lf 140203773485231)) (node (lf 3187075) (lf 108863463030854) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 136350985904172) (lf 1335435) (lf 1335435)) (node (lf 8781442908838841073806) (lf 139646433230878) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426915254343) (lf 2031712) (lf 65426915254343) (lf 65426915254343)) (node (lf 9372058511608756486326) (lf 96766553423886) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 9597722763) (lf 786499) (lf 9597722763) (lf 9597722763)) (node (lf 136901614297269) (lf 11543248940) (lf 136901614297269) (lf 136901614297269)) (node (lf 12986944728738600517712) (lf 1130494776001740822) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162383) (lf 96767090294806) (lf 3162383) (lf 3162383))) (node (node (lf 47830836371463) (lf 98960341893136) (lf 47830836371463) (lf 47830836371463)) (node (lf 1630403) (lf 819754092523339828) (lf 1630403) (lf 1630403)) (node (lf 1621353597059760200) (lf 1130534361642156102) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3342663) (lf 9076861023945032040484) (lf 3342663) (lf 3342663))) (node (node (lf 1035927981531652258) (lf 963864884028997662) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1044949476249747652) (lf 109957605818432) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906513073) (lf 6051171644292049518604) (lf 15906513073) (lf 15906513073)) (node (lf 4496539664) (lf 9076861034940148318264) (lf 4496539664) (lf 4496539664)))) (node (node (node (lf 11074084997) (lf 918833290969448500) (lf 11074084997) (lf 11074084997)) (node (lf 31339638464533) (lf 100062001020968) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108007568553853078) (lf 1130494775062216712) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056435) (lf 9076861011850404134926) (lf 2056435) (lf 2056435))) (node (node (lf 17043571204107) (lf 136353669611587) (lf 17043571204107) (lf 17043571204107)) (node (lf 1548459) (lf 11543511084) (lf 1548459) (lf 1548459)) (node (lf 1876131) (lf 137999715860516) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 8560036937906308562980) (lf 3522847) (lf 3522847))) (node (node (lf 1237129) (lf 109955995140112) (lf 1237129) (lf 1237129)) (node (lf 7822338331541218279556) (lf 1117004869854134324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906726091) (lf 1130534363923857512) (lf 15906726091) (lf 15906726091)) (node (lf 3539291) (lf 7305793449980110340134) (lf 3539291) (lf 3539291))) (node (node (lf 3154485291) (lf 98960341893150) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 136353669611584) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 936845488912203788) (lf 16577880243) (lf 16577880243)) (node (lf 10939072542) (lf 140750776631366) (lf 10939072542) (lf 10939072542)))) (node (node (node (lf 4764852231) (lf 1335360) (lf 4764852231) (lf 4764852231)) (node (lf 31339772698647) (lf 954875276826345512) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810635) (lf 1130504670935449612) (lf 1810635) (lf 1810635)) (node (lf 9445881521099734106334) (lf 7674593213570546450452) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 44531361882121) (lf 116553869934608) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685058221) (lf 7527091332868290822190) (lf 12685058221) (lf 12685058221)) (node (lf 1908965) (lf 138001864065092) (lf 1908965) (lf 1908965)) (node (lf 3457327) (lf 828752497295687716) (lf 3457327) (lf 3457327))) (node (node (lf 1335331) (lf 1135019264605519888) (lf 1335331) (lf 1335331)) (node (lf 1035945575395639430) (lf 918834384642506806) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906676909) (lf 1153011673687425032) (lf 15906676909) (lf 15906676909)) (node (lf 3309929) (lf 8781587019075087368230) (lf 3309929) (lf 3309929))) (node (node (lf 97318390292645) (lf 112155286831134) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 139651399532616) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135043461781422292) (lf 7231799294908138962958) (lf 1135043461781422292) (lf 1135043461781422292)) (lf 10939531294)))) (node (node (node (node (lf 548871) (lf 117660831105064) (lf 548871) (lf 548871)) (node (lf 97318524510351) (lf 14362001438) (lf 97318524510351) (lf 97318524510351)) (node (lf 1744981) (lf 1144026463994642508) (lf 1744981) (lf 1744981)) (node (lf 136905775440055) (lf 7305658328797149446158) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 9740205138888510980100) (lf 13690830915) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 9076653869361651925142) (lf 7895990184446622285868) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2072797) (lf 138000521658388) (lf 2072797) (lf 2072797)) (node (lf 3416479) (lf 7231871356900223533078) (lf 3416479) (lf 3416479))) (node (node (lf 1220741) (lf 136350984929296) (lf 1220741) (lf 1220741)) (node (lf 139650796011694) (lf 11677728814) (lf 139650796011694) (lf 139650796011694)) (node (lf 16040927463) (lf 107758045659163) (lf 16040927463) (lf 16040927463)) (node (lf 3522881) (lf 8781587017975575740452) (lf 3522881) (lf 3522881))) (node (node (lf 1026915284114751620) (lf 100059182333982) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 138550679928886) (lf 57729796874249) (lf 57729796874249)) (node (lf 17248936173) (lf 1153029265873731592) (lf 17248936173) (lf 17248936173)) (node (lf 3416479) (lf 1107994371796418630) (lf 3416479) (lf 3416479)))) (node (node (node (lf 872488965) (lf 95668450885678) (lf 872488965) (lf 872488965)) (node (lf 11879702701) (lf 810742494416699432) (lf 11879702701) (lf 11879702701)) (node (lf 65426780905495) (lf 17047683198) (lf 65426780905495) (lf 65426780905495)) (node (lf 141303956300009) (lf 7305739393590442262542) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 909820592747806859) (lf 2031811) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 516157) (lf 1135001672419377196) (lf 516157) (lf 516157)) (node (lf 1585320401323098192) (lf 1130512368188047382) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3178773) (lf 1107982275423682582) (lf 3178773) (lf 3178773))) (node (node (lf 10256777044238822162438) (lf 136351521865744) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 46734412161093) (lf 1116992775226048564) (lf 46734412161093) (lf 46734412161093)) (node (lf 1621353597059530792) (lf 1130531063778312272) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3178833) (lf 936845490657034278) (lf 3178833) (lf 3178833))) (node (node (lf 31338833174565) (lf 1144008871808172062) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044949476249747592) (lf 13690830912) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 17248690353) (lf 792716007184711692) (lf 17248690353) (lf 17248690353)) (node (lf 4295254032) (lf 1153030369411907652) (lf 4295254032) (lf 4295254032)))) (node (node (node (lf 13221601413) (lf 100066497396790) (lf 13221601413) (lf 13221601413)) (node (lf 101716973740197) (lf 116553870213160) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287332425) (lf 1130512367248523272) (lf 53332287332425) (lf 53332287332425)) (node (lf 1711436586065690684) (lf 792723704303091732) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 25840603750411) (lf 138549404860512) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056383) (lf 1117009267363840044) (lf 2056383) (lf 2056383)) (node (lf 1892515) (lf 138000521805862) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 1153012775078117412) (lf 3326245) (lf 3326245))) (node (node (lf 1515669) (lf 6442975248) (lf 1515669) (lf 1515669)) (node (lf 1630279) (lf 12080382004) (lf 1630279) (lf 1630279)) (node (lf 68726792478797) (lf 1130538762238869612) (lf 68726792478797) (lf 68726792478797)) (node (lf 3473761) (lf 8707745999584586399782) (lf 3473761) (lf 3473761))) (node (node (lf 11611234443) (lf 136351521865758) (lf 11611234443) (lf 11611234443)) (node (lf 100344827939109294114947084) (lf 1135024762163740736) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712097973) (lf 1153022669072302092) (lf 16712097973) (lf 16712097973)) (node (lf 100066497314846) (lf 1153049061915164752) (lf 100066497314846) (lf 100066497314846)))) (node (node (node (lf 9597689991) (lf 16644333632) (lf 9597689991) (lf 9597689991)) (node (lf 65424633258007) (lf 14227767336) (lf 65424633258007) (lf 65424633258007)) (node (lf 2056415) (lf 137998105247756) (lf 2056415) (lf 2056415)) (node (lf 9408965512754617893054) (lf 891809493175287828) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1543675923) (lf 139646432690192) (lf 1543675923) (lf 1543675923)) (node (lf 16980091053) (lf 11677466670) (lf 16980091053) (lf 16980091053)) (node (lf 15906676933) (lf 138004279984232) (lf 15906676933) (lf 15906676933)) (node (lf 3522869) (lf 1153022670682914852) (lf 3522869) (lf 3522869))) (node (node (lf 417827) (lf 786448) (lf 417827) (lf 417827)) (node (lf 57729259987013) (lf 136351656181814) (lf 57729259987013) (lf 57729259987013)) (node (lf 130307497500845) (lf 8560036922513145774088) (lf 130307497500845) (lf 130307497500845)) (node (lf 3260781) (lf 1071947978161979430) (lf 3260781) (lf 3260781))) (node (node (lf 130304007577765) (lf 16643522590) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898083468) (lf 1144024264971386952) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135040162306883764) (lf 8559964868217642598414) (lf 1135040162306883764) (lf 1135040162306883764)) (lf 138546787147806)))) (node (node (node (node (lf 1204357) (lf 16644595752) (lf 1204357) (lf 1204357)) (node (lf 105015240155279) (lf 17046683678) (lf 105015240155279) (lf 105015240155279)) (node (lf 12544200349672429731860) (lf 14227865684) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204310323415) (lf 8707610878401625505806) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 9740205152083120300036) (lf 112156629106755) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1515577) (lf 7896017206044386557996) (lf 1515577) (lf 1515577)) (node (lf 6510338079) (lf 1130517865612050452) (lf 6510338079) (lf 6510338079)) (node (lf 3178761) (lf 8707610882799672016918) (lf 3178761) (lf 3178761))) (node (node (lf 14295408773) (lf 95661806960656) (lf 14295408773) (lf 14295408773)) (node (lf 175926223028284) (lf 9298113871936450363438) (lf 175926223028284) (lf 175926223028284)) (node (lf 16577847527) (lf 1130533261996294212) (lf 16577847527) (lf 16577847527)) (node (lf 3227973) (lf 1062939679261392932) (lf 3227973) (lf 3227973))) (node (node (lf 30239724216359) (lf 16643325982) (lf 30239724216359) (lf 30239724216359)) (node (lf 110514274869385) (lf 963870382258569270) (lf 110514274869385) (lf 110514274869385)) (node (lf 17248936145) (lf 1153030365385375752) (lf 17248936145) (lf 17248936145)) (node (lf 3539325) (lf 1108015262517346412) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1409392645) (lf 107214061436974) (lf 1409392645) (lf 1409392645)) (node (lf 12282405043) (lf 1144008871808172072) (lf 12282405043) (lf 12282405043)) (node (lf 135804653068487) (lf 1144050659022061652) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249018041) (lf 7674737325460087685134) (lf 17249018041) (lf 17249018041))) (node (node (lf 9887797121270329483274) (lf 16913031292) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 516147) (lf 9298059827641410191404) (lf 516147) (lf 516147)) (node (lf 827459) (lf 1130538756467507222) (lf 827459) (lf 827459)) (node (lf 3162391) (lf 140747555405846) (lf 3162391) (lf 3162391))) (node (node (lf 12282159239) (lf 900819985864507408) (lf 12282159239) (lf 12282159239)) (node (lf 97926681079912863791333380) (lf 954862082686713908) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915977) (lf 140754334384208) (lf 136904835915977) (lf 136904835915977)) (node (lf 3473749) (lf 1107982276497424422) (lf 3473749) (lf 3473749))) (node (node (lf 57728185999399) (lf 11677319198) (lf 57728185999399) (lf 57728185999399)) (node (lf 13758980235) (lf 1135019264605519936) (lf 13758980235) (lf 13758980235)) (node (lf 1153052362329948336) (lf 7231862344203410636812) (lf 1153052362329948336) (lf 1153052362329948336)) (node (lf 1335312) (lf 1044942872669519940) (lf 1335312) (lf 1335312)))) (node (node (node (lf 7231862348606289805445) (lf 963877534855512118) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12685090997) (lf 13422362664) (lf 12685090997) (lf 12685090997)) (node (lf 778333) (lf 1130533257969762312) (lf 778333) (lf 778333)) (node (lf 17249050813) (lf 7674584206371291693076) (lf 17249050813) (lf 17249050813))) (node (node (lf 95667109314694) (lf 2684600336) (lf 95667109314694) (lf 95667109314694)) (node (lf 1126004373065187498) (lf 9371909854331165917228) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8929278100447367282850) (lf 1130517866820010022) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309863) (lf 936845490522816548) (lf 3309863) (lf 3309863))) (node (node (lf 253979) (lf 13422362640) (lf 253979) (lf 253979)) (node (lf 98531217821732469624815622) (lf 1117009267900710964) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429720636300764741676) (lf 792710509358055432) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3162467) (lf 891803991590617126) (lf 3162467) (lf 3162467))) (node (node (lf 8633859947400709554314) (lf 900819985864507422) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871693) (lf 112163608428616) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980582613) (lf 5534689832924518449166) (lf 16980582613) (lf 16980582613)) (node (lf 109955995164702) (lf 9076861061328427384936) (lf 109955995164702) (lf 109955995164702)))) (node (node (node (lf 10134610055) (lf 918844280247222307) (lf 10134610055) (lf 10134610055)) (node (lf 101717107957927) (lf 116554675683368) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126021967398977738) (lf 140754333827084) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 17249050873) (lf 792723704437309462) (lf 17249050873) (lf 17249050873))) (node (node (lf 46732801122323) (lf 112155286634512) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362592303) (lf 1144009971319963694) (lf 4362592303) (lf 4362592303)) (node (lf 15369543845) (lf 17181925552) (lf 15369543845) (lf 15369543845)) (node (lf 3178809) (lf 8560172045895129923620) (lf 3178809) (lf 3178809))) (node (node (lf 1466531) (lf 116554675683344) (lf 1466531) (lf 1466531)) (node (lf 44535120453641) (lf 7896107283534492270646) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438324271) (lf 96766150770696) (lf 69826438324271) (lf 69826438324271)) (node (lf 3285391) (lf 882806693846089784) (lf 3285391) (lf 3285391))) (node (node (lf 6936768500368374268044) (lf 109957605818398) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750395921) (lf 116561923440716) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826975260727) (lf 792723703900438542) (lf 69826975260727) (lf 69826975260727)) (lf 94568939094056)))) (node (node (node (node (lf 1204359) (lf 819749701120606252) (lf 1204359) (lf 1204359)) (node (lf 105015105872015) (lf 1144030862041055262) (lf 105015105872015) (lf 105015105872015)) (node (lf 121510330671253) (lf 14362083414) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372063017957968363702) (lf 828759097989333006) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1138699) (lf 1144026463994478659) (lf 1138699) (lf 1138699)) (node (lf 35737953542185) (lf 7527091331768779194412) (lf 35737953542185) (lf 35737953542185)) (node (lf 17114587351) (lf 1130534358286712852) (lf 17114587351) (lf 17114587351)) (node (lf 3293449) (lf 828759098526203926) (lf 3293449) (lf 3293449))) (node (node (lf 14295670933) (lf 136351119163408) (lf 14295670933) (lf 14295670933)) (node (lf 581699) (lf 1135002771931267118) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 1130517868967493702) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 8707908128071660404772) (lf 3211591) (lf 3211591))) (node (node (lf 88859811120685952352403462) (lf 94562295316510) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128107132035269) (lf 9372080996614564446262) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709713) (lf 1044909887320686600) (lf 15906709713) (lf 15906709713)) (node (lf 3506559) (lf 8560181064089500958776) (lf 3506559) (lf 3506559)))) (node (node (node (lf 4630683653) (lf 1144021519413788718) (lf 4630683653) (lf 4630683653)) (node (lf 16308953267) (lf 100059853537320) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553951430) (lf 1144052852273938528) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1024123) (lf 8781541969884674048014) (lf 1024123) (lf 1024123))) (node (node (lf 13758472325) (lf 963886874261880899) (lf 13758472325) (lf 13758472325)) (node (lf 417835) (lf 1117004869317263404) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 1130504672546062372) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 7231871364596804927524) (lf 3408159) (lf 3408159))) (node (node (lf 963870385950048390) (lf 100062001020944) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 112713432342661) (lf 1117002670830846004) (lf 112713432342661) (lf 112713432342661)) (node (lf 1117020816129425608) (lf 138005219033176) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3277145) (lf 7674674288259443916838) (lf 3277145) (lf 3277145))) (node (node (lf 57727112224777) (lf 136351119163422) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 786496) (lf 59928551710789) (lf 59928551710789)) (node (lf 2023667) (lf 8781388846397831544844) (lf 2023667) (lf 2023667)) (node (lf 16644333584) (lf 936857580050448454) (lf 16644333584) (lf 16644333584)))) (node (node (node (lf 2617319431) (lf 1135007172595253302) (lf 2617319431) (lf 2617319431)) (node (lf 6936804533563976614036) (lf 136352864206888) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1007711) (lf 1130484879725854732) (lf 1007711) (lf 1007711)) (node (lf 14093884496544365527102) (lf 1153011674492731412) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11678113926) (lf 100059182252048) (lf 11678113926) (lf 11678113926)) (node (lf 8389140541) (lf 98967723868206) (lf 8389140541) (lf 8389140541)) (node (lf 7047258149) (lf 1130534359494672422) (lf 7047258149) (lf 7047258149)) (node (lf 3391789) (lf 140749300858916) (lf 3391789) (lf 3391789))) (node (node (lf 120958896734348) (lf 13690830864) (lf 120958896734348) (lf 120958896734348)) (node (lf 127008023044231) (lf 1135006070466150452) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127639757) (lf 6789140484234552836104) (lf 139104127639757) (lf 139104127639757)) (node (lf 3178857) (lf 9076689888258703278118) (lf 3178857) (lf 3178857))) (node (node (lf 11068316684945203691532) (lf 100062001020958) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 130306960629957) (lf 117661166649416) (lf 130306960629957) (lf 130306960629957)) (node (lf 16711852213) (lf 7305577264003856629774) (lf 16711852213) (lf 16711852213)) (lf 548894))) (node (node (node (lf 13355901063) (lf 13423370312) (lf 13355901063) (lf 13355901063)) (node (lf 135802102669463) (lf 16643784744) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389402717) (lf 138000521609230) (lf 8389402717) (lf 8389402717)) (node (lf 3195139) (lf 7674584207470803320854) (lf 3195139) (lf 3195139))) (node (node (lf 1243039680132456466) (lf 138546786926608) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 4228309023) (lf 7822338317239982850094) (lf 4228309023) (lf 4228309023)) (node (lf 7047274567) (lf 138001058037816) (lf 7047274567) (lf 7047274567)) (node (lf 3359035) (lf 8560181053094384680996) (lf 3359035) (lf 3359035))) (node (node (lf 55528894341157) (lf 136353803845648) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852101) (lf 918834385984782390) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943791) (lf 7305739390291907379208) (lf 16040943791) (lf 16040943791)) (node (lf 3277175) (lf 1107986675215024184) (lf 3277175) (lf 3277175))) (node (node (lf 8707709974640019669132) (lf 13690830878) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027432137) (lf 138552156323916) (lf 14027432137) (lf 14027432137)) (node (lf 13798700558169410289718) (lf 7674584203072756809742) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 10939269160))))))
set_option maxRecDepth 524288 in
private def p27777 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x69470b806100b61d94711820300b6018410a8e3d1c7d3906043808900c2016c02a80531bfa3d4c6ef4e3d82e60984043808900c2016c02c81ab0a3e14547208e3b0af2169c71e4f53848e3d4a3b2c2130442080c3b246f982021ac437c4f53801a000427d84df20b51d960308e1702b63e0c7c6817304c2021c044805901b202b400a8025027e40ec21280611f0e0c94674826100b23e2427d905d1ea610ec7c785791f1613bc1ed834d081e14bc3b284509ea73d4c23b505d864a10d42028f8f0af23e2c7b4c4ef07b60d327a9c17308ca40cc21f4f4f881e114270bc15b04c2039c02f805b00b2385c8128f4f01ba38427a7c261204a03747068c7d07a70e4c193904706c212fc26484390866386c23b83d3077200541a44e1b87b2100270bd05d0406056c07380870112017c02d8e171e923cbc70882191ece335c193826100b203640568015004a04fc21c843d08663da423b841d07be3d942bc8e199ec60e5481043df89de0f7c1a64e178406021c044805f00b601647958f4f1c1a0e4c043808900be016c02c9053208e385428c851d1c32386c2bc85a71c2d3d3e101832704c2016410c80d9015a414c00a8025027e10e421e84331e9e0e4c82384bf06920f6c1ec847719be336c670857919b93d3e7a88f4d1ea615e42d38f4e9e570c9c7958e09199e0e4c06c80ad208e0d8400a84bf087210cc1a4834b090e11da82fd0570a594176130904380b2410a377c00b00021bba358c7890d611dc63c38770a0b714b40c190578d921d823abc393208d19f627b8055069115e6281800f001a136c2a0852d0ebe19f43ab8771097a17dc2bc50558a320d9a0adc15b04c2039c02e805f00c2016482a90571d624094749505781ce017c03080590282415c82c8f54a0af039c044805f00b601648128e111ec2399c06b8025027e109480a505582b6098402e805f00c2016482a90571d2241660b981a4a0af09840ad905500ba017c02d8059204a03746f150558282415406e9056a02b104c005800120291bbe08086ef08a11b263c486c8a0af021c044805f00c2016c02c8e0f1c72377c0b981ad0826146c28a8e3f065a38ea82ac059204a0c9c043808900be016c02c800f0002414c06e8e131bb6385420984dd065a0ce470c87150a321a041b3873d084a1142829c3992043144c82346cf89f613740068001204214b4059876903021a3634686cea0a3021c044806100b601640b98215042638fc6ef8e3908260cb481d8e3aa083386451ac41306590846108820d05ad0cb6007800109ba13ec820415b84c2056c07380870112017402f806100b628d48248141065a414471b82131ea9414602c800f0002411c27c85210a26399c7b08f630826411626e90418a5a402c19c432d865a039c044805f010a0164005800107620ea4289832706ce10948208e671ec2104c80ac4510e7a1e2435880fc946b017c03080591f0a410c797415ba08a0984043808900ba017c030805b00b2056c51a9051202a411c2d385211d2e0f1c52a50158b5e4052828cde904263a4280ac32d00ba017c042805920823a7251ac15b208a05241968261010e017c02d808500b210042d7822f0b5a41041d68e1d04c20364012813f087a18f453480b31469056e822840100b2016c13080870112017402f8061202a3a8c7468de5073205cc10f80d90442086c7538ea9004a3ab427d815a8ecb1d94827c7770e7d056e26e8ca9001e000429587610d021c5419c84131c96056c08882d70b86090a056c0ad01b140560a082610112017c030805b00b2413c7048f2d1cc23cc406c839908260094799813f084a4052827c32d04c2021402c9040a02b1374007800120220ce235ed0150d7941361938360a09337ac1098e92a08b039c058832d04c2017c030805b00b212348249044a09705cc0d55049810e02241ff8a56a08f0c9c1b150379d460c9c81b504182e6410281ac327206941161f383b701b238dc708904382e6406a820c1ab0a2a14841d6503f804a04fa817d02f0d7940f62ba82288d2b1a5435e503b8a2a06aa326c63f0c9940e61098de6a06f3a8c74690358a420d8a819c51f035540c6244811302bd40be3cd874a822f042408b802aa05b0734114502b890e108a814c32706cd409e193852106cd40960b985210359408e38a87890df11a963be86a4a04313ec80646b38eee1aca3b6c77d0ed9403e2df85e68ddf403c35846938d261bba80fc6430cb140763c48714a03714840d550198eda1df438b46df8f1e1b7a34ac6950e9612aa80bcfe90e9940563cd878aa0271c6434286b301f940462288715201f1e2439e46698c8a19a2806c00f0002137419b852d20171c543c48760a0131bb43c28790a00f07341125005852a0b44116500382ea05dc16b5001839a07f2348c6910d5603aa7ffcff506252ade16f82dd156d3ff638486eb8f1e1baa7fdc329065611da7fcc2371fef073417382d69feb3fa43844ff389e60d2a7f8c7870da1037606e801d01bd3fbe38383128f431e847f6c3130e1f1a4c3874feb8cfa1d5c25e46e78ef61b9a372c79b0dc93fa63c7878c9fcf055c17c831702ca3f963838fe38f361af27f0c79f0d8b1d4c36247998f361e627efc2e703f13f763af87870ead0c6e3cc879b0e0d0c6624b8a12855f0c6c1578318895f055c24b82f902c512b625784570959) (q (ReplayFast.packedGroup 6 0x19aa337c2f70ead17462f085d109ad196617285550ca5116616f847f092610e62558433862e0f463a887530e190f361e6845907a11076245865887bf190c32c85bf09da135a1e9c171008e13d412c819086cf0044340867e850b12ac32f82818f321d2a10fc30d0af1086e26f8180801b05cc13d81aa8017002c02e800d00c23a8c0738eb10b5e3aca044c2a90c79021e1858668801b002c073805d00be016c02c800d1d4a37ac82480de801f1a2435a400d80be0034005805d1d1a16bc74e400d801a002c02e805b001e021c2cd8df0810f003c005800d00b2016c02e80df042608546f8400f801a002c02e8ead0016017402d8de500b2088406f400d80b205cc29081a9001a084c00580870112017402d9043043637b413e814f055237cc6eb8a5f0a060e641c98def1bce104c007421b801a084c005852102e6021c044805d00b6021402c9053208e37bc1c981551bce1b3c6f0805109ea09740c8400d8a420c9c005805d00be018402c903720a60d9c1c98ea9084a3a9c750800b00ba021c04484fb02e640343679015078e39dc7258eab00a2097427681908017039c02f806100b60164006800b1c6e3e1410d8f548017003402f806100b6087c7968e0f00163d74107c21901b9002e006805f00c2016c10f8e0f00b2002c06f415b8832107423b400b801a017c030821f0016052479e400b80be0184006821f1e5a0a040ad80870112017c030805b1c1e016406c8027002a0c24030805f19aa05047328f57041e3d640058ec109d60f4a005c029002a017c030866f048e002c7a3420f804e005402f8061146a3d4c7a38ec109ee064402f806100b6383c107830919aa08dc39f82d68503003402f8061043e052479e828100b2016c030805f001a087c06f8e0e8503003402f806100b6087c7078f2d02b6021c044805901b200540128027028204fc7328f57084a40547a38a41073e3d647a98ec109ee08bc0c7421f801a018402d805902e6087c71182811c7e085428d81a885030034030805b043e388c0b9805907be0d8471d81a9034a12fc13d8285050238bc030805b1906021c04481411bbe38e451a84331ea638d416b8dfd1c82079c0c743df80c2003402d821f1906388c0b983df04f60a04717821100c2016c0a08ddf1c7210cc2d68e3a8867021c044806100b628d47a98e351bfa390427b86f887bf0034030805b043e388c0ad8173010e0224030805b00b205040a490511c6a290452481ab073e147c3b2421f80b2086c10f436182e614540d4421f80c200341b0815b010e022410f400b80160e7c274840f0695087e7c381491ef205047378ce900b202ac0b980dd01b2088410f8015004a3e3409f828105ae0f7c7c482e905da062c76a866f048e3e0c1cf8a3a87bf33a451a8f531f063b5427b83d3831e3fe40c8436180b20d8410dc21301bd02ae055821b01ad0d86212800d010e02240308141029204ec7378f87202a3e0c06e821f044205cc02c80d9002a40ec0308f8d1ef239bc67481731f123d4c76a84f7031e06441298ff6865b17fc25a852c815b009406c400f801e0004822400d8df6039c043808900be016c19683611c2205240a08e67001a02b210bc23f05ad02b679f832700b203741b380d9042e086425f84cf0a3a144c00a80251ece3d8c09f8f53051a3b0c11b8190801b3d840a48f3f0282399c21290151e9210cc21c8cd7064e016406e80d9015a083c10c8015004e11dc7b3841d07be3d942a58e19064e3d4c0068ec30b7a13dc26b835b06950d8637d805b00be0d8470981411bb6378c02d805f18fa0c9c043808900b2414c1e983671c2a383428c90409bc71bec02d805f06c2384c0a08ddb18fa022402c8425202a0f4c706436180b203640138025002a0cb406e8219042e414c0a481410df60c9c0ad80870112017c6f1836706c204fc25f851d07260a3411b81911bd23cec7a08f430d9e3af26f4ce171bd23d347b68e690cde3b1a70bcf511ede39ac3378eca9bd3385c6f48f4b0d9e3b1270bce630d9e39326f4cf53146a3afa6f1c05920a6052421e813b14921d962d7863c865b050437d832701ce021c044805f00b601647978e611e623cac20990531e660cb480a8f35084a41523abc2df062d1cfe27980550df307ac0c7400d89f6003c006854109b612f47ee852e8d0b1a1439f84508017002c00086f905411bee02c90430a420c9c09d83668cdf139400780010826091c19c9023054115e6322866e8877084c06e43d98eee1bea0adc26101ce017402f806100b601640ad83d9087637a475184351d2110ee130805d00be016c02c843b1d4a3a4c82490248877098402e805f00b6016421d8e8f1d1a378c1c990470a32147474c8e9b0b4e3a5c06f805f00ba01648298e95010e022410185788877017402d80590a4240943ab90391d410f6613080e700be018402d80591c2e0f6471b8f851eaa10d6109905887b3385c02f806100b61d9470780dd00be018470b87651e5a056c7a3805f00c2016c70782191eba080c13080870112016406c8025027e0f6421d8f5f0b4e3d6c2bc85ad1eb10f66130805900be018402d8e0f01b2009409f8015015a08647ae8203064a335404380891c363d641ec8435080a3d7c2bc8f691eb50f66192847707b21224279834c9c370c941cf84e91c360d2c71ec40508ed1d96130805902e6) (ReplayFast.packedGroup 6 0x1e3628f827d1cd1107e7488141083d195601a8e9b0d9d107e6b086551d86017c6f985010f1a3b9472b907b0d3e1d2436b80971e22147420f4e919ac23b946f98e7f00ba195476185011d223da2755c7050ed214ba37ec42b1d551956839878c883f1a7c3a486fd0d421c143b48df30a5a3cec26c8f0d0b7e3c4c31486550c463cc42f4441b883e106a717c0531be614b479d84d91e1a16fc2108f2b069a157c71785e68f1b358477d8061210639fc3c68f499be613fc7a4503380fa05cc1449032a1073bec6f990818a460ebc784907f88522f7a755c26b1d560cb627e832c86730c7419c4f8d82d606727b4c16b0a023e327abc181019a3da279ec16b1f0e08147ab43378cc218720c0ced71ac237cc00e8f3d066e0602798c2611e613d8e2768f62865b1da43c1832ca0fb37cc1c881731c9641d4130907d1cfe3aae38286a10d763aaa83ec7830ed237cc130827d1e2213f4196507582e641d27aac1731c9609f4788842b1ea941ee01880928f1b1e34049507988520d5a83bc05f20ee05cc761507780be01747618e7f20eb09ec7254f678a3e3d9a839c081204d41c68058e3486c70c9c1b1506f864e01fc21e83648eb315ec25e87730f121d62836c0691ccd0d8e1b48362869737fc1a580e1009e36ea142c49505091dae3c4876aa0d7012404e5069836a09a435a80968d4f1e1c35347758efa1dd2833ce671d951bfe3cd86ff058104060778413007e0402832c5bf0c390d4e18f83529d6310bc1358eb0a0c70334098506184ce3d6a82ec3270a260e741b1505b82e6392a82ac6110521408e0369022a0a303bc209812f08a21aec3828740a09318442225045864a0d2a821c47108da10fa820c2d104453dbe1d18f6ea07f00fc20980ef067204bc389903b8f0e1ada81cd03f01ad12e625c84b11f1b099c0ce4ea1864a013c7c64781896e12d4258842f1d4209ac39287810bfd40de10180dca0473d1c80dcf3f012f05ac04b50159bfe03846dd4f5f84d2099c7af8f108e7b1c5420987890e7a1152806c5410aad3fce077812e9fbb084c1b04f3f9e7e1c927c7c05f01253e361f183489f17017404943e187c20f5423b4f89829e024c0188e569f0f14141aa4f85828a395a785c60109ad0a1e0308f4685070a0c14382d69be737cc7854f838f121d6425e47818e921e027bcc513072a3dbe274853e9be737cc76b4f699c2e37fa6f9c5ab1e25142e0b5805f012f142c6f9409584c206aa000c0950002025a7b3c27d03553d9618e803506713d8e2df86550bcd3d860a28e7e9ebf10f473f4f5d83aa0b5a6f1cde30e293d6e0b5850d03393d6628a800c9eaf1c9479f819a9eab0aa453e4f47863e142421383569e8708541b04f31848a0a820c0c0591e8e358403a807100e63bec73f8ec303023cc41bc8f089e633d0c784831f08523cc41ab4f479e8e06e40458ec301023bec27f831f00fa39fc02c8f0908523cd41ab4f479e8e3d461c88f089e8f3c3402c8f47010201fc7618e7f0a023d4472b80311ea7024c35087050ed214b27a8cf4b1e9b053c7724f4b8a02099c74a8ddf1e753d1e7a38efb09fe01640498f498d421c1439383549e8f3bec0188e571e1213fc18f80591c6a1d7c3c3871d06ae10a40a08e7e9e8706dc0a98ee49e7f1d2436b4f358e4a3cd4293433783e2030c1dd83e31de600d419b4f3d8026007426d8f0d09ba07c477983e301853cee26d852c9e633cc42964f358e921d9a798c7650ebd1e3601881411cad111e19383970f191116222846b088d3cbe04090349e5b10142214f2b8b7e13cc26b4ecb829a395a759c41306713ac67508ea3025d3ab61928ff29d570174097800501253aa61388e949d4f00cc0178dba9d4b0c7c1ab812d1d47398c3914ea18a1210bc1ab4e9d9c6a018474dc76701263a663a4869e8527147403a836485230a4416582929d2f139c31c853e8def05a437b4e9582d639aa749c16b04d206dc0ce8e919bbe14ba747c77d0d5139be0b581b5033637940494e6b8a0201a40ce4e698b7e18b43114e6782d603bc133819d025e399636a8e638eee1ae2730c07b06c5392e040901a9c830b7c16d82dd153538fe2348463061619aa71dc60b010d38e60b8804d031517c617c84970d1117ae2f884c30bd538de31f8485016619642aa81e30f261b8e3bd86e29c6b13fc2964e2f8c523c4a20dc41b08ed388e2df85e89c3716fc27985e882170c9427b81930216047c01580bb06993866184828a830313fc2808f54807305a401c81dd0301385e05380d69c2b029c06146258c8a190c33c46218c42132c31246f58f0a1bd2709c61f0c3a0a242204e0f84fe1102706c0a701b1073e0ba81cf0055376e0308dda9be709a40ce4df18042135a6f7c50d06ab0c7c1aa4ded813e036a6f5c31f00da0d5a6f4c23705ad379e0b9851b09ad37967f886969bc71e2434c4ddf9fe21d7a6edc31f06aa02446ebc71d0f0e1a5a056c01f015931f61c78375189d1cd63c287348f1b01241a545c589ae191c2e284768d1f1e34347874d0951193623f864c946b0c7419b4351863e0d423b2c7870e391d5e1348a408e7f05a40c0464f8c7e193a37cc6470df11bee18e84dd07020cda37cc5c108ed1bde12384df007a060a367c4dd070a14b235ac2a10da21e1c37b40eb87ee03aa344c43309511a06243833b07cd19fe322849f0c36))) (q (q (ReplayFast.packedGroup 6 0x1e023a3c1b71e951d161728e3686c70c941b144b980d212e23a1c3251e551cc60369060843705a410d46598c7e19620b0c15702c105960ab8164830705a40c14335863a0cd20b1c15702c5067e0b5819e833305ac0cc4357863e0d5a0cdc16b03351976320865c8ca318fc3284359863e0d62329c63f0ca5197e320865e8d770e1435d47118c523d8a363c7110d8d1ab638886ac8e0b1d4c3a8468b8e0a1a2a350c7050d410ece3a483b28d0f1d2434347258e921c92396c77b0e591b6e3bd86da8d571dec35546ed8f0a1bb236ec78f0db91a0e3c786828e571e3c39546e98f361ba2378c79b0de11ca63bb877e8e071df439842358f1208d20e5c78903951a8e3c486a28cf71e1c33d44bd8eba12f2380c75b097911863a384608dd31d0c23046dd8e8a11821d9c72907650b0638182c08d071c0416042358dd208d20e5c6dd0395004634180108cf719ec00846878d0e0042345c68b002135860338f86998b01b47ad4293864e0a4a143c37b050d138e1938e608073138c01c481580da37ba20ec64308391bde0de86f6801b01f400640ab80f202aa0ebc17503ad199e32286668cd71914335466d8c8a19b20d4c1730351069e0b981a687730ca41dc419382e2064a0c8c171032106360b8818c831f05c40c74347864a0d1a1a6c3250699152e324854a86cb0c9c1b2424382ee090a0c5c17103150d261928348868b0c941a2478d8a3a41ba3c1c07d1eb11da603c8fdc8cff0c2c33f47418102409233ec3250cf91bf67608ef10a02095a36cc06700da37d21b1c3dd0691001e16882cd0519000e0018147000d095e1c281a4833b14040b581810339001e73f800700d63bec00186fd00c637fc2908ed7040301cc0b982130351001e12b80030dfa01cc00386d90a420d8a0fdc1fb058e080239dc397208d1bf612b86fc8e67033c095471d80d205ac7f98e651cd50cb61c2832c8e2b147482346fd800639fc7618069000e37cc2808ee50db206dc1b48f0920ce0c9c38a80028db33c2473f8007064e000c6f98ee50dfa3b0c0b58501036e099c73586d90e0a1d043b486cf0a5a3bcc26c8397088e103c2288715884a10ac1498f108dfb000c00380750a42411c76b800700060e5c7798df309ba05cc0038521000601d40d482151e1e13ec78485270ec21e2438a86bb1d951b4603a90468d7700fc19646b98a32411a35bc07520691aa62778ea08d3f0c247fc465780e61a7a2dec7050db10cde0db8f68800f000c0a6800684f7145c19b4007800e095e0a98002812b127c10f40079cae37cc77d84ff1dca3c240038ec3036e09ec12b40079df637cc7728f0906f2395c27f831f000605cc039827b1cfe03bc214800706ae3c44391851f0eee1ae404a8ff284f7051c00142579cfe10a473341a5807e1b3c805832c812f06dc04b81819bbe14b2003c31f1d61000e6f98d61000e0704772800300c241dc77d40038da2001c6b08df303823b940dc8ec30006020434f8f111e1241d473f842b07223b5c0b9852109fa392c1308cc503563fcc82886bb1de61c143a0878308a217fc20785bd09e6095c2f786571e25000e0d28e571be63bec27f831f1ac20df435b842506ae1c843be86a90e3a1e1c34b871f0f121c5400381b91d860704772827b00fa01e40c084451bfe023c37e80030697080c068427b9be6358400381b91d860704772869f028a11120d2cdf31df613fc18f8d6106fa1adc21283570e3a1e1c39d86970e3e1e2438a800703723b0c0b981c11dca3b5c29180311e120ebc196808f1de60c940c0869f088a09ec0068451034a12fc2078213069506066f98d61000e06e4761801300f2060480a46b79be6358400381c11dca052435b46fd82e609f428f81a68d6f1adc73f46d19cae37cc6b0800703823d320d5c173035606a413b82108d6f37cc6b08efb06fa420234fc1731ecd001e6b08df31ea2001a32ac415083f1d340d6c78f0e65001e6b086fd1d86017c0d6878d1cae3d8437e8ec31be61404297878d1cae37cc6b08f09083e1bf476185010caa3bcc029816b084a1d843af87670f121e1c3a487150d6e1b4434f819b012600041018007000a3a9c7ab812c8f1b358437e8ec31be6140475546fd8f1a06b420f84251e1241f46b0432d863a137475941ad883e109476b8d611be61e3437e805900be017402d8ec31cfe37fc0b98521087a084c78881ad04c20cb438286a10002002c70b8dba8dfb39a40a0841f1be63c24772878d1ac239fc37e8f11102a147473483271d2a38bc25885309c5f37cc32a8e2f1de53a566b087670e921a7c04981591d4d205677281731d863d7c40a86110ff939a63c68d611be6107c72b907b0d421c143b48155087a3c4427e852e8f1b3c246b08df3083e10942918efb075e0c7c27f806106ae1954392871d1de61d243c387670d2e14b479d809309b23c347508ea6883f107c3c681451cd23c443c6841f1e12358472b8e951df641d4761805f1ac239a47888e571be613f4755d07b1d373aac3504e9580c23d1c6eb907a9cd31e3420f8f85083e1e3413f8d611d2a3bec28e8e689d2b01847a4907a8f1b39fc20f8e951d863584784805d1f1237cc34f87490dae3aa43c68f109d2b3c2420f8df30a463d5477d83af0852296a3c6cdf30f1a3b0c28086a10d3e1c143a487270dae3a541308e690a3a3bec748c31f20f1) (ReplayFast.packedGroup 6 0x12941b487191dc6394473c881508521c8c3b28e63209e1d7c7f9845104e2103c7768eef0a4e1c4426d8eea8e330da40db87190ebe221238cc0651fe21d9419b88151cf903f6214896c812f025c76380a3072e3afc76280fd029a393207ec03f0d76104c38c86b3028e39d407780fc812f028c1cb80971c0638046fd879b15f7054c6fc479b8a0206dc36782570ebe37647f881431bc206660348336812f054c0518397012e06647618369028e1e6c0a68e831cb6104c01f80ef20263c8c19c84e10b4a3c7a3cdc0a3012e0e5c7618199028e06dc0a68e791ca203bc01f86bb0826404a39ec73d0d75066677b81b71dc1025e0a9806501460e5c1b480971e2a3b9c57d8267028e3a02064ce7b04ce3b8204bc0a300ca05ac1cb8369012e051c3cd83d51dd23bdc741831d04ce053472d80ef007e104c5ed819909720324733833897b71b4c36a83671cc6031c095479b80ca23f41ea86291e450f56297875f1fe2053428083d5066e39ec12b8e48812f01941cb8369012e3bb47908ef90a021e6c12b8e6b0286397204bc39706d2051c04b829104e210ac5224afb8f363bd213dc5bf0c5209ea442c3690a5d0f56774850107a907c61dd83c1018607c478b479b89ba0672332c03b1bdd106620c8ed0894b14042868efe825b1444319853e81473aac09680a30086051c2528de11c0237f4214806b029a054c6ec85311bf237d4133850d1fe63a8c1ab44a58cca3aac09680a30086051c0a681530a6212943cd8e771db2019c21483530e46398c7688ebb1c9e22061338ff28f37051c0968eab0cca028c0a980430a621294033879b20fe3b9c7628267102a143439385bd033e08142ca8f188f3719940a3812d1d56028c0a980430a6212947888bde894b39f47718ec104ce3b542ca8f03040a2dd457d830909491996332807301461e1e021809c8f033a042138e888ccb054c755812d0146051c0a686651bc237646fc8e031bea380476b8dfc8d5310a483646658cca39e4771907f1dcd19963328bdf0d523b2c76046a980c6099c3548ec3036e3bfc72d881508521bf63918e631fe51aa61338dff1dfe3bf472a87471c961bf2332ce811cfa39247418e75036e140440a82570eca39ec3af86a91e763a1220cc2671bfd0f567708e511dd2095c773412d800604b400183d51d6601d43c08e1287ab000c7558787028e028c354804309d241141a4848707aa14c433283f91422000c75580a300861e1c2748349208a121c1ea84191d4a051c35481530a6219941fc8e9d019a1e6a43bcb0d02522ba23cdcc1f09422c3c0948585061a2e2c252c4a50459199600181530832199475247898a2218ac83246658f6e1e1c25086650b2a3a9a332c7871d4214443a1862b0b7e19942a58623094b0b4414542658f363b42051c0a3028e000c09682651b4e37ec6f08e0107863c4c6fe842917b605346ec84130f122fa2132c003014604b40a382651d62053425288771dca36f243bc063000641fc7788db91caa0c7401d80a1078603bc20983350e2619ec43b88810f13121c363c42308e20f9a252cee51b59099600180a3025a051c1328ef2894701cc3c74461885210ac78242938e061c5a132c003014604b40a3807505261e140a681530522025c03184611dea3c5478d8ec504ca3b9a230c063094611840718db71b6a37041328db089473c8476382711e1d11862308ee11ca23bb475e831d09ba09c4251446188c23afc7268ecd063a137413584a3885640fa230c267126d025e7418e791cf63a2473a84dd00ca025a132c4dd012d04b63c480750f02398477a83811e29028e0a38f091bc2369c73780031c02028c7018eb120fe37f2051cde118f231ec7898dfd063e01ac21484ff110a0d5c38f87231cc6413c22984a3094a05340a98dd91bf203bc01b8ff3025a0d9c13284510146059420886c708c13c4e6f0807505261e147038df504e210ac5bb8beb05520a42788ce81084e3a24745862f17c53c3e2158b769e1b13cc1a44f099d5639bc0a38ef3000514c6039809c8a5f14c4258852e9de72f7c7798ee51df736b42148dbc9de736e4772c0e312ad3b5e0db826708521c72765c4291d8912de0b58267066e06dc0ce86d3096e0d9a761cee71e2a06dc7624ead88423ab2755c075209939be0018e6f1d563ac4759cdfd06e63802758c0750f013aae835807300ea39bc0a380031d62038c0a98ea10a2218ac7b74ea19d420a447554eb19b720dcc6de4eab9d3a3aac77e8f05085625b2755c3731d8a39ac49d4ea79daa0dcc76c4ea59d260dcc66384769d433b8c1b98ee69d3b3a041b98e7c9cdf000c73780750f0d3a561db80ae9d27330c23b40119cc6004273fc309200939be001904d0f0d39ae13382691d1139a60718db29ccf19ec3894e65a01638ba730c38b06fe3bda72bce2f09ba00fc3b0901d0671392e3548f009c6f13fc1aa4e2f89ba14aa709ce010716380a6ffc8151be73cfc6624def87861bea6efc5bf0c7936ee7628f1b203620523c3c7871dfa0dd478a479b9db606dc75d478f842a146c0d447898f123bf41b58ef48f130dfc1b98ef08f0f0e2c1b98efe8f0b14841b247818a260d923bfc51f1c25037e03b80de8efb01ac752477b8a023a4a3bbc05f1cdd1d761be8e9c821705c408540978a02025a3adc5051e791d4e282857a8ea3017c834474980d6)) (q (ReplayFast.packedGroup 6 0x1ac21484bb0e3e20347ba8367042637b2228c06f08a23f5c3b48f75013a0e747e48fd5097714340a98147029a3e9c75c86a91ce5114622a84511fa9115627c850104023dd2228c4b308aa11447e8445588aa3f24037839b0139115627f8454896b084c06b44b3814e01bc06c445588aa12963b2813108c3051c75c445589ba1d7c71a4451812e375220cc1531f4d0ff628081b903350fbe379827487d3017c0dc907a86a70fa423383ee866b00fc19a42d992fe26042258978850715b42da40a389ba41c433240979cca1992004c09700e6002405190271bf9028e004809701460da470082831c0a14140a38de100d610a409887231cc601cc0a681531bb237e47f9826104d6412c28f8e068507380418f807306d2146c8258261029a051c6ec8de100d610a47f98e630e4604c425884ff207e380c1d18dfa826301ac748412b8e9612a2004c097001201cc28a904b04c206a410180a307460da4001814d028e0d4c071813100ce04ac2ba8f430e2239dc16c8e4e82570da40338283063e0ff478c8e591d02358401f80ef0e3e1c8439187751cc61d4c09584bb09490ff603383690e661c7c3908723203a1dd473183fd08523fcc72785ab1cbd0ff67438e490ea600fc20984b3067104c60398515209606a41d1839d0a460da420c8ef11caa39f476a8063041a04c21a9c0a3001214f44b842839cf6394c1418ef5085239ea098cdb91986098482886fb08c100260a9800881ab12a404fc6dd0e990026004809f00ce000c1a780a306d20e9c02480d51cd23b6c76c84ff06aa1c8c3b2904f0ebe1c6476e84ef07c60d3420781470262114216cc42905071bf41a940d5813e002406a8ed8826310a473b40d592da10a40a38e7681a708dc12f4009812e01cc0a6809f069e1e3c00180a306d20e9c02481470012034c78a8ee70e223a046b087210eca1dd43af84ff0a4e12cc3a4857b1e36080c28f81a881a7019c39987231cc6034c7748e831cb610a47f9826104d6412c28f8f2081a7038c06984ff0e661d943af87230e52413c73187210eea1c6429384b3096a0354101857b1d0e3c9421483e30db1035603381a920b2147c13080d5085204c40668b0c81ab3a243c085fe81a713fc39987650ebe1c843ba8efb1b5a36fc6d580ef0a4e1df425980cd0af500263c7896d01a6331c3888e811ac210bc3908f1b1d1e1c0c28f83fd07f606a4825847d04060834004828312960b642f840d38e6610a43b28e830ebe13fc38c8e850b4a3a2a04fc09f0b7a3b52064c1d509ad002606a800901a5027e0a9809700e605340518369013e115406484191dfa1c4472c831d09ba148482d84fb007e051c29381a904c23a043af820300c603bc81d8771025615ec06384bb0cf51156001809f01c6025c039814d0f1e028c1b481470b7a330c77f8f031cfa39546dc84fb00c603bc22a8f050a3e06a4825820d0df7057414144559dc63bfc2f9842b04d63084097863d207616943af87191e0107c63b08526813f027c03181470b7a39f204fc09700e6028c1b4800308aa032420c8efd0e22137429084fb0a4e026c0a681a90ec21d7c72c8203203a1a9c01f86fb0cca03446de809f03e1115604b807308aa409c77f4455828e025c039878f01460da400185bd074e3c0c7718881009225c447c851f0352080c4a58455053e0fec49483bb0bbe17741a648819cfa11844b6473380ce35841a984291d0d1cbe79a83548e233b643c78f18884310841a646d9910a11422dec09700e6409a22ac4fb0e5e1c0c3b887630af612cc29344199dfa0e7478a43d58d7609ee8058526812f09ec04b8df684f7025c75d80a306d2051c20c8153012e39dc18f814d07aa0e8c28688151da61c7c39187271cc6413c2de8455085209ec72744198146025c0a9814707aa0e7476a43d586d209941ea8e7708323aea1eacebb04ca01941b48ed91daa0e5c1ea8eda894b031c1b3445580ca05ac0a98147029a3b9c7408e5904ce03bc01f819f0e660d9a149c3c10df503f614983fa81933bf41cb8ef4812f028c1b48097073a0e8c0648df51c0237f46fd86d90a1a051c6f0842906ae1c8c82780fc84f7104c22840fd829a11442098dd88193028c04b83a3073a0da40648ec11d8a3afc03381471cea10a41a98723209e053422884131c990326051809706d2000c07e80c9102a1c9c2de87231cc6143418f806502d6054c0a3814d04f63b9c7408e5904ce00fc077819f0e661a2a13dc8150e4e16f4391904f1cc61434032845504f6394472482670852220222ac455085225fc22884130c6a397a22ac5ab1d150cd620983348193028c1b488150e46398c03283a31dea054c0a3814d019239ec729833788523fca13dc723209e1c7c80e803f082611541fb833481fb028c04b839d0b563c1a04bc0fd1c0203f404b80a306d23bf40a98ec500ca3b0c773875b1b763c6413d8f1c81fb025c051836901fa37d47018dfd094a1b640a38de108520d5c39385bd066e2bea07ec0a3012e0e9c024836900061c447638ec100ce13fc1aa87230eca413c3af87191d9213bc0a38e75085203f40718db107c63d3c1a640fd81fa3b02388c1530e212216207879b89e60d32388c09701460da43888ee90f363bfa440d063033d1e6e40a87231cc601940a3814d1d06396c21488808e33136c2934711812e028c0a6814700ca) (ReplayFast.packedGroup 6 0x63c26c852c896b391c02580111b4a12d47e880e511f112d60088da5006600d40188f271f7a39cc27b83dd0841114601881591ce506ae05380111b4a01847ec81d71fae13ec02581591ce641ec34b81ab1eea01e406c41d783ae3e5a1b1c4e9073e0d2a1b0c0531d590d2e0278362866b01fc810427789ca28d20d5cff1206e066a0c5c505005e039c6ed40d1876a152a05ac0771c19023e283805f01ca08140488de50335012e7ec80111b4a02d4016818b1fae0d2c0688dd5009e01340258fbd1e4e39cc0d884e51eea3e5c3b48e4700b616b47e880e5011e1a6480e81691fa903467cb818b1fae00b40098015002236940688f75036206d47938fa700aa01447de8e7304ee03447ba81ab1f92141c0088da500be13040478e470d2e3fc431c825901b6080c0cf8261055909de0088da50026005407080d91c8d06ae0088da50a2606ac07380e11fa2391c1cc84e2835700446d2805f011e1a6480e90531fa20f0c19a8fd481a300446d2876906c2391c101805b0142038404786970d4e03420c5c013002a00446d281b9037e3dd47cb8f2700aa01347de8dd50712062c7e480111b4a130425a8e46831700446d281bf1e4e3e5c0e08fa703723dd46a78521035607ac12a810189ea063205acfd9002236946a781011baa02d413b8f2706963f5c0dc81c106fa3dd47d38f9703163f221a5cf971faa00446d2838d08a109de0088da506d206fc0d88fd71eea09dc7e48081204109de0088da506f63f5205ac0111b4a00bc6a782771f921aa4723805b01c2023c34c86970d461a9c05a8fd7037207040df8f751f4e3e5c793818b810214840d581eb04aa062a05ac0111b4a0384050805b016a3c9c0d88f7501020d2c1b040b58022369401784eb031e076405a83bb0d6e3ef41e1868d1fa11ade1ca83488d5300446d286a91fae3e5c3b48f75036206d47938fa709d61ace12c81908d5301ec0088da503723dd47cb821304f314840d44277802236946a786851fa21304723868d1fae06e40e081bf1eea3e9c7cb8f2700f2084c82c81a904ee09e425f8191031e09540f382d68d1b16b47cb44c1805e038426046858a0a018401780e70d0a0d52260c05b0d1904060088da502023c9c7cb81bf1fae075e2d58fda820300446d284c11f4e04047ba81b903ad13060088da50382075e7cb8fd703da086a080cd4f1f2e04040f6818f1c7212fc260824f0356084400e81a703ae09e416b468d9ac21a166eb808e82030954080467b80d2099c7c645ff89ea064225dc04106de060c82b8e34894b118c221446185ce40021d2c13501e5086e275818e83e701042728169048e1c6c346818282d3104c19c401180223e5a080c1f3031503f682581a903221a7c0c7403789ee0642008c21b1eea01cc0088037025e3ef47ea8385074900de7e88fd50022086c7ba807307160dfc7eb84bb1f79004610d8f7509463f6403981011c8e00447e480671ac21c8474780fd1baa028401b8fd101c60344101905904c205a201bcfd504363dd4039812f1f7a053473980fd1baa00dc0808e4709463f640088fc91ac21c7c80e832d074b16b47eb412f80920e8404e40fd8202391c10d8f7509463f640088fc91ac21c7c80e8073029a39cc021809d01fa0e941d08fd71faa1aec7de40fd84363dd403980430202391c2518fd900223f246b0871f0d920534739812f09763f5c0a381531d723e9c07e86f704c23c9c82c822f087713dc0c7412f825e05a623080fd8202391c10d8f7509463f640088fc91ac21c8c731814d1ce603bc07e412f84363dd40398043013a0044130904b0a2a0e9a07ec067025e10a47ea401184363dd42518fd900e6053473980111baa010c04e8397073a3ef47ea8fd709f613741ea401184363dd482d826100e6053473981011c8e028401b80fd07361e1404e84250092011c09d8fbd1e4e3ae418e816900c603bc008812e81fb086c7ba814d1ce604047238fd101c61adc1cb839d1f7a3f547eb86bb078603f220cc1ed031d086e0a3821b1fae3ae420c8fc900ea417220cc14d1ce63f5421d81011c8e0194286813108521c8c7318ff304ce106210dc21b036e06cc2528fa68b7b04c421484b78d0a1c8a10dc5011faa10ec0808e4700ca0534739821b1e4e011c2de8fa704ae3ef427b818f03da37540508037028e3ae407784b68b7b0404723814d1ce610ec10d84a587a63c9a10dc50100ca00f426f84a504360764295875f1fe2066c1018230894b140482f4455808e062a21dc3691faa10ec7eb8379070a3f247de807520d510ee21d84518b5a3f4221dc3691faa0e2c1b98fd71f9201d481044358b323f6a1b3c075073a0272080c5bd00de04041b38fbd09763f5c024809d072e3f247ea845506d2051c75c806b085204c43918e631fe609840a98fa7036e10d47ba4367883204041b38f2708a23f5c0db843b1ee91146023845106d21da41ce83a509d63dd47ea8fc91fa2063c28681ed1baa0f0c25285bd829a39ca252c335094a1c4a228c10100de02740238f2702a63e9c1b3c1bd035e3f5c3b48f74820301bc7ea814d1ce60d9c7eb84bb1f7a00fc22880471e4e13940a98fa7048e060c36586b302021182228c06f013a0da422844bb80920e8c04e4367828e11547ea814d1ce6095c7de806f009202741cb8fc9063e0da42598dd5006e3ae422280ef0262)))) (q (q (ReplayFast.packedGroup 6 0x12481483ae9da7089476982289dc3074c1164edd861a191430c86150193400c06482d69db30be417a89de9daf013410d4ecd85ee3b3276acebf169d3b4e03c904a9d9b0bd457540db9be2135c01480da9d970c348164ec984760b5a761c0cd02c93b0609481609d7f0aac6134eb9961e03345084eb3828e0eba758c04f06993ab605880ec9d4f0ec41d3807520513a9603990589d470cec1f2424f849e0b5a750c11f02bd3a762c484d69d37185426b4e9188d615e20e8c1d101a13a3e24d816497a312345e84e8b85da03040fe4bd185da03040a7815e96c32f445b04e8985be0adc3a28797057230fe3878316987b07442a54bd197a230f220cc04d083130ce094849b02c52f465e88c3e8c0b135c30281a305192f465e882df18661e5c3878e87862e3a1617c8a269867177c61986508c0b181430784d69d0702cc0f14e8182b2097a619c483186539f6173822f030e39ee0e681f89cb315fc2c184d69bdf12346f740eb860603aa142c641050919ee286867a9c8f140472c46f585be1bd270bc05f1c2d1cf61bd8e46865b0e1419644bb89ca12ea051c3750145025e1c0809682170e1439e405380a6042a1a2c4f3068937de27d871898f70c2c63d46f3880a36d2342c48b1bed130624e86f287fb06dc26043e987220fa211ac3770d09072e02f83fc82d300fc0b4416f82de08d20b6c16d03950ece19083b28cbb127432e46cb86021b2a13bc04104ed19662478658831b13d40c64e7989061e3a210c4f3084110ee02a843a8f0b02043c246ed8dda077a08ec11d02bd39de3cb870f0cdd1976183865c8d9712643654de585ba0c421a2c345091a379273ac49d1fc61e640b1826b0cb931be63784769ce70a74157477589520a06140865c8837014c20d87749cdf15c420e4e6b861a161433442c18c0e3c2a131c2f5038e0c441608263040d1d7601a84dd0eb939a618680dc9ccf00cc26f875c8843014c210467b82623cfc33d41818302066a0cec26703391d6e036875a8e7f0104272873e9be3008c6f84e6589ba28d2730c3931cbf0f6c33e4e5d86ba11020fac04d03e91ace02a86b283eb13c40fa818e961b0e9c04e4877840a21dc4db46b383de2c32352c4f50d651a6e352869a9cb712740b24e5989b606e42954e558a4e402c3324279810209e2371c6e30e15394e7f18fee83170ddc0c54e518c1210fa724c4ef00920e847244e4f8036135a268c4d10ae5393619283270759392e27e852c9c930f6c1a44e4780c238660dd80929c2f06d40494e13884e1a32046c05d0119381e24b8dd89c0b0be418a44b7884e12dc7a3418d84b20632701c44f12b515962ad856509ad1bd623f86f48cb319dc32c4e018cee0bc4247901f0b9637f22a4c6490a9211da6fec5630ab2135a6fdc5d30bc6135a6fcc4cb097e17b26fbc56907d91ab635687549beb022c0764def82be0d841a94ded8a6a0d6c1d34de589e60d848228de1817e057a6edc47108da110a6ecc16503cb40bc25441e183ca0ac40f04dd7892a125c4f94dd59f66366c1b88fc09b830e0c1c08da29b7f3ed46c7838f1f7536f6039822c9b77123c32c46e185ba1b82115c609093e19aa113c22b059a089a6dcc56907c936de2c28db098f7186c63d4b3f967e0a645bc4db58226108a6d8c30d0cd936b618d865c9b571b941034da789ea063a6d2c51f034d353e0e387448f23103407947358e6a1e4263dc13b051d31e6183849d0cbd2f6e05881de961b13c40c745c78b8e03c257dc0c520792216305866a8ddb0afc12546e1838e078a32cc2f1203d0ade2428658849b0b74442870906260ae415b81e3049a1bb437048858dbe1bac442497f8cea161471d488583c60afc12647358e6a105a440c1a11c3120362b3855d09ad1e4e17d865c8f1f0b8c3284781853e0c4a3bec46d07d50ef61de84148eeb13bc82247719ffe19423b4c5f302420a4237ac3131fea194a36cc23305c61b6432846c18dea1b023a9c51b034d1d2624286508e671e6432f4729881203ca390c1b11e651c7e7f486508e2313c40c846fd880a1102139c19704e51bee2b5901e8de70c1c32e8fe102c91b66804824c8d9717f432e46b78f261cb41e746a9824217cc14746a789d60632075c0b3019a059407586a38d561b0a346c05f06f614340498dd706ad170e209803f20220ce2297c4eb008e063a1cec39d1d6103c607882428a0f080c03b9038865b00c483d8de30659130628086ce896b01fc2214435809a063a000cf97086a0002228c707062d075e02a86b280b713dc228404b8b86090a016c05109ea09740c8401189ee01541a6400b8ece14ba000c1d700b600b46ea804b0022369425a800b000112d602d80111b4a00b46ea802f0096024a0ebc05b1fb2075c7eb84fb00963a6a228c055208906ae8058a3480b7075c7eb801100b63692016c1d71fae00446d2802d00b70e447ea402d9f2e00446d2802d00b6391c02f8f7500b2084c70b402d83ae3f5c0168f2709be11447ec84fb009600447a98da4805b114402580111b4a00b4723805b012612d47cb402d805a06ac7e444b5809a3a643b384c087fb08141fe4451802211446d241ab80f63832016c0111b4a01847ec81d71fae13ec02581ab005a013c7de84dd1ea506ae0088da500c23f6402581ab1c8e358439386a1096a024a260cfd903ae3f5c27d804b03da) (q (ReplayFast.packedGroup 6 0x40e2b4841c814f3afc05382e90222040c17d8161046e097c27a82df031e0c5c026870902be3fa423c865082c30584053810305f60b7c18b87071fc61e645c58ac70d963a245fd848d1b4e0b2c1688a11093a396c32e8c7902c6031460f85f30aea0484116821fa0b611120d3c13906ba1112081c0a702c2040c6158585046e0ba4088825f09ea087c00d818e82070584053864b048a069c44c8c2a81ff416c11640058d62040c00280fe91333b6416f83170e161aac174830d0c8a400c2c28111158e3a245fd848d02be369c05880bb017e0b4411c8a7111522f84045802b01d2031444c8efd1b7a361244cc675184d1df67f081628d53197435481628e93119423883ec8d8b08bc0e6830d0b0a39ac769851f200d198e17d8b608b1b31e457d8e5a814f058411780a705f6073416f83170e123fa42c6869f19ee189432884851805163616f82fb062e1c247f4822f0cb607343258aeb05be1d2477f427388c61df2053c64b048a069c0b081cd045e029c5f782e70222098c60783f5090a0b7c74382e70e121c2c7f486ab0ca6153454081fd01163ab2053c645061a161444c80a70a9a3b6411785851d96031408882e705be0c5c38387091fc63fa43318652830f04441314161830e0584139823705be1b1417d83170e0e3f8c2c682df05f60c5c3848fe90dbe1c1c7f1823716360ba4088825f135205e432881c703be11e474d46c585be2c8456c866f1d12071c3848c0f0dbe0ba408886c4937b055c7f186e51dda1bfa0b0cecd030e0b7c18b87071fc60584590858d937a3ae472d41618b1a061c75c8ecd05be0c5c3838fe302c2396c508416185be0c5c3838fe30c7e2e6c56c8161144d2c6e24e8ec295d719e4780458d9d9a061c16f858d16422bac4de8b1b16c31e2c3cb8e751fd92c6e08882e704c62c0c41bc4850b270b7c328458d85ce0b7c33787091fd20444131858d019a1d24502458d85be19bc3848fe902220b9c3838fe31d9a2d82136c06f013905860ab8161038e09b46d542739d723c0c5cc426381823baa0c3cb0f030e08dc63d8bdb0cdd061e5878273030e309c33a80dd1d72192c122865b034e0ba40888b8b106e098c212863d0b1a16542c985df068a37747108e2b1c4e3894270837f0b85098e75c8262906f3ae4304826397b6098a30ac709062d061e3258837061608dc17386450222061c16b86750c16185471f815e906f09cc2c0857d02222c6c41a8837163a17742e784d69637037475c82e70b0215f461385dd16360b2c12f81710b9e1d4c26b88591dea204c0cb8e0a96370b9c32290030b9e3bc2139c2731d7208dc63d8f0305be30f44de8b1b09363b9261ecf0305be0c5c5edcde10e0d2e5e33a8e3a84e73ae461e827317151b1612f848d02f22f6c0af42739d9a0b7c13983168d231a44361427384e63b3416f87070e123f8c7f486c5137a059422b86508d8b1c1c7f18c270cea199c508849f172d09ce1398c27161e1824131c2df0c7e28440ab8b970d861b143738263158d37867f18b97142109ce76687071fc6309c3048273137a3b0458d4273984e182438385f31d9a09ca5cbc1c5183d09b613686fe94f70c44378cfe502c509ce7f18a7b04e6277c0e28b9684e71bc43728197053a09ca53dc995038a29ea61eceb91d9a2e6616f83170e123fa43838fe305ce04445b0c6510cc711e422b848502be05940608a048b670c0c0b2411b823637821a6c6750c79087e11b82e90222097c27a8edd031e087c0268efa857f04e40aa41c5819a0c0c74741a79daa2d3c5b0834d038a3ae415f85b3184e14f433a863d0c0e037411881a71c1238a40db8a708b6703741188e1e857f191417382bf173214f433a863d0c0e18042ee81111dea16cc2be86632006135a2d9c2e70c8a16cc801866d101a135c2368c3c8b670b9c16582cd04be05c440684d70b66152c0f6846702bd0afe06e8eb9171629c4613853d0cea18f430381a71c16065c587427384e60afc1034e8187fe0a0a30ac2e703d23a020e2c6151e060c2c11b82df0c8a0ba408882d704be07140bc83170e121b7c7f4865108f2057c5ed8ac68c2b3c140c3c2e7061608dc322811105ae097c0c381e902be12242f384cb0c2a0a340d4828e9b570bdc33781c71b561c1a2abd0190aad3c1629e86750c1618f2053c22f1cfa029a1a6c34d184d3bee231815e9b4f0ba4088815f04be02fc6d34ee582ca3a9e7f18450913308dc18686451fed16e67f28164869b2d845a785b9069a19d42c28e3b1db20b7c3cb870f1dfa0c421a6c22f0cea39ac30385851b6211b42318095061a173c29e86450bbe177477d82e90222400c0af88990b4e3b9475383e3069922662d883ff113203242a584d69df70adc56345b98cea39ac30385851c7614f418685b90b660ffc78285dd1df615ca782c6751cd6181c2c28e3b061a07347694f0385ee0be44de4f019f022e665cc829d14fd3bfe16f8c038bbe193c328854d09063a2c60141a980fa06a277ecb8b053a29c219ec33d1d4d032616882c701913bee0ea8ed29df301440c74c3f8ca6061661f8796812b182404a40a7839a0b9c803822908c207e40b980a700f2061407e8ff7099a3bde11c802a9deb216414e88129de70b9c7fb90030476135a778c8a909ad3bb6103826d02c13bae246815e9d3702c40af46198c323a6a772cea70026) (ReplayFast.packedGroup 6 0x35f66be836f1afd3da67cd83711f3d3d9e7a08f4e9eaf125421c4f4f9b163d5c6cf479f9e9e1e7a140c28109551cce399874a9ec712543c94f6180be1dea7afc49505f610e2012c025002e030a7acc1711eb1093e390824f19de31240dc8cce9ebb0bec1424a6b88fe11f45354f5b85a208dc7694b6185d22d823dac3891f611ece3da83f30f653d067a08fb706e23f127acc17503f13d5e1b78d929e830df41c48faa9e7711f423d8afe919311fc23d88c89cfb0b7c73e43a5881a0e92798c47d08f6258247bc3f907ee2f7247ac8f71e6223d246ccf3b11b13ba6774895a9e7f11fc23d8bc89e670bec0c24f2b9436112c5104c3b9876112c61b4775892a1dd278ac48b07c9134626184d09dd30fcc4b243a584720e92763c2f9062d3b1623f847d12cd097621d825d08453af65b88c33179d3ac67df8fcb06fa36626bcc4ef1d61265e4f78f3f132d35ce09481e49acb01d46afc047013916e6817816283cb125c0f2816284ab0be42dc424f84aa093a6adcd651ada357c0d981bf1ab535b66b281c1036e356a6afcd5f03723af26b2cd651ada06bc0dd8d5a9adb3d040d88d829acb3ba476381b51ac923de1fc83f311ed358e6b98d63036606fc6b64d639ac606e47624d739e2a367c0d88f6c9ad335cc7948f33038235a26b9cf2b1af206dc6b94f2b837206d47be4dc59e562f326d7cdaf1b893d5623f847d141120a616e82df10513d4e61989349ea311fc23e8bb69def0ba48018ef705ad3d3e38284aa9c07380c4bc4f4d899612fc2f3418585be06142c94f4b892e0be47a4c4ab205e05927a1cbc7089e2ea279fc29d13c13cf61818e069e770adc4764f3585ee19bc5f089ac95f30fe41fb8af89e630fdc52a4c0788fe11f423d8c069e57112c5e34dd9892e0be46ec45bf8b7e1a8c2f34f278e0a12b2712c2dd05be24422e6c5cd1c493a1617d8e849e4b04dc0d08290965b0a7c78f46f389121bca06dc0d701b5291e16d8fe6947b2cb45238a3d05322942719c48908451ac63588e329e43054c3904243802a004c06c401f8322007c26182429c9f1a9427a8e4e9e3f05ec768427584660bfc13a426385da098a78dc1530759047624482ed017a047258dc3051635082e184820a982f39e460b4f1985b60c5a78bc2df0ca53c4e301840b087d3c46301860d1019171628e85c49e1f16343c54683838e0b843414f0b8ada3a2a784c14d02bd3c1e22d86529cdf0bbc7374e538532394a782cfe50c9d3c0627985ec81af009c01080d69dff1824796461b8c363cb22e4c5c9081a090a77ec23f0519092e119824a8f430bec3d0458d9fc61e642c64e3184660a647184efb847a0a3a354c6a90e0d3bc67f187991cb631e40628ef08eef0dec28687769de315d411646158dbe185257dc30b15f53bb628984d69dd73f946194ee583f23b86026820d89d60642003c20d000d1aa67f18e5a84173f8c3cc86a905a21632104c20b0572082276ec6110276415413c84449db73a3c23886808b1b0c1c2c64c3385fe30ca360c1bf1f4900de02a803684eb04a424d82750d82058a718c3111ffa092a5b6c4e70bd12cb67188b2d053e2db2718c29b053a2ce2712c5db09ad37360fe81f90bff01342ff4d819b9a36040708e309c3f37147128e1e9d3b161c74e4ed59c1a01ec03783aa9b5f370c1338dae9d9b056421a401d803a004c0614ec9893a0c1c0b14ec3860e39d2760c0430a61396e1838e5a9d7f3a1c023825e9d7701f41164eb9899a145c770802a9ae306dc6b84ead83a602ec74a464f85ea0c420edc1db0c9d3a862ba80c5044d3a6e2028e8f867640aa311cdb10cd2127c28f86228f431e8432f422985d22d8408f843480f308a411280791c193a1e12f86a3031d181611b85dd0b9e1812741c6491eb90c066e3807d044509be180849d0cba09bc0b14e3d8c8e3b226e3c2290446146c8254d75890e38f26accd751ab203840728dc682371234174811a97c30b7418b44358d4610d412f46a9893a0c1c7f187990d51221618588848d4713d412f43f587ea2f82074c6a301d139f617d831683bf071c0ef4e3f8c160a3a716c3c104ed35be28e861e9ad706f47994d5b9ad6356c0de8d6e8ab715f42ad4e2b88e611a42114d5d8c1e18f20d5c3c703551c866ae8edb0e4235e26aecd5d037206fc75d47638eda1d8a714c06f00e6088a440c137110138960708d729c4335ec79c81b11dbd35766ae81b31ad1029e0538bbe9c1702e40574e098a6618f20c3c2e7030d37861b78d9097330c1c5cc4899913235ea6d4c78b0f321b2a6accd591b52039c7124ddd989233940e08cee9aeb35646ab80e31ae92c865908d709b9f34246a581bd1999372e0e08c5c8d631ac46e74dc98a22187a3bec49b060e1b2c094877c9b7b31740da8ce29b57094416b4da7828e0a3a61ecf451ae206ec7674c03846e182c1464b99839a088c80380c50aea2e6472d4bdb8452088c28d807320952e6e6e48d7701c2389a5cccfe118f1159e2b38e7c96c3122475047419b4a1d0482c807d08892c866b381b31b451b862ee869f0c8e1b8257dc61b0af12bae0e38e8295b317cc32e48999b96038471646e1846e1a7c18486490c09156e2ad80d08d6303846c240a7814e176461340a7814e30a230ac54d03c507ee2b681fa88bf1b8416e86df0c29107603b806f02a905864de845f02c9))) (q (q (ReplayFast.packedGroup 6 0x104c1e38bd881bf3364111819f008e13d401683d3031e12c406f84dd07aa32440db8c8d191e169c25181ed193a327c62f8df7007606aa06fc19f0446336401683d3096213fc67c8525036e334c67384a31a3237dc3af8765026235846568c810426037a1a8c42706a10f560cf822319b200b425884dd09fe0f52258cd151936104c0a38cb3085216f425885c28ddf109c37784b6994f329c0db8caa9a7f1d9432486471006135c28f881519a5136623a846f08d211cc2d384d884fb191c322851f04fa187a66ccced196316bc6a144d99a76106426c4c7f851a06d43ab472f990e345c03384dd0e5d0a861508c5698fb052c62e4a499a06070462b48779a8a169c677450b836a142a36ac6470c8600b471585e689b30f1c63742a18b4e3122111c5ad0b5233da0cfc3690542067c111867d1f890f9623a846907ce07d41f243639492313c68f838d1a41088e26c86d51dae07b443b8363044529265248c5106e6314a524c37706f634b243bc4d90daa07d40cf82a108ea11a41f285a91f8d1b5623a84690daa10ec1f3859f07d91b5616a8475059211a42b683eb0b5a07f226cc4d9033e0a8462a8d2306f63f2226cc19f054213641be8fd089b33f64627436f98fa31441be8d1e833f0a84023819f041a00dc1b78fbd1a450dbe150819f006e011c10684d906de34fa26ccfbd1a29067e1508369033e1b5426c876f8a5219f236ac19f0447088c675837319d9088e1508ce8833f0a840cf82231a460cde2d68ce88447292403882a1195e01cc66a82cf05a6088c14b81b704ce0a2c521419f949209140388073033e0de41118cd91962099c0db86b484470a841e98fc2833f2924037807100e6016415082230b5a336c659887704061dbc2868267033e1b54731814d1a720cdc64d48778b3632cc66d8c85059e11bc16984731a8e054c145844110ed088e52482cf00de11bc038807305420b5416984730446398467785110a1e0a542248cf318fe333c43b8ca89cc3292401186490c8e05c436684d709d6345469fc36d1a712926023836901391abe1c583731a450dd66908d3906ea1aba26cc4d9149234841b58d2c94930dfc1b68d1e89b3342c68683731a250a861b484d91aca0a823b7c1531a011a368028cee8a5311d423486b31f3e0faa26cc4d9200a3f5c68a846f064e05c4234864908ea13dc2e28d491af2336c01b824504b21d4468044d99fae0da41c7839109b214a40e081b90d1a3cbc669468d82e2015427b8d790d4a3342294cd130d9a146469e86cd09f214a433e83bb087607643b0876b201a1a3469886b319d51a367308d3a8a4b345c2d38ce689b33f5c193834f06d2192423a846f08d205c426c852509b635e42e28fdd1a260b3c169803700b609642ef828d19fe34fc1348a4885433f5c802836918aa313421d867d0542136c2b68c56854305c47eb8c4d09ee35e4623846f064e11a432484750b8a316c01b824506d201548028c550d1a3144804876f07b21a9462581b704d20a82804c6cd0a32316433e83bb08760764730900d18ad3f5e7eb838906d20e146b28c529faf40147eb8c5506d23592802c17109d63bb27fec5971a553fe601a82929af3192432383271af135be2cb8c5c8513191c322851f0512189a3bbc6470c8a35ba3adcc510d1b0e2c629400b9d32002a283cd390eb6321464d80310a0e1dda03bc6470c8a187430f842504c237ca029c4251a720dec346875b006a00bc0188c851a2a31c464d807700a52cfe59f8ba89be737cc6f54eed8c92191c1938eec9fef01340f68e149feb192423a846f08d2346c68583270b893fb626e84db1a3a169468b4fe799ba000469d805f07221dea029c1ed00a53f861e38a349fbb335c6698cd51cc233727edccdf0b32338a7ecc37918a53f5e1c38d389fab136c2944fd1872234827e4cd3906fa314a7e3cd2b1a3a0dc462e4ce18bfa341c6708267196d3f167e28c531a420dc46894fc59f8a31341bd8d0a9f8b0db41c38c4e9f833f0468983811a593f0e67f837919f53f061c2838b1a193ef67de836f06f2344a7decd21070a342a7dcccfb00da33426cbccd700da347a6afc51919e51b36324864702e20c9427b84d68d5f34ec7248d2c897301cc6af425184a203c20c0c5010a5903ee280818081df0f44327403d85f2125c21c400f81de00f407d86af001e3fc436684b9030517fe12c85fe9b1f363c7dc8d968d6b1ad46624fbb9f763ef47e383771f993ef61bd838d1f853eee6d08d9d06e6365a61ecc3d036a06bc6b34fb99f5e0e1c7e34d8f9b1e36841b88fb89b1f0db41bd8d8e8ff71ff43ff82990ff53e9e0d78f389f3f07b421d4deb8a1a37aa6d6c2fb093236b473e4f9b808a14c23cfc4950f3e1e4a549c3c703ba2a4a140c49505013e5e3c2861120b51aa635482ae9f1b0c34334455f8a6e0e9a068c55f01a11cd639a8e789f130c143ba4f878e1e0aba601c2a718050fd61fb83f49b6b12246da4e67837e399a39ec0330e791bb617086ec9f0b0c7481f4f75889628027b7ce77056d1cce24a873309513ac67a08eb11b3f362c1c08d9e9edb0b9432848c182764122444c8c11112112c44148c1889a113c46043a5820e0e9279ec495092e124c5114d7f819a3cf22d9c0cd0b6516e62dc84aa9af3148426b4bcf9792112c5e74349809e0d221f1c3e31af1299e23e847b14cd) (ReplayFast.packedGroup 6 0x136427a8d791fea142c66944d9833e00d4732850509ea1362282c19f006a06ae35d8e1702e213d401681aa896333e467f86bb005a32420f8c4fb09b6067c0f843fd80ee136c0cf81f1189a01dc26d819f203a00ec1008c4087f7191c321852487ab391c66743c7873613ec03b84db007e067c6858ce9189e0f1c13d819f007617fc63543c789f6136c0cf82c905a633ec0e08e2f0ec2407401d8c6b03da3b3471c439b80ee00fc0cf80df1a1634846fb8761203a1aec0168c94835735e4646418d829a325203bc03f00ee34942d38ce880ef401443b83270c92191c0b880770a32135c27885971aa101de03b85a71a9a13ec0c68d171a7600b412b8c9c831b169c06f8c570c92191c0b88a49037233742908e4e81bf0e6c6b2407799e2168c67b4067807e347c8028d2f064e343432486470c8605c427a802d1af2135c64b84f907aa335c67e81b704ae34b201fc0df07ca00fc03b80670356063469742a18aae00ea0c6c4dd033e192432284f519d605ac20c8d3118da0f1c01d87170eda06340ec900d1a66028c66b81b9036e0a820c6c4f5031e06340238cfd03823142150cc5107a633f20d5c0df00ce170c275806700ee037c1a7819f0c92191c0b88d310356135c28885151a6a365c1508c6d1dae07b467542a189c200ec38987651e8e34b20d5c06701be34c403b84eb07ca06ac20c8c6d078e22420d5c1ab00cf019c15085950b2233da150c06700ee0a841e183fb03ea163c63b43fb87f601dc15083c119e10fee03b82a107820f0c06f83e502d631cc100c4f50831028e10a851b0b15019e06f83e500ce028c6a6816b19e5028e03b83c1069e037c1f2819f0402067c324864702e213ac0f7406781be0f9403b80a300ce01dc0fa80df07ca05ac150835187863192150c0df07ca0d3c0cf820080cf037c1f28077014614140cf85b500ce12fc20c82a11a8a31cc26e8e54854301dc06f83e5069e067c150406780ee037c1f2834f033e019c150c3c104030e9c5eb406780ee037c1f2834f033e35141508c73078619945eb871307561d940338815190e080466e42a181be0f940cf804d03da141470a872e814713ac0cf86490c8e05c40f783c1078612c40fa855e80ef01dc68a80a31a2e167468e40a380ee345427580df1a1a0f940cf86490c8e05c405181ef97ae224429a84d680ef037c1f2819f09fe01dc64080670e4a1d9c673816b0e32345a071c3c501c60fea0b5c6490c8613c40f7857280ef339c27f852301be0d3c0cf8077189a018471b87250ece3fb42934077808e01bc586406780ce38da01fc0df007e0f94324864300ee345c278857303de339a03bc0df007e34341f2819f0c92191c321864502e2153403b8d1509fe136c295875f0542200c5308a550aaa0f145188c6903da16d427a8d3f1bce346c0b58cd2854301dc1fe416b8eca3fc418f816b198a37ac2fc85fd1fd62a1c2a78a6c80ef067c52b84eb02e201da051c3c518d2106467340778c92191c29e8535102e135a01fc0df07ca067c324864702e2028c01f84eb00ee0f041a88a5480ef00fc275807701ea037c0cf8e2b0c8e190c2f385ef0c5609146968d3508261bba01fc4f5007d06ae06f8cea807f028c2708077007e037c0cf81ab09fe14ac72b8761082640741498d2c8357028c2708077007e037c1f2834f033e34bc6a583c114aa28d41d58717008e1db40c781d9201a351c2cc8cee814701dc06f819f014634c42e18d2f09fe395c2098d2c814701dc07a80df069e067c324864702e238ac27a82a1014619ec2098a59101606aa33dc6490c8e34e4299853d1006135a051c47508de11a423984ff04ae028c313cd3b03ea31ba000c6451a8a1e240004077805a01da1a8c80706a100ee01d8fe08b87167469b455f8b3a31da258cc73083233c21fec0df069e0e9a1a8c4d70a6e29a203bc0df07ca0d3c0cf8c9706a2295403b83d307510d461e083c3044732740fa8c5e80ef326464880df033e05c427a834f0c92191c237847300ee10fc6508427101e296c53e81ab8abe135a03bc077085206ac645850d2066323203bc34f0c92191c2378473044611048198c8d00ee37ac64d87250ece0ff203bc5110c5601da111c80f14b6135c28883a68357191c32284250852322c8198c8d00da0d546ff872504c21d9c31383fd0a22326a06fc19f19b2037c0d584ff005a0a8411186cf04ae1d7c3b28351194218a4651435189fe0d42111c4f50c8e190c66c802d1c5617bc12c81ab09fe037c1a7819f0c9211bc2398171192633e41118441195a01ac21481310cf6203c3918cd309ae398c28f8ff304d6346a111c4f519b200b40b8819f0446037c6498147069e0eb4626806120f61a5c3b28d3f050e346a0d5c2231a2a037c66c834f033e00b47158c9b0826296425883ac81bf3364111819f0c8e190c06f81ab1a2a315403084f5005a38ac64d85ef082609640aa84b71a0235240da903319b50a8627a86d4835713fc06f8cd9033e06ac62681b919a6339c2cd85a71a32345c6fb875f0eca0a1c0988d1b206632b20d5c2a1044633641a780df075a191c32181ab0a4b13d401683d584b238ac2f741ab9bba169c524819f08ea11a427a802d083238ac64883ed0356319a150c22319b20d3c06f83ad033e11d423482970382377462682a10b4e13d401684191c56310c1f68c410357)) (q (ReplayFast.packedGroup 6 0x192423a846f08d205c42e28ce5199e017c3bd8cf4808f00fc033803509ee0c94324847508de11a40b886b31a4a315c68190051af217147f38d44807f019c1f880350d9a0d3c01f876f1f3e1acc62b8c73008e340c03b8d4d031629240da8d450a2a337203bc50f075d00fe1a783f1006a1b3427b83250c92191c01f85151bce0ebc01a843b07e20a0c33e403f80ce00d4366803f189233c467781f50a1e319411a8cf2807f3124291803500ce00dc0cf8061007e002c0518091005e01da051c06701ce01de67881f518c9019e03b8067189201dc07d8ce9006a1b3405185170a3601dc07d814708de11cc22482cf05a60a546768ccf19ea32a421382711711028e2a6807701460fc42da40fb806a0e5c6b240a3806a01dc03386cd00aa067c23782cf0c8a0b4c288851518920e8c02d809d00e23cb414a8bdf17ce2dd43be89f480ef019c1f8803509ee067c324864702e21dbc7cf852900ee0e8c62083c503dd01de01a843b045e01dc1f8876f0d9a0b3c1698047075e028c28f8da71d49028e1f880350ede01dc1d785290022011c01b80a30bbe038e23782cf0c8a0b4c23981470516037e2208620814700d41f885290022011c03b8f9f006e067c23a846f08d211cc2ef8bfd078a31ac6388c6318ea31bc633808f836e408a03bc03507e214a40088f9f0ede019c01b84f702e235e41cb8c47008e310462a8c4b0bbe0f140db8a6880cf15341f880350d9a00dc27b8325033e192423a846f08d205c404280670ede3e7c294853500220ebc0238d790b8a177c03b83c501ce259203bcc7118c631d47b08c6680cf0fc401a86cd00ce401428c85b480cf00d4366819f00ce14d42998be280cf00d421d82d5010a0fc41d78e8b0cf9011e01a84f703ad00fe04282d5059e093c6ee4035807e00d48028047010a019c1f883b11e5d00d601a8ce700ce01dc0cf8047007e401401a8cef1ff240743b083d4806b01dc01f9005008e019c0cf808f1a2a336c01a84e10782017c51a871b0d42028c04881b507f63402051c03f200a011c03383f107ca03940738c851fee31c2047c077008e019c1f883e5033e192432284db011e334c0dc8e4701f61d7c1018ff101460f1463484191fee12fc64081cb0b163462051c03f200a011c042806707e20f940cf80de811f019c03b8047033e3fe480e87611c8e023c0e083fb19a1023e0cf804700ee019c7fc901d0ec2391c71784fb1fb501de01f83270c92191c0b880a30356028c01f817100ee080466e40778146019c03b8d17078631cc01f90051a8a011c01a83f107ca067c0dc808f190e3fdc67840a380ee019c1f883e503ea05ac1a8806707e20f941114077808e021401f900500ce0fc41d8803f200a011c03383f107ca067c52a807702d635140dc8f2f19b901de01f9005008e05c46778cf1037213c46bc8cce807f019c1f883e5007e01dc0c78d2480ef00fc68580771a46019c1f88047010a0eac1f2819f0c9219141e08ff914aa40740dc876119d233540518df71a4d01de023803f1a1600d4042806707e20f940cf86490c8e05c427580771a4a13841e08a350e2e1db407181d9201a349c28784d7075221ea071c03f1a16019c03b8d250782011c01a819f09c228d43898ff109d6192432381710d4e086c00d84d70a2214546948cd50a16096467d4077807e40142ce8d2a808f00fc023900519d2011c01f9005189e14bc0ec8d0b09d6019c1f883e5033e05ac20c8d2518d613841e0803b0e2e1db480685951a4d011e03383f1007e01dc6278d23008e07b46358b0d007e07c4692806f01c6320a0f6c2a1008e019c1f883e503da007458640e380ce00fc685819f0cca1c5c38180e2854300fc67441f1807e019c1f883e5031f05ac674407780ee063c0f882a102e2191c3248327035706ac6a642a1864e019c1f883e50c92191c0b884f102d6357c26b41f180ce0fc41f281f11a2e088e0b58ce683e313ec033819f09ba149c3b0901d0cca07c435d802d044507c623a846f08d211cc313418f80ee019c1f883e51a8a05ac6774077864e1924323817100ee063c0f881ab1a8d07c60b881f1040313d46bc41f1833e07c466f814702a632d43a38d0483e30c9c324864702e206aa0c7c077064e192432381710356316206fc3b114a901de033819f00ee315462684fb1892080462080df0cc901de27a807681bf407406f407780ee011c03385750a9a0fc40c781f103da16d20f8c047031e076426d8067033e07c463483c51bee1d8c80641f1808e063c0ec84fb09b6019c0cf83c1201a1dac06fc7610e3101de02380670a82067c68a84e1078233bc27a818f083207641508c7080cf01dc033803f01be348c01f8336834b33ec16782d30a2214546948c7f19a9037e06f8077200a019c2d78d4a81bf4014677807780ce01dc06f8d190b2e347206fc07700ce069401f81f101be35bc62c41a580ee019c0d2803f03e33ff469341a587f6069207dc1b900be03ea0d2c07700ce07c42cd8d0503820c9c69e819f0c92191c0b884f5005a135c64f84f9034907c603b83270c92191c0b88cf30357146427a84d680ef019c03b84db0a46067c27d839b078e0fec1fe8ce7189233946ee803503e214ac80e87671d3206ac67643fd80ce0fec1e3839b09f601dc1fe81f1203a01dc26d803f033e05c425881c10a561d7c3b38ff11d32) (ReplayFast.packedGroup 6 0x57a141c237061638fa13dcd7d06fa0e247cc424f85be1dc211ac2e31ffe39e2111c643091e3fea0f7c1210be61112011c86b004607bc01f8845109611fc16f8327064a14f41d383f1007a1f320fac74d1fd239e20f7c2df004607bc0fa847f00b60c941958db50402203c40584931cf2405c0294201853e0aba0fac84b10260a7c70287e883df008c192832b0e123fa40f7884b1b6a39e446241ef8e12075e7f481cb88fe164a029c4a9039612aa011c5df0046014a0e5c88901cf0c9c19283f101cd017e1fb843880a70914029402380b60b7c23f85930f2a1e5c382870f0046193c14e880f1016124c22584a880470aac0e58e7d046e1334262802300360ba40888e8704be000407e869f03ae017c41f41d78616300a0e5c05b05be0c94195885910ae11fc6da8855089617c43e8405b85be0c9c02d88c10396218417d8317064e230442c81d70e0d072e19388c1039607ba0f8c64f0e123fa42c941ef85be0c941958db51dea231432787091fd239e402941cb88fe0b7c0e5859283db0fdc25541cb864e230402d878b0f2e1c3c0e581d7053a207417a8e750fc1075e3cc8fe3064e230402d8861092a1e4c2f987d1088a048425741cb8c9e0c5417d886083570ca41928db8831702746ad403f8036008c1b4809d064e0c9401f818b033e16a46c7419f9e820dec1c883871f59062e01f81ab0b52062c0cf41ab864a0c9c6c7418b864e0c940c580fb86da0de46c6403f807e03ea0cfc327064a3d3a0c7c1410881016e24f805a8317361c0b5c3851b2903ee193832501f6362c6c9836b1b3103ee193832501f60ddc1c18faa81f70c9c1928fb106e23efa077c49705fe16e2073c53d074d024607784ac807f00fc19383250121038e1c48de08123023c6c383731b11023e1bf836d1b2100fe1c3803e80cf08bc230405f8cde21d202dc3270656394202ace7310a9014e3dd80a7109500fe1938325071a0dec7d440358cca0e0413d400b80ba002a008c4df0a55002e0198e18800b010419c4001806a00040058005081e00fa002c00b000234b401a86cd033e001469790050a22145400840058016000469680350d9a067c0028d330a32146c28b80119a3e365c25b8d34800b00040058ceb0002002c0168c97006a00dc122819f0d6634c46fb80050ec1002e01a80550726015402980110016019c01a8037005a0004366843b033e017c12286430c8a103c2ef833b00b629fc5428a8314d61254255874d1fd2164c529405b838206dc6218c4f188e1bbc28f8c5a80ab014c008800b006a00dc27b843b033e0b54164805b1cbe0d2c2ef81fd14be16bc6e54053802200d401b825900aa067c23782cf05a60e8425c8d65013a016c2ef807114be1bf41458ca717d62de409489f88023019c01a803709ee10ec02a819f05aa0b2423780110742392407d809d00b60d2c2ef807103fa1bf42d78beb1a5600c62148cb88023002c01a803704b2091436684f7064a067c324847508de11a40b88011006240146bc85c518aa336c3a88d488063313c691839f0349004601a803100b60ffc00840318016019c01a8037005a1b3427c8245033e103c2ef85bd00620e7c64d8c5519661bbc6a485170a3e351c66d81b50d6a33bc02982610a0d00c600580350d9a13dc21d819f05aa0b2472f834b14be07f42d78d4b0a2a36f2005c067006a00dc12c86cd033e00c4625800b1a0240142888515073e06946838fb900b6103c25b403180ce00d401b82590d9a13e402a819f0742359404e805b19f601c420785bd1955002e01a803704b213dc0cf81711896002c67d8d790726334402d81b90bbe297a005c02d006a00dc12c8c91189600c403384f7064a067c324864700c2002c6838287096e1c9c392840f0d421d9c00883e901260f6c6688a491bce37dc682400b805a00d401b82591922019c366819f0a3e33441f481b90015019e01a843b00ce00b464c8035006e096467f86cd09f2067c33e83a1073e0e4c6298d391a4200c40e0806101263a643b3852b09b634ec2d18d4280cf0b5416483dd07b632c40fe405f84c60042023c131195500fe008852919d500060008067006a1b34023808f0a3e00fc04886b3014500fe02f8035006e1914073808f007e177c310403f808e00d4366808f0a3e183c28e80e3007d039e01a86cd011e1834539408f80be00d43668037033e11bc23985df011e039c53e8a5f06b610fa073c08f00be00d401b8001008e177c01f83f10d9a11bc239816b0ede0e5c073416b88de11cc051852101cf10fc61040a3999e06dc672409199ba06dc681408f81461094048808e814700d40338d3b0d6633b2048c03f006a0e5c755408f807e023c2148427028e32da047cd290856051c657405f800200d427b83f1002214a402f8649064a191c6f3843b00b6148c740407799d233d42138cec80bf0fc401a80110a52016c000852308763a041f88035002214a4676803509ee00fc22386cd0a2e0fc400885290002067c1e98ce919ca333c0478cf4800300fc033803500020e8c6a286b319dd000601f80fb00ce0fc401a86cd006e10ec0cf867d00b61dbc6748119081e0914237847319de144421f856d000232743778d3a808f0f4c01fc035006e09640238c49008e00fc01a86cd00be1484674405f808e00fc02f868d19d1017e023803f19d200d427b8325033e))))) (q (q (q (ReplayFast.packedGroup 6 0x11cc52b80690c6601ac21f8d4300b60dec63e40698022352c006805308de11cc03480711c1e025a034c00d08de11cc21f806880b732e46aa82cf05a6016c671829504e22912034ca7d0022352c0068d2b084a01a404bc6470c8a144430e406b8c6601a66aa84271a85019623784730f061102018cdeb06ae338c0358783197100460068d2b08de11cc6a183790022355421f842714b6000466682c908d201540d981bf19c63174760815e8023014c0008ccd002206cc0df8ce30cae3172008c00d1a56350c1bc80530c8a18b413e8ce300221884130827f006237ca008c00d1a56350c1bc84ff084a37ac0008ccd0e4a1d9c008400d8002333400680651a9606cc04b406580a6144c74b400d9a8601a46aa846f059e0b4c239800d1a3a019465c844308561e14671829504e22ddc1c283871a960e7462e4065801a01a46aa8065066a352a032cd1d00a613f412b814519450036034800d0a42144c6a5806501ce0e440a38c5c81cf01a400685210a260194671818102a23172032cd551a96338c65c842b04e21c74097400d80d235540008ccd08de11cc0738d4b09be0194725875f1fe2003465c84431d521e14671400d80d2039c032805302a231740c0800d19c506060008ccd1aaa352c26f8e4b00661d9c74c8f8e82a3052c029406580d235540738d4b09fa014c237847307220e2c62e8d3700ea1ae472484e306ca354c6a88c8908863f5483a875f19c63fc410280650335039e324864709d237c4823406980a6191c322851d0f1a32e40738d4b0c5609f4038861d19c6109403481511ef209846a180530002333468e84e51f0a053c651415181ce352c6a1851d0e2a192432380751be2317427483871a39039e28e80e70da23172073cd430f1a32e40008ccd00660e440df805d01263a643b384df0302025e7978ce280a700046668d0900a631740dd809701ce352c26f815103c234ac3bb878d1a8632e41c8805d033a3e5c67141e18002399c6664151800233340738d4b00a631740a88f2f1cce34aa0a8c0e71aaa352c6848001199a014c62e81bb19c6142c0a886d307121b2468e86f7025f0d8465140e78036039c6aa805318ba34246a18001199a06ec01986490c8e139c09784d71dda14546958e1319c504be0738d5500a631746848d43012e0004666817319c609a43a88851048e0e1c65183611a39039e04b862b00e1025e0298c5d025e352c04b817301ce34ac6bc8001199a34240dd826109e634741c48785084a0b3c321864505a604ec65c828f0016184434e8d4317e62fc41ec904f0546114c0ccc47f1e6504be04b817301ce34ac2738d7881cf006c04b81730c92191c0738d4b0a2a0782073c001199a014c7338c5c812f09846848001199a014c62e81bb059e0b4c671828d05161e346958cc50dae3a6439e8d4280a7014c67b40718c8e19146e4405b803605cc324864706f20db46a58d1d0a2a13a426b4053812e338c0298d0900b6016403a80711a5632e428687310dae1c941ac84291a85016e16484690f0e016c04e4097859211a4760853100b701140af405380a634240008ccd05aa11d4164846905a601546e781af1946097c67182471d8201cc2d08c77025e35440ff83ed15263472029cd090002016c0738dcf1a96014c6aa84fd0445014e00d8d370c92191c0cc8ce302e63b04251851f09ae31dc0298d5309de13ec04b8d1c8333000466684df0a0214b43b0875f0d923fc437b81991946050c65c42238002333426f852d0ec21b2437b814d1945039e00d805b1a12000466686490c8e039c67181af100205446aa851103c3139c26b4151859e0b4c2f9828d0ead039e76085a100a5016e69b805b1a3a0dfc6a1405b9a6e016c0248d4306e60d9c695405b9a960e2c6a140558002333402a8d09037606bc62e8f9b19c501560008ccd02a231740df81b11a96338c28a8e9680a7354469b8001199a0b5423a82c908d20fac63b81ff078a0774558403f8cde3f9458d402382f6078200dc01b004500a616d803c804722bc011870711520c9c014847b06522324111803f1182128201fc86b00aa202a014c02900461d2c45483d501ce12aa014c0230e9600fc454886b07aa0ca4441847b0956014c1f8805b07d200a44454023864e21ac45488bd0f323d8c2f98fe3064a12bc09084450046128411188b689630b6c3444325807e0c943ec446185b61e021e9c2fb092a11fc1e941ef9fc61e6425781ef0f2510be2178d5488930b7c2f84447892a07b221dc47f1ed9106659081b1037e3dca1fdc1c1037a359a132c26507f606bc6b543fd8d1e194a1eec2d507b90fee79481b31ef90fa63d983f707f221ea1f2c2f917c10f7600081f887b737046df43d5892a125c3fa43d385be1a221e3c29905b63c1461943bf88fe0e8a1bec3bf01a90dae1be8d8885070aa4141401b915e19d401f802306d622dc178810300350dae1b5887e864b0c9c19280230a7a0e9c1ff83ad00361fc21e0c4a707571cb43a743a987ee00f21d1c2df00790e861e88314873f0bdc18b439b8ad236ea07ec00101f90ca60898328872f15ac32c43938ad219620d5c2ef0df500a624581aa8037006c014848f05e219642b580c31e110dae29e8e4c86a339dc328427b84f63da46c1434f8e12379219ccfe5055d0cde0898262865715ac73d4329864a0cac71942a185e2) (q (ReplayFast.packedGroup 6 0x6c74e40c980363bca051c01b0191025e00d86e08127006c30c407780360b02038c01b101901b600d8e5880d7006c7004069803637f2030c01b0ac9017600d8dfa80b7006c08b40558036073a023c01b0ba1010600d83de8077006c26b402b803600aa01cc49f0c12199a01ac0750e75004626f905f0ded003e23f849507f9003620184830e69002e007803b006a00e4008800b00d60034023817308de11cc27986291af210fc020800119f606f46614041808201546834041837a01045ef404780722f8a007c0111e5e003a019c0331f15003e01d8035007200440b98649001e011c2398475000211bc2348e93008210fc52d40478a3e1d0a020c001084a109c2148ccb05123292007c06b006a00e400082c905a60d8412f8a3b003601ac00880390c8e19240b9803509e6135c1b0847308de147c21f803b001e01042138a5a808333ec1238c94801f003c683403b806a00e4005806b0002331c67f84df037a016c6908e350ec21b2437b8361193100d601c8011001601ac00680351a263cbc0008cc7008233fc0de84df0c8e190c69084bb1c6a09143b0901d000a103c2f784ed1a760a4c67685af1a5900d601c8011001601ac006805b006a137c01d8cf91a1606f427f8e350ec21d7c3b386c90eca3a6437b81310e7a324c6568143189900ee26f803b19f613fc02381bf1896149c27f87610ebe40743b286bb026232440a18caa808f13fc26f875d1c6a095c625875f1922050c3b280468077137c323846f0c8a11cc0de803b00ba1d74030804109be191c321901d0d9200140c1840f048a17bc2768d25052633a42d78d1e80bb137c323846f0c8611cc62784bb1c6a09143b0901d0d92001413b873f081e17bc2f584ed0c52315c21f8c5b0aaa109c5f6403b837a00ec02e40618ec2392c69486290efd01760f9818c807706f40f984df097638d41228761203a0014207814d1d82191c3218c5f0bde00ec2768c9c806b000423a846f08d211cc65f8cc11d2613fc034800300ba00d4622405d83821d7201ac4dd00023b0401a8c6080b73cbc00840398022002c02d806b0016004402e800100c2331c0de8f2f0a46348427f8fc906ea00e436487611fa900e669085231f920004663847508de11a423980391d8231ba030c05d00020e441bc838b1e5e330c6278d1f037a39246928ffd1a4e13ec7ea87610d9200e47608c6a80bb3cbc7e1405b9e5e3ef2008c00b00d6003400082d505920b4c008805d00c2016c0368077188a314c1c28c4d09e60d842d1834b04be310c62b8c4103fe01c203bc00105aa11d4164846f08d20b4c23983910712331c68984f306c2168c1a5825f193234ec0ff8c6f00e3091c0ee8a2e80db33fc1c88c4a80c3002c03586450022298c3218a6114ba0664526405d801a01842cc85af0b4a002c16a8475059e11a402e8fc1009209b41168f0d046203041f5405d801a01ac0058011028e1894314805c802300040368011197d01b600081bd036e32ea030c14700d6002c051800d059e0b4c145806d00c20172036c06b00160b3c169828b0002028c164814d04be33946768ccf191e32a451e844d0a0241b2030c46f0c8a11cc314877701bd01763228a63059e0b4c1458a4108de11cc2218ce114b500460de81b319a1002e005805d001a01ac00d86490c8e139c31a80611dda135c28885a906c600440d28c4e80c3133c29f405d801601ac00680010c8e0b2432182d3029a097c029c63516d9003e0008ccb048e3282005ccef000233240358d01001a0b3c169800f18aa06ec0058cdb00ba014c0308d49051a09a452140618c8e0b3c32282d30f1a147414586290c3d01760358d01001e00046648c550376295a005c01b0002332462a8d010c92191c0b9806119660174036800b0d321a5c80e87650b5e34bc0388d7909ae348c27c835480e3000466484f309da34547168d4480db31542d78d2f071a34e2030c17318aa01846bc8d3900da0e1c038406d9a0234e4036807189e63452036c001199206ec0f98141193501860008cc918aa00cc68081bb0c86348c030805301261a6434b901d0d921d940368d1509ca3d940c1840f048a17ac69c86291e8e3522036c01b02e600046648d010c92191c164864305a60d84279825f1936135c2f782470a3e103c6a486ef1a71014e2d78052801f0004664806b1a02003416482d30b5e34bc0a6814704be326c659824700da3cbc007406d9a7232cc23784730d5e348c22084291675003e66d81af001d01ae00686370c4901a600085af197901960e485511e0e1bfa02dc75b071e0e446964055884e2f7a029c36f1a5e31541bb8d22806318dc2f440118b5216ac239846f087e33b403b8ceb06e62f7a006c001199a014c0068d2b0022352c02d8055194600c468e84e51a860db40b487130eca0194671806d1bd63d1c212806b012e3552032c053001a34ac0088d4b00b6350c02a8ca3000233340188d1d09ca0db40b487130eca01a462e841308e611a4211878300ca195c65c842f17d101a60008ccd03620a1c6718d550c5609f2018c01b001a34ac0088d4b00b6014c274812d1aaa142402a8ca300023334324864708de11cc6a1843f084e01a401888870e46135c731851519c606c40368c5d029632e41388ff280d3350c0088d4b001a34ac1b98d370b5a33da02dc0111a960034695805308de) (ReplayFast.packedGroup 6 0xe2616d8f5e858f044474341b38b5616846dd41af9b7e0f6c7e783891b39062e61e8f451dde06c46c24167835e3dca06dcfa51e8a06cc77740d988322c8476781b91e4501960c5886705be036431f80db045e080c0b9816702ea0b1c18b87070e123f8c3cc8fe911721f743d1880910463bc432e8c790612140c429829d04de17dc45286f500ca154c3ac40d982ea05cc06d8585061a08b4010802701b1062e0c588b2850f033452342558c8a0c2c80140db894609543ff882f0f620a1c32284d3099e131c26a80db0fa603341e28197109e0c2c1769002878b1ec40b98e1d0b5e384443683f708de218a12ac7b70316128c14382ed0c8a400c18582550c8a0bb480182f305be0c5c3838fe308de22941e28831048e1f221e2c1dd0fb909563e1883b10321fb442f80cd053a095424b88ce850f128c0c5828710e623541e2846f113a12de242818488eb0fdc22c42878316128c143887108de218c242846f10c620bc3d887d316363f8c3a5844710d90a1e0c584a30f6e0a1c467846f113611f4223874b1fc611d2143c2df050e1eda237c0c10ada11ba251c867031620a445287b70fba125c0ea8832850f0a1c16383170e0e3f8c45c8e5b0fb912861fb8f5e88d3125c0ea435586aa20a418b8707050e22cc41988530fba208c31f81c708d1099e3cc8fe3093a099c0b144758f8620ec58d87ec88df05d40b882ed03fd0b067f187991d92099e3b4865c8317062c0c0814f091e0bc40af87bf05e200640138677072e0b020c5c1810f5205cc00c802102e211bc32c82670b42062a133c2f102e600640b880270cee0e5c29e81031ab6030c133446f83021efa229c7531b4a199a1f0c23d0f2100460de801087bb127c20283e10de50f5e1179000829711140a583ac8703127c1eb437b972e15f42c0812c854f0b6c22940e7854e039a193c487064d04c63238130828712340a140fb86f603ea071c38101c50f5e09d861a84fb19cc13e426d861a09b2051c2cd014502a61eb80a885930b241ee41d18ac20742234c2fd1379117e28f8eb888a70bd4718442f85d23b32214c30d0c45039e18480e6883f0bdc22f43fd85963d6a04bc2a7012d0b5614b8d6c81470b5405143e98226060a1ecc47b07b229ba1efc67302050f6653985d708fe29d21d0c1cd1e150dde1d084a885130bbc1444367861a0b5a194c3671c090a8e17c8e5318650a262b58f58844b05cc0ba8224850f20cc06687dc83030a24143818102e20a2e177828a850f060419482f307b20bbc0ba8171061e15ac0ff80b102b20ddc1438835105e1f2441883b910550a1e14382a310c61f4c1fb83a885470a8c3f987db0f96125423e837387ee0dca151c4970752075416d82a2850f212443688d1050e1f9a1bbc2a506ed0f660c083d58ce615ac6dd437385b610e2194c2ef02ea05c42b880c103fd0c960b981711c42054c19441818032009c0c080c302ba040c33b88aa85230b740ea4181898e13540c181130222060433b85ec83030bc4081818104620dcc133817302e20a240c182f3061a04440a78113064a356c40283f705210dce133818102e605c40538183029e044c1928d5b10210c9626384d50b4236ec31a85ec854721241fb884681d7125c07542a18546210c14e884083030604133c14d0305060624782a104ce0602148c8110ffe1fdc402881b05ba11f47ab418182e6053c0a081810ffa1fdc40280b31b5d06060b98171064a099408881810166218c42383731e3d06060b9881f030218ac413426782e60a2418480d71ab204440a7811302820fc414883d50c5605cc0b8872104ce20443e387f9100a02cc1d443d5898e13542f6428785b60a1a1e2c2fb05ee20f21decf2104c90ee616d8246875307740668690839f11fc0e7439d85523b721bcc44b03c90896186822486ef05dc0b882e704bd0dd614e831486e70a7c3fd429585520a521b7c14108890db62fe8dac86cf1c1c7f1879906ad0d9614c81f185be07c21b1c44b0d110d663878e7c86af396c7508c7886ab0be417a87ce844b1614112434b88fe12a2195c4950cbd09c623f81848307123c15041818656060c0c08e9e830709c40c18f2886573dfc0c18eae865305cc0b88edf1f4e3e02193c3ff1d45099e0b9817104cd0c960b981711b86355c0d88db285a718bc14642cf85320aba163c2f905f61fca160c10301850a8e14d829f109d0a5609d90548527127c77f428b845e0caa144c64305e2400a143c49d03a909fe24b849d1855095612a82ae84eb0a6413a427d8ab209f4336846308da407c163854a84fb0b0c166901f08ce152a043c093010d09de30b818c84db16142bc408f833e3ac4047826981f6361a133c2650fed075617c8ea70b6503460ea80d084c3123c082815e84af11341fc84ac848f11f41d4422388fa0be42aa81ce840b0ef437441f3892605120f0c6170c2600ea0eec4970b65073e16f8c3e834b125423d868f1cf106762258403094e066e20f8416831b127c333418384d6099c79b41819d5e09a4746409b8136026401540338a2e407c2a28040800b13940198de3000905a62a285190075056e37c815b0bdd0226305808882a30b7c763414588f612a20a1c33f017e0f9a098c2d30c860b24000825f0bdd04be027879a8153151c05483b88037006c77b412d8036173208bc01b1e21039e00d860481bf))) (q (q (ReplayFast.packedGroup 6 0xdbc07c809e84930b843cc8c790a063f8c2fb8ec304de048c124817d82fa05fc1ed442b84c20a3c05e823d0035108616e846888333d2c01e80cd05ba2a3a204cad505ba1062086c409021910665108247181507b60ee8fe30e96125c23e81ec87d3308c1f48c1e880f018403c83d687d32ef41f482f9141d0fa61388bbc87c7125c50743dd87660e6a1edc3550735019e2c2830d045e073403c8066879711fc2559017056d0f2635e8e78838307046b841eb83ce07ac16b43c1892e1a540ee43bd85f212da10bc647042d094617680c104c60b5c12881fe8743153420f409f813e1a2a1cdc09f0e010dee04f8f8286df027c25e4355813e1a1a139c56d018209ca194c22f074107ee06081fa864f0fdc5fc432588fe0be40c2432385be11a2190c79915b105ce0308172863f0c1c32081571fc61e6413786fe85930734184869f173238f416481a300c10b4e1838270821b043474742b588160082112c5cb1c7616042be81698baa00820aec60d0c0600820a8c57d04f9027e04f88a681af0d7405f40a9867605a204fc09f044a035c11280a908f62282054c09f02a2089405487b9116a125432082d302ba0ad41908157063d0c863f1844f0fad0ad61fb83f9072621e20aec4950cb619043f5815702ba1d3415a812c85a722b40a888b505a60d6c02d42d3844a054445a83930a7a0af41448f1a815322ec04f8151044a22d405482d2854319c401c851900b502a605480d79146112c45040a985e2123c24f832101ae0d6c339855900a6009c20586f9088602a415040d78642127c33985590ac6030c0c6851901ae411c2e084b4864336ec33888ac863f12ac0ae874c84c30bc40c18261021e006a18ec48f0c860fac23b840d017d0b4e17883df05120c7418f86731f5d0b1609c80bf054305040c140bf817602fc00d40338cc200ca112c8ad02a2175c45a41518fbe125c31f847f02ae0c8419186e90e0e0544434404787fe011a04fc225114e027c1e98868813f21a44538225013e0a8445a82c511410ad61fc887c85431254320847b056a0a843f287ef052e1fac15ec67700b618347044225844a22b213bc58104ed099632183dd07d1089604f8225116a229c13287de844b19dc15e8dbb044a15a444f42258bae0af418e832310d20b4c46688bf112a1f9423d84151cde1ce4112882485a7172c6dd84ed0bae0b4c304803907c6035c1b7818285a7172c276831d063e00e406b8faa857b0eec18e8323064219642eb805b0cee1534144832705a6105439b872d07920af446682bb11a50b4e45f82bb11950af61f883f311460aec6f6888c8577160401c4265892e0b4a04fc8a70576223c15d87b909260af41fb847d04ca044c144831d06460c842538d111a1e027a132c47d063a0c841328182857b22d419488a709260c9415e87a6864b124c194863f064a21941fb83230642129c3ea874b02ae1ba2192c4930c7e0c8c1908324865311fc2428896864f0c9c4618481112d0c9e23d847d11250af631f82b485770af4453849305760b4c45a42bb8fde229c24987d505be11fc31f832306420aea192c2df0577035415d868885a7055c19083230c7e11fc36e874d06950af615e88a6858f0bc41ef42bd89260b1418e8323073619dc15e88c6858b175c45642bd88f619540a242b586460c840ab80d485430c8c19084a905421d2c15a82b30dd10a86191832106ee0aec15e80d4851304bc210818284cb02c41e083ca84bf10ac32e4255846e0a9463d42258e1e0f920f4c2df1c0907862158dac83031c3c0a840358a3a00d208fcb61023e0ba411481e904bd05de053898282eb3e946d181b51ee505ce0e682c5047a07e41eb804d003505c60e6822f1b99057619083230db9011e19d8487022636d40ae86c70812101c02380bb013614d41d841698a7a0ffc1d8412d8956125424b8a2a822f11f422340e785ba3d7a06fcd7b036a3ce200cc01906f5021e00c80868137006404d40d7803205a2061c01903c100ce00c8032812f006409640938032045a03bc01908bd01c600c80e680db006406f406b8032025a034c0190125019600c807680c30064038405d803201b202dc01900d5014e00c8068808f006403040418032017201dc01900b500c600c874280570064023402780320102010c0190075006e015801980320ba4010832500ca05cc40481710036009c132402185e20066192806502e620240b8801b04ca18d43df818100ca05c40ba81731012006c13283250b3a07e431290030cf20c2c032822503020d540328173101205c400d8265064a05dc00c82c305da0ba4410884302f63b4415082d310dd006600d801902ee0084163806502e620240b8801b04ca0c943d88181004f1354029402180ca05cc404817100360994192859d1eb1006e0ba8031004e008400c82ab064a189400d811102e2019426780d70b3a3f7c263853f054a0a5c0b984d50186179c0c086730f621eac3d287c5061e0b7419440c382e201940ba8fdf0032009c5b0815d0185035e032880902e605c41de403181ae0c9426384d50061035e06b81810f61035e0a780d682bb0c9c2388e8e81af0a5c19282af0e121bac36f880902e205cc03281530e4216a431d80d703020a240c187ad0f5602c40bd86ec81af0ab403283250cf2089412a87bf01ae05746ac43259012019419243c588fa) (ReplayFast.packedGroup 6 0x12f2016c4650949002e00585711cde098c06082ed005e37bc2d7802d03f500be0178571018212341ae835b07fe0fac1a983b7076a0cfc018801b026a376a017c57104c6030401783610d0a1d24236818e805f15c413180c1091a0ffc13983eb08e2063a005c41b04c6030424683bb03020bb40ec8bd1066e043c0a68141020a0d64108808106ba002c0178295011a0ca42b6830f016e376c0dac34507d902de2b686030c5e094447c8d5b03ce35a2046c1d903020eec0608bd1066e098c0a681410422106c087810506b202041ae802f06be123404680a19bb60d842b683ec811b10dc21886030842008427a84cc805f19e470184c71b423e8c75b8dd31ee200bc0da808d01421a6c05b42118182106c131810f020a0d640a0814d030e1114041851f09a6230430185c709aa135c005874105da084480044d784c60504222851f0c061354460814d021e03041768741039a08340ff44d58ade158401044d3830e0cdc2f5435986b2006a267c47f08f625ea266c18b11f1131e7018951130e23ac23f8dd880770edc01d441b86520372106c20d006e0eb20e0c1c102e90f9e1f3841b07d512ee03d844486d700046d540e39baa038c1b58fa8896f0fe45f344b587ee300222bc4ad0d5a03b21b8cf9d1b0a0dc47d0442b9b3a390c0708dd0884315240e8435980aa3a5218ac3f907ee2f5a022c0450305060618a8bc50302061c18a8a1706b217646008c3106e70fdc1df4359985e0c560c0818706b211fc23e83150bca2ffa18ac181030e0c541acc181030e0d644f4837308563f8c0ee8aee86e706041b9835913d2061c210842b8e96045c5d7442180d63f8c3cc8ec90cba04842f9844520b608bc1ab437397820d660c0818706b20dcc2ec842108ae045c21582df17fd115e3a5874d1fc63fa40ee81cb162510862ec8421022e111e1928bfe8843080c3a5874d0eaa3fa438781cb055e3b0c25a437386e60d640c08187096e1d2c20ccfe3079b077458843738302061c1b984b70e9a3fa40e58c2c86e70d640c0818706e61d2c25b43738c861a7c3cc8fe3092a08bc1ab905b03dd0d660c08187142617641e683591429069608b8a06830306940c0847f08fa0dcc19b8c150bae304a1b9c47b08ae11bc5e58a1f16b60b6c0ea8329163106060d28181066e285c5e2849705f230041b98b54830306945e281a5185e108424b844703022b940ea82df0831060624b82db03aa2c641cb81811649111e19484468303060473c4447884206946178b55092e111a0c0c1810f2d111e60e8c0107ee0e5c25581f5186110860d28a1687731d5438782af04df0a7c4cd426b88fa11ec60241a584d60694137833714262d441dc8bfc879b045c4ff426f84d606941378a13065212545a88287162109be50984b70e961d343aa8fe31fd21c3c0ee81cb04de30b425d8b1084df2d441678b8c84d709bc19b85d704d611fc23e8bfe874704e41e6426b84de0cdc2eb81a504d63ccc50a426f84de11fc23d839718350c5623e847b17ed09be0d2842104d60ca424a8f3304de0b6c263426f83aa0e5c589426b899a09ac0e68b4107ee111c7a583a30e961d540628b531fc61e6438784af0cba04842f98ddb055e3b0c5958e0b04dd09ae16d82d3072e0bec0e68bff088e08bc3a587550b1a3f8c3cc870f061212bc32e831504d62e3a266c42b05b60b7c263c39716a510ae24a81d515fa0fdc1cb83a3162510860d284211e660e4c50a4421834a10844e58a0d13fe0fdc223874d1fd239e421544c588fa2eba0d2c1a5178112f60af82498172092225dc2ed039a0c2410b828b09ea17b21e4c56b07ad06960d283370bae121c7a8849509562cd425c8bc2834b12ec1e48b35177606941cb8bc2897711fc23d839717910f264f484bb166a12545dd832907262bbc5e183c90b6512ee59a89e9092a121c5dd84ab089e1d2c3a68ba31fc61e647f481dd1cb63b2432e8e7915de031409085f3178607340d384451bb612ec0ac80b9017a09bc00d840d01e60b2c82d8ef0897702bc13044b98e9a0b8c38f446f88f611ba25bc11717f912d6589806b171d075e0eb874c81230a6416d809086b30d643aa44a385be3d7a250c1cd045e07da243c3f7175d120616d89d088ef11ec23e8a0088df11f4604445f87ee2ff2215c38906de2742210c4210856117c1fb847d08d23d7c16d839713a111a61cb8a2c88bf0e5c504442b872e27c2210c47f085610844f989c305ee09c2210c199084110ae4e389c913a60b7c250442188fe27ac4f38e79202e111a20cc39716c5101e11781cd093e0c342c2826d0c26185c20344098b0a02521e6c13500350a8630482a108890eae14c88f2874301a473540e983ba033407440f981f2307a1b7c2ef02e315ac0b8427d8b0a09f42ea83c4864f1754032417f88fa113c19784a707560f3207cc0f907d20e4c61040f9977a0dbc1d083e912da03e419380e702fe176456a43a187d20e5c610436f977a0dbc1f4896d074210241f4867700b617542648583184a0f160328f8c87430e841fb83c487430e841e2cabb1406108458043a188fa106451189a7137619cc05983a11b750dbe1f483d5184905fe55d83c5152d027e16d82fb062e1c1c3cc865d1fc63b2438486eb013e05fc153426f86120aa4792842a849302f400d40f988fa2fe204fc79918f2140c2fb81230492)) (q (ReplayFast.packedGroup 6 0x21a0d5cfe91ed900860a881ab0baa0c9c23180208743054433983a10ac6407a010c5cb0cce1604010428f8cea16145cb86c4851b118c13641d383a60e520d4c63d051e0a3429981a880e30c2417482371d0601c21cec2dd048d0d5e1fb83ca843f1e647f18ec906ae048410f439987ee23921cac3091bd106e600081b887230b7456e43858ce606c21c0c3f307ee255a1b7c3f307ee24121b5c3f712e50b3623e82cc86d328b415b89ae86cf125450b436185ba0b7c56040af890e252a02ac055015d0676249819c812f0aec04b40c38ce6030a12dc25b06d507ce22581f2858b04d4162411f85a2047a08ec2f902390bbe17783c886b317641b7427d8ce209f21aac00301f10aee33a82ba844b19cc112415b89e6056a0cec47b03390d3617c8a7a83df12540f7434185ee0be44df433f85ee0bec17c89c2866b0544020432f896a25d2196c33306620f6a18cc2f7039d0b5e387827885ab125c4f442cd87960adc2aa845d0d6d073e2aa81ce84f30bdc5f0405180a2252a0c9c47f094501465e18baf1a9e2a9a026c5cf0bba0082022c19300a201340c14043808601120dcc1cd0371007e00f8dc6847f08fc01040df81be3e02139c39d0e8106fe0df8ede84ab09240ac879083fb389c0728d7683830fec6d141bd8196031c1aa40578282051c02b83a28373068416b8173847e068c0b941b787f2295a041c35d010504f61248159027a0f820b3cee503f901261d38049075d05760ae863c809301243cd40db81b6059c0db81bd1d9d05d60ba81c11b0a06e47a2416782ce3c8a0a5c35b029618f2128c6330b7508866ef85ee82bb13d40ae41f783fa13c40fb421988e6172416b40af80360924057418d88fe11f458340c382a2030c01085810319083e1c883851b1107fe349875483a30fe45d140a1814227a20d8c49f1b6d047617d82f513c90016202849f0c12001414940a1819a2bba01ac443087e04e435c402f87ee304a005c3f70781000e176800b093e000c2028489023a0cdc3798113070202340af80b907460a4c7968441006a0d740aa802f0559000e050800312e1062632281cd06cd0386176801b049203820c0c2ed04920154070c10f02bd028600580a1118204ec14a80e1034209e2050c00b0c12127c17684070cea037415d8039045615f416681b1031206040508263080106c633a8609034e14f407081490c790606005867504560b3401c857d05760bb420380dd07aa1824001849f0312111422180e100ea102c0098df10a7218f414b8bd1099e252c1a38181035e07c449b418985da04e409a82490d72410c78980af00c200841d1818903fd00de01b83ab11e100de14f829d1249000e00582ed006e000c244811d0526044c1d180b902bd03c624b8f488007002c01b8609093e0bb407880030272016609a81410492057c2328005829210fc19a834c800703c401b800b0c120bb4222802d01c23cbc009805900ea0744131815f02aa0c5420083470556083c31d8ee11f9a3ad47da8e711b3a3dac0018413070e06c4002420f8d4a18dc7e68fb51ce23f3c6ce80d90659074600580370c121114070807b00ea127c0788ddb005a0284322815907ce0c5433a842a81431824016840101820282078c0370016182424f82ed034e038409a82490282057c0a48465087e03c41ca834c81e3002c01b8609034e038409a824905da05040af8149093e119421f80f1028e14f41d840f187320d32070c609093e1914176802d0886376c017840b081a09240af810f003601540578e6901ba15e416b8221052a03c201bc03707aa002a01bc00b093e0bb401b8489023a0cdc3798113011a0d040af80b907463cb437e8e2306ba00ba01bc00b05da00dc20380e1180e2f04107831908be12aa070c2ed0016101c01b8c0704aa03845e0845f132e3d2c0668b1081c3002c176840717820abc3838fe3079a284a01bc037001612340608263065215b45e881410222043c082814d08360d6407081d104a20da410c8f4284a3127c1288d5907d616642388afb08820d7459f4251893e0ffc2cb8afb167d08662278c35162a08461918a1a83a315b419480c1091a127c0e883f107f20fac5e082af08e21c1c2208fe306ba0f344fa41d18182360406085af1c3d0386005841b04c6043c060810506b20534088814117a215b4246849f0cfe03840e883f107f20fac59f84711cb9074606081d10856166c44c41d1978219fc2b683290182127c17681d1031a19b406182cd05e607fc22984eb042207041ec421184223d2c1df803d019a0b6c571421184e228a2107c74b0832083a0fdc319095503863588e6901ba3e0410c866c806f002c1768407006e07ec070420f8eaa1c3c4df82f70cde120418b41fb980e07ec3a587551fc61c3c1e689bf0cde28a2070cc0703f61d2c7f189ef03ba2bca01bc2ed0016101c108849f0182098c2b68187083603840a68b9b0b3216bc2d58afb06a61d0401b82d514e5038624f80c104c605346e98da101c239147c9820f1b620372108c5eb030e301c0fd87550e1e0abc5e041fb895a12a41fb849713fd00c623e89648017002c1cb803083cf23047978294830325ec4b3895d065e113c1f98fb08017002c0c089748017060400589731d8a3ccc4a5418f8136055205bc94d12a639e4493408d9e1a1bca018c18112e100be1768111074a) (ReplayFast.packedGroup 6 0x5c2f2807d03060b14217812f016a0b2c16883010b5616bc2cc83b1045a3cbc07d8a5e802f01f417480171d0e0b2c11d823900a2178c02e407d8c860ba411b888103a610d41304051802e04fc74382d10915001e539811102aa01f409c808f0cf2001c0288b610452122408f8405016a0b2c12e830101c6412c03fc51500fe07046c2407f80fe1b04777407f83760fec7914051800e023c33c811102aa01f409c8a7305d201fc02882cb05a202ac06f80e3885205d206fcf4d209502ae109824304350146088867905d210bc3518e870902046c12180510b5a02ac475894105fe254413889868157117c215407f81be1204165848120960b442c1847080fb04440aa808f0cf2001c17480171d0e0b2c168823901c604fc03e807f0916086c2ca859b1d663eec52f4007846e0c24174808f0cf2044421782290d463a1c09885e702be16fc08d83951dfa1344003821d0156226423c86790b6e0fc4096874b11d6082c4c44107846e22040e98106811f121c047830d0222060c0aa842f05a208e41e6848b043e04fa071c017027e3a1c20e807d2081023e2c2830d090e0ba408883fd02aa0a341688239091604fc24f81b104da16ac2d785a5087a40cc759843f018a38340af8b61091a0d1423c808f01c6380c7a188f71e9627e2245c41d1d75121e11b888105d219140e98107046e0c9c146c229051912067438f4d0026412a238cf4d1da50d4e3aa870f06a639cc5d4435393ae2a741f28b6481ff0e9c76a80fe808301e42c1857f00810a36174842f0b7e09ee146815e81c70d4c0db87550e1e038c13d82af1745038e0db87550e1e038c4cb8bc11ce60f9c5ce43fd8b0a0c3417483fd085e1a8c114815f201e0a321fec2d107fa01e45b08f4c887f16141164315862a3ba20dbc4ad062a0e044af40e3836e038c52f44298b2a08b21f1c47b03e6100c32a42699cfa07c47618706842b04745f0419f89260f8a0b5c215085103ee7b38269033e03ec0b542518c6209420fec1fd1f2106fe7ca81bf1af5086e0ba821b031506de0db88f886d330e43be8b9486c30bdc13c81e10de103ae23e812d07ee23aa028c17501b63be475f404d81f210fc1ed80eb00a20d84026847d001617641aa83688883262c111891286d325cc7b78908809b01342ec80031e6a1c243868fe90e0a236408b836880a31764001805086c32ebc4ff85d9092e0d541b081d512bd03ae22080eb08e20f6a229cc05089e2f72075c43f07b611045da800312a203ac556444187b610fc4f784410006281c18c89aa888328a42f2821f000611dc17b836711d626ac16e845f087110fe07c845306aa046c24685df05d211042ec843f07b601341f68481074a0aac088815f016202ec1d18155010a026c074896b089e255a240c49709521d543878279159a0f4c565444188a610fc1ed85d90bbe3cfc08d848d05d22eec1d282ab022211040af844f01760e8c0aa809b174511ce61b844f17e5114e5e0843f07b60d5422944718006114e24b897105222b22224c2dd0be111066bf894a887f03e450985df14260f6c08d848d05d227a42ec840b00063cd4383870d0f321c141d282ab0222057c05d80bf0746055403a8099088a17cc3048f6306ce287c47781d713f9013633a804c84b309646b1441386d2282a205c47f08f628721f6c47f08f6306a1edc12715bd075e22783da824f075c58883ed0816049c19f8270824f26cc6eb841315ee0c1c0ab882d08fe18fc48b8355089607cc20187750e660794703874d01aa17d42fd8543024e049406381ad0222098c5768433865a10520ebcb1107da102c0eb843315dd10de2258d728867177c585835508630b7c23f841888170fb4205832515dd0f7623f849706ae0c1c0ab863f0896100c00787751c0e03542a985510bea17ec06383dc88172c441f6840b13660cfc13889b2884319d411b860b061606a220cc44b0be1102e0eb83250816104e2ef8af088172a2423f8675009a03e4203c1f303561d320ebc9b30cea013407c81d70bbe26e20ebc1d703e50fbe17c8432809b0aec01c857d009905fe1f9817e87db2c442ec8b1287a30f441f243eb88f617c2081c2eb02050f9e23f8448867b14ec19e43e1979a11345d443df889611345d243db87f2129a1dac44b16ad077e16e81de8723261c487831912c90bf616f839083e311fc0f8423384660bf434183ee83b708cc170870903b61bac12541db8c7e1c1c38486ff1fd2076a1c6c1331df50e2e154815486ff083c1da4017802e004c09f420f86fe083c1c3437f86fe0e2c1c68d8c876b367c6cc416182c226a2161c3a31bb50546013851f044d00ae2b4867302a20f7c01582c30b0219a428885b0847b0ed48234109847a042439443218ce60c8213bc67302a2021c13b4197961e065c538416182f62652068c5870b1200aa034c1c702c100ce245803301a201a21e6c5890b0e0102022c4f500890cd624e87a0864337e4013c1511cd636dc231802684ef0544015421f8ce609dc19a41698642087a08ac67102d1041e0838115003505867f1816082d338ec2c485870b9605a21e4ceeb07c9059e299806102cd0d3e33a888485930b9c164402380460a7c36f834e870f3ecc7e583871b3509a67b3819f04d10ed628c8f2f044d07a614b81e8875f0bb40c443ab88fe3c5a193c67302a20104043c4bf0b02)))) (q (q (q (ReplayFast.packedGroup 6 0x13409381030bbe023a04acbd50efa2dc2047c44b0926109404781c50d7e3f8c7f4870704f23db45e7405380a60914003804d089601f40248425024e177c04a8ad10646242a029c0ab048a001c0938303009201340f281210506014a055c245000e0134055844b0092109409380fb0bbe02d404a803f121503ee1228007009a02ac225807d0092177c56840ab80fa001c0938d7f1226240c1e98910811f25ec4be83611299014e181805280fb1764024406d81fe2daa024c245000e0134249812700da01f407d89ab145223ac4f781c708fe0b943a282f7009210e203ec245000e013403e844d01f601b42498425024e023c08380ab06460e44023895a815702ac4a8410797a60a444c3408f95b62ab4191890e80fb03ec122806d0232001c0268493024e023c23f847d05d22d84058810700fa0a9406981790236254c7a883a907f2011c5d5407d80fa2f4a083c911155e2b040ea83a907f2011c55b40fb8bca01b61228007009a124c212812700da03ec795840b09521d543878f3513dd03ee0368245000e01342498425024e035c04782d9089637141918c3481af035c79f8291099d023e1228007024e013424984a91afe1d544a8870f04f2243a036c06d01f6023c122800700da01342128f2b0926049c25487550e1e09e44f4408f934601b61228007009a124c212812700da023c16c82911b8901b61758245000e0134093806d054a040c23d81070222060c06980b102f22f1c08dc2790dc6077a083c10308f62b12081c245000e049c0268493095235fc3aa870f121209e44a5406d892601b423d8acf020624f41488b6a82070f245e3406d8606124c0f284a91afe01b4094875505ae24d205dc30303ca04a449d406d8606109404780539afe079409489008093281c1fc804713f1001e02485df000d012605d80070bb2102c03881030236012407c849300da07cc2548a1d13ba014c1b68a1e80db01c43a687551fd21c3c5f082f51eda278a024c10302360b7405d80070bb2102c0388049020e01b4096870911c63fa446c412d842a1c247f4811f01ce104a08fc3f713fd046e08180bb000e17644d68071133a07c414e898c820702ec00385d90816267c4f589f111c2040c20389ec820702ec00385d913e2267c16a810706ae279a07dc47b1435038e33a8db68177038c05d80f9000e1764038810308fe11ec07d8f3e8207001c03885d9017603e4071810305f22f8438387091fc63fa46198f6d171d040e00380710bb20aac05d80f901c6044417481030cea36dc231815f085e0b445b485850cea04a407780af0bba156c1e2410381fe2dc45b5884d126a2dcc17283dc81ff0bfc3be812906f22f2a03fc18300fe007470640bb800e176405d8107180d02ee00380710bb202ec07180ff020e040c4a182231271041e2e782ab074a04441748106820703fc07180bb000e01242ec82dd092e040c331859312e5040e4c58969065e0f2a07fc0e30176001c024807105560b7417c849707ca10e412387071fc60594062810301fe2dea081c1111fc612bc0908155074a046c756801b013601d40f784b681ff02ec07182dd048e001c02485d9065e09a45ff40bb81c6001c2ec8f3f01fe252c2ec82ab074a125c08882e902062eec246844f02be2e8c05f80bb01360afa081cbc306ae2eba07fc1110092176415583a5092e0ba4254874d1fd203fc7b6895281ff125c254874b1fc62f1418387751d9217cc0908445005a05540af808500ea02c405f80af08ad038e07f80d7020603e40038071154e0be4071844b1589040e00380711542044407f83a5000e0aac0248aa70b9e0ba4081810782361234743815f05960b4405d80bf074610740aa8073045a177402e4103820e040c08f8ac114660a740f841038e961d540818f86823f045c484410785fa244c1238ac282070a747618a3681ff176400340fb87922e52071c1e502522a8206fc26b0891035e23f847b15a102d6569844b15ad0256554844b155501fe2c2867302a23e32036c11d062d014e20483e908962832024c5cf012a1774036400780a6179400380530c860bac03f81110306054c21a84b305960b4411d823917b606cc2f1805d045a416c0398ec1017e01242d385af1b75023e0478ad480ff08dc152807e81570f840238bd306ae2ed2047c44b159d014e0298bc080ff041c75f405394260be4029407d87922e72028ce8911d5001e5e0807f000e053c028807d074a087c5098183052e30bc04785e51831023e24b847b089e0abc383870d03de1c14255897117c6035c22f407f9782001c152805100fa087c50984970bca0a5c15787070e1a1c14254814507b230740b481ef0366416c12c407d800e014415282970bca01f45e0829701f201fc19c8c3280ff0abc386870503e62e1a03ec0f900fa1d5438782af13dd01f60f98a0c80a709c46164051800e0a9414b8bc1185a07c45c6404182520d3200bc2af147e30cc4c840078222001c0288183085e08ec00b8dbb04a6014c03f818a802f001c0c1842f05a20b2c0aa80170bca0b14144807d00a2023c02080b50b5616bc2cc80ff045a3cbc07d8353036e380c239811708a50146088800702aa048403e80170bca04e402881030512299c0c18dbb085e178c2e9805305960b4402e80ab1c1a08b2055d05b0a2a363c1d68a41132623d4077405182aa) (ReplayFast.packedGroup 6 0x3cc07c40b78066006c003874b0e9a3f8c7f482c7016e035c06880ff000b127c1638645008e1bcc6ba80050686386c1db82c281ff125c2d9849f000e2f040718b3515e239e457a40d1924e03444a940b781f21d2c7f180ff000e006c019874d1fd20b1c05b84930b66048c5e0897f15dd048e619843b16e103fe01982c70e9a3fa400d800701af271c4f880d185c2070205bc8e1016e30cc49a801912a1027e79f86508067006c553801b1bae252c01980d101ae011c0e8809f0955035e07f80070036375c4a5803301a227a479f84ab09520fc41fc8bc11e7e055c1dd8bc50c820c1c5d18b3517862eec73c878b1fc61e642d981651d92197463c8aef018a031c09085f30a063ab46ed808f02861ba406b841116d23b0c36c40ff8036375c4a5803301a203e412b80ff008e2eac23f812281ff03fc07c4123808e074425540ff803600cc06880f383e62eea068c74d1fd210ec5e1409f88fe2f0a047c5430af60ecc3bc40338726006c5e0402b9296006e00d8ac90066034404f801b000e175c72080f30056011c00c808f02462a6c0d58aa4805703cc17c801b000e1d54387802a81e7006c4d14033803600cc564408f892e11fc25583f9156500ce00d809f01a2023c2eb80f300661c247f481cb0036027c2eb8aca80670be401940f3935e26b424a847f09560fe402389a0811f006c564809f0036175c04787550e1e26bc73e89ac81a3006c484409f80362b2400d89a30726001c72082f9062e1c247f48acb152a39e4562408f85f21d543878033800e390418b402b9e322a5200dc2dd011e125c04f801b033e0f940ea87070e1a3f8c38280f30056071c1df402b805630b408982f104ca178407c8c33089a2e345888be3061603440198e911d1d00ae25683f107f200ac0dd40f3811e0f943848fe9013e001c0798b511cf23062079c01b013e0b1c616401b811e0be4138809f011e067c00d8113185a060c0588c2f07ca1c2c35581c307f237d41ec80e68037023c0cf83e50e0e3f8c2578121000e027c07f8799185e3d8c2f98ddb011e125c17c83e50e0e3f8c0b280c5095e0484386870505ba075404f8007183230b4588847b03ae04c47568be307e2069c0a18569063a006c78a846b020a03cc1208f0081ff0f943838fe30e1a1c143cc80f9036230bc07f84ad038f0fe40e1c04717c506c61f2870d0e0a07cc3838fe31866125c17c8165018a12bc090870b0db61e6416e81d5036203fc7b1832b095a2d5c58a8b930be615d40728e7f14f206560ca817b053e070a0d8c1f31839067e04f8970831f0b7416c83eb12f1027e04782f905ba0e4c0cf83e50e0e1c347f18705013e09c4091417d961625fc5c34123895e0484091829301f230cc00c8b8e8247125c0ea812301f21024589412383e6306a04fc08f05f209c40c780f9033e023c24b82f907ca1c1c7f181650196031c257879907260b74003809f02263a6c6188b531162079c7b1832b171e0a9c281831f024617dc0e4817c813f063c07c808f033e0e4c003849705f20f943838fe302ca032c06380c5095e048438687050f320b740ea8c3116a60fb460d88b116263d8c07381d71d5a17cc1f88be51bb6050c06b809f171d063e0478497033e0f94383870d0e0a1c247f482dd03aa0e4c0d8818f038311fc328418f9fc6125c17c8165018a12bc0908799031e12b41fc81bb808e2f920c7c1131866113407f8bf5173e2c9408682a91d5a063a0d8c08f07ca1c3438281f30e0e3f8c257839318360f9c0f08c1c83573f8c38382ce833f023c1c9832512e5062e020894282f30b740bac4cf083225ea0b4c1f503e5027e18f81c9013d05462258448823b04740f9414588f603e479e81f308961a243a682fb1fd239e4516411d8e9a3fa44e78e791451023e0478a12812f0bec1bb409181ce28aa047c39311ca04cc04783f9141a011c4fa408f800e0e4c4e58133011e19d404880390afa025c50640918726067c07c811d08fe102c023801913f6278c2268090823b0b7425584390eaa0bdc17a870f040204744dc813f803226c208ec97f131d023e0038393139604cc1b3808f01f2047423f840b008e079c4f182a702f6266208ec36705ba039c21c8a1f023a011c0f3408f87260b7409f847f081628b402382fb13f6023c18b413f81ce0ee42554133800e11ec4e58a1506ca09c479989db05ee285c4bf89b6826311ec0fd412f8de60a4c6ba8343076e0e8a096c29b0495049e183830315ed0426099810882370d0418b41198f3a1afc3a680ff0951003e2aa878b0206003a08ac2a9026e0552083c2db07dd040e7f1879901ff097c76440418532010207dc11513b1035e1548f2506120e3400d40b580922e02055c1130912108c2ed8348811f1c342268f2680fb246c5468aff06ae2c5a029c3f717ed0126365831b059d0036225800c800f001c23f8053009201362ec8a14800f09140038053011e0124026812700fa02ac0f985df13d6287417b818481571d343aa8fe90e1e09e47b689f0811f014c0248245000e01342498127133e0bdc2ec89ad05be1a2422585df1349014e0248245000e0134249812700fa014c2ef80d680a7040c047805300fa012400385df048a013422581270556124c05582dd04f207543838fe3084230cc49e40ab889610944a68bcf038a06ac35f408f80a6091403e8049000e)) (q (ReplayFast.packedGroup 6 0x350478e8fd3040a00447e68fa30b4e0aa40a981bf002d00de05880b30306253407a844b07c60f0c0ce4025860e009200ec00500122eba00dc2e102f604b2004c01d0036125c004847d006e041c027401d803a00240028abe803b006c24b8009000a2ae423e801d009f12ac1fb89088087040c228401d800e0074720804e803b006c24b8009006e0b6c00e847d008603e402d82bd0c1a0a5c1a68e0502421c34222870506b60dbc25540438bae010a027c3ef0035010e01b82db003600740048043048e242a021c03705b6006c00e847d083100762eb804301f2001401b82db000e011400e801a80870024002801b092e00dc16d890703aa2a2c13e8ac305f2010454f8451004b0aa40128266806f00240038a94804b068c02d401b9346002600d8025073a25c4012801b073a002401b80430e123fa415b897280870f9400d403788fa0b7424b805b057a183414b834d1c0a048438684450e0a0d6c1c084aa8037009401b801b000e00240128037139e0bc4247847d11ca02cc1fb80e700861c24386872b0e0a12ac22e83cf0a9a407c33980ea80870b74100811b070a266a01bc025006e010c027820111ae3a244cc404f8e123fa415b8a148087002402182a1004a013c157870d0e0a239408b8a16809f0a5c15e40438012052415e4037800e272a015c29f0532292a013c495012d00960028025088e27fa012c0650bae001c0028009008a00ac16e801d8512125c33b805b057a14cc3068297069a3814090870d088a1c141ad8f2f06be10040db801d0086027200ec20f01b22952004c00900fa00dc00e839d0446261a00ec00900fa00dc00dc0511451003e17b89c0801301f401b800f0012001c07c801b073a24bc24982dd008209dc4a0401b801e03e42498113030602c403e847d006e103c0048005000e273c13b801d0ce636ec2a6841f00360fdc46d401d861a060c00e802501620bc400380450ce6009c03f8dbb1cd6383427c84cb036605ac2a680770a3a0ab44cb8fa501b60934021804f1f3a0dc472b407d806e01960028bfc806f03e403e80b7073a0be424b8009001e175c16e8007006e0064068855506321bd41ed8299122900de03e80b7073a0be424b8009001e175c16e80070cea25fc07185851cd611b430086070bb6028c032854b0a9a034401b86f481a3062c49840b780fa003c2eb8005088d01f6007802b0bae285474488e4805700144ff400f81f2001403e8c070056003c05b844908960b647448c34816f301c0a88c0480fb03e403e847d05ba003c0158497016e112422582d903aa2c2a05bc2f100560024003832080fb00ac00780051816001406f803388963012015c00f001200ac07c847d05ba125c0028033016e054403e81d51ede05e205bc00701a2080c05b86751cd617cc13a817c81a311f417c849705ba03441ed8f6f0d12112c5ac40d188fa2d3417c844b08620794094897f166100ce01980b7044a0f1c5c340b788fa0542019c47d000e11242258b4c8057003c00480f9000a00ac603815117ed00ae17c849705ba0014015827d062e0f1c3838fe30066059479880cd1e7500ce344844b044a2df2015c2dd000e2d0c23d8418801f03e400380050012003c7958477092612a43a687551fd21c3c0e5802b023a2872015c007091e0bc44e782cf04f226fc1d089e0801f00140048007001e03e40038493005600cc1fb88dd0123239c0b488ec80670f2c0998a1c8057124c00284770ce236ec2a6827d0732006e16e84ab08721d3415c82f70dbe078c05988da801f27245018a01003607cc3aa870f04f20b3c07d89b480130b7400280071e7a003c07c803301220be41f281d5048e1c1c385870d1fc61e6436d8705095e05946198121018a0024015810318f23d8c25685750be62d1c5828b8101ca39fc0ca8a688057001404882dd048e3002004c00f000a3cf407c803301220f94383870d0e0a0b74123800902060d2c2eb8bfe8013003c00380051e7a03e4019809105f20f943838fe302ca0314257812105ba091c0898b4b00560aa41c5845514ca05ec14f8f1f001216bc7774091816e024417d8be10e1a1c140d24091941611f404840b7816e0bec5f0870d0e0a045c2eb8f55030a282205bca0b1d12175c5164033801e03e416e8005000e00cc1f282470e1a1c14023c1f317ed00ce07c8f3d08ee011c505803301230fdc048404788ee0b7417d80e70d120fdc7ba403388ee03e479e82dd1416274c50f80b307ee07cc0a284390e9a196415c8614801f3cf4002800701f200cc023800f07a226244b2847d0952040c4978707040223f2007c04705ba001400385d71d8a02dc068800f05ba24c42f881030e0e080447f40d1800a0b4c4b340b7800a11044b44047800a238c47782fb11d6175c0e788ec806700cc0c788ea806703e479e82dd000a00cc02380b701a2003c0ba40d192fa10c44c540b792ce10c44b0404785ba00cc0028f31008e1df420c893d00d30aa433b805b0a663572023c2dd083225f2019c0051e6223bc47382fb06c500ae5c280411695003e00782b68037272450081691411001600d8aa70066006c00382c7008e0014015849f000e2eec5e18bc113d22cd41728675069e038c73c822b16d22bbc050878b05e601a2023c033058e02dc00d80f901a2011c06b82571745035e2498953128e11fc22684a881a3) (ReplayFast.packedGroup 6 0x19bc60d402587b60094225816900122bd200cc005001e00641aa818712e624a40b4896a8033036c1f4801900660f6c48d8169124100ce06d83e9060e133c019894d12f60b7c021403381b60fa41838641099e125c0ab81f30806112c3a680d51c0e07947c48733035a02942a18063024a17ec2fa803307ce259c3e08432806725243d784328033036c1f4800312fa262c0f9874d1fd2072c4aa400f801e0e4c002835504c603d400c8c18801f036c07c849702ae000c0028397006e0134320806700660f6c79d8b15160a20e4579844b0806014c00783f71bb21e7c39980d506620ccc07b85fb0bea150c0de839a806707b4066803304d6381a033c003006e036c79882d91c0e07943ba8733123e25944bc87bd00c604942fd85f50aee033c003404d81b6000c2378c3b006235fc591403180062622015c66f13e500a600185d9145500961838641092e055c23d844b08061dd4703873301aa17ec063808e8043000c4ba400988fa0c1c24b84b0800f0cb402940038042001c173864500060c342c280670ace073411780970aba01e406484a10a3e096c13d40038042001c0c3800907b600a417b8021000e0d5400180250646006c22c40258052000c16f847f00120f6c17b8021000e0d542498025003610e2012c0250052000c16f847f00120f6c010800706aa00ac2ef80bb089625aa015c00706aa124c4a08129069a0a7447e402580420a942108970800700241ed80290042001c001802b004a01341ea8a28804b0084003835503da07747f187070e9607cc01885d9004900c660885e5180900ae001800907b6008419382a500561084514402b80420c9c03f81ed078200ac608400380120f6c01482f70042001c1aa8077000617642ef8ec511da250c21b897a8007261c4758021000e000c1aa85d90bca00c416c8d73128101de010832712e500a60108007030e00241ed8021000e0d54249802900ee11fc02f85df01e61d2c7f1809f03ba27a204fcf5311c101de00483db0042017c2ec89f112a607b45db405f81862542014c00907b600840038327017e02bc4a583c113d100860148021000a08bc2c28ecb018a0a3c1ea83550926002419482ed01be0f5c818854d180e0ed42548dd90e9a01dc4e8405185da09248004021800a0f5400483db0052008400489cb06462d4a015c5df180d00a60048b34804b2e0c7398a6480430024494401b823e239200cc47b001f07cc201844b03350026002800f08fe008400d82db00120cdc147835509260064012811f09561d5438782cf073e04fa012c8e500330d5424980210012003c00d82db00820094191828f00322ba2012c0210012006c00c835509260b6c020893a801f001400480210bae006c16d8337051e0d540078493004a3d54476805f14110096249800905b6091401281d51625009600c80d08043036c0028009003619d407c849300420a3c06e802904c603040a7814d004a00ac0b4805111ce277414c86b080a305a424982db00822c2c191893c80570b6c122808700561ac2014c009051e008424982db180e027c0b4805109561d543878029073e26e204fc0090042301c14782db00fe003c21c408781a223b200dc0db010e00242eb8005066e006c0578005017e12ac3a68fe90e963f8c00480190f1e03aa043c0db01ce027c0028bd1065203e407d809f0776002412280dd014219d4722844b07be14f404340fb92a605a44a6409f9e7e036c00d80f30e9a3fa45e182e3013d03ce06d80f903e612ac4a683f7176103ae75e89f080130024073c3d50009039619b800481b7000c002400f85f2003a004c005000603e461682e302d2036c07283290012039c60282471435039e00280db05da40c406fc1cd061a037a004c005185a0b8c00180f902d2036c07282ed075e0c34249897911d640c402080b91282161400440e585da0734186800301f205a45e3903101bf1614117807881b7036c6168005000603e40b4834101be0cdc4b88b1101c70c8c23a8a0681bf2c54108897881b730b4002800301f205a45e3895115e60cdc061cbb503da27ba004c009012d02fe7a883371e7d02de1aa80048153153416e8aea814711f423d8b42807714f41ff80a9067604341d38075017e1a0401d8eda813b0fdc5bd4097845e401a044c6090c79021e1108087176100d601c857d0576127c29e8539056a00d2043c4bf07fe0cf203fc36b17fd00965cb857d004a0aa4305830b12fe02240d48539047d01f62e585d5018501de7f483aa8087010c2f840358c1200d401c402988fe00a2032c645093e04ba00bc537002d014e22583e280a3014c4b5400983420022027c00103d500de17c8126804b132404340218cee008200fc3db15c100760ec800480170b4400f4009845e05ca002c009178200245538009000a007400580af07960b3424b80b311c1002e00580091785006e2498bbc8017007423e8009000a001c00580f90bae0a2433b865900b60af416a854d0a660aec15480110162005c01283f302fe12ac59b8a4f16d61d34375801a804b251c5b28bad1666293400d81ff022d005e306814a8023053c0c1400b803a11f400484930bae27a401b8011129a0fdc00584ab15e21d2c13e8bcb004a01b2008c15700b614cc27c86590a9a19dc2498007008a11f40f9844b080605fc3a5874d0eaa3f8c0d6870f082e))) (q (q (ReplayFast.packedGroup 6 0x4a42fe829904650066000890d055208c459688fa800f000400c8225000d00660008980801f260c512800d89360752003c3c7127d0016000896e80072efc000c025001a00140038003065227a405b800f1eaa000400c83f70332282200cc2fb050217f40cc89e2800300644f4800d000a003c0e682ed000206644e8401993d202dc002800f1eaa012400c803713b1006617d800d039a0bb4184822f00360a142ba8097006201e40d081a3002a12840fb80fc801f003c0108005072e006400789e905f600741fb8a06804311f423b85e51391007605b82810bfa27842ec89c48033003c321800d000a1a7c4e5400f848a001417681710019000608882a501a600041ca4009822640c4084802b0491000e003800d000a000c00483291415002600380b709260094001847d07ee12ac3a68fe913e600242c98a2c8013000c00380b708fa124c01283f7095627cc3aa870f00520abc13789d2800f00340028329016e0094003847d08f611fc004877d001e2df45c18b670bae179405a8b28801f00940048307000e11fc23e800d000a073418483d9001e08bc010858d0e0e11845a480a30bae2d1a007c025098a001a004c00708fa000c600400782ae02dc249800d003a080c00180270c820c1c3be8019035a003c0198007007a010c7ae879f1e9612ac00485030bea031c3a58fe302063b24092842d0dd2150c047857b0ee605bc0b686ff05be2cc442e85df06f60da419884148087003c05b80270efa0272004c0b70efa124c255874b0972040c0048b82807b001c019800f016e009c3be8b8106e62e72003c033001e02dc013877d0c82055c2498005072e2e041fb81171eba1e7c7a5874b0a0617d406580c71fc6040c7648125085a1ba42a18009000d00ce0078005016e009c00c81ad060e1df432081570926000c019803d109a2d9c04a83f7022e03c414082850e9612e406580c70bf617d47f18103164e3b24092842d0bbe1ba40368543086500f605b877d16dd00ce1cb8b6e801f0014006822f004e02dc0e683090b1a1d2c08b800f007a2ff2003c0b71702216c59785e5000e2e4a017c0e1002a0152013c027005e000c19783bf186100be00280b700060e5c0198129005e03ba019c00d000a0bb417780b9051613d40198003172100ce0e68309042e0174018c22f039a0c2410b8097034606e403081f8804f000c5e2402592e2003400280b7004a009c018803305f6010c46e88ed030e01ac23f88df0bfa006c1404043806202dc012877d008600f42ef8924808702dc018877d001a00140128033004e133c023806b1286010c49e4047899e24c4495804385be1062019c92711c201ac3be89348063009c0068005004a02dc0018933131623bc0c3806b08fe2514094832f01dd009e01285d9125100960188025016e00cc0248027007a237c05b803305b6124c01282450062009c01e82d3010d00f600282ed206202e40898489001a0734184810901c204541178e28804f02dc04882d3016e133c16d897b11fe112c14f8026806700c40128005016e03ec01e88e08063009405b8493001a00140e682ed0006262c47782e302d225f424481132062255405c8041045e2514184810901c200ae7148114804b00341ac8004804308bc164400f822e011a006c00f001a00944e083db000a0d540b489b911b6000c4e180e5136600844da4025800a003c0068397137d00861fb8192801b00941828021001e00141aa802b08fe003407280310066006c0c94033800a0bb481880b10226039418289e707ee045c140874f0bfa1aac4ea80ed02120214026403181c6017a006c02b000a0d540188263030e03d4506800d139500c624a8641006207cc3aa870f0cde07cc3a68fe90896100c23f89e70ca2193402982b306f900c650081170eaa1c3c33789ea8057001450a839714250096010800f000600141aa802b143e039450589f307ee0cfc22c8024805700141aa800f000607cc3aa870f00560096002800f000611a45154021801e239200cc4970231003e00c800f00420f6c2448497000a0394089835505da06340af8025017200c4019877d008612e408b84ab15ce0424124811501362be2021c0e5031a0f6c5838af5006f0fdc1c44033800603941ed8b2515ee2c2417182468063001417680250912044c0af80b906aa125c00189230efa245415481090492045404d807312320b04226812a804302dc002800f00320cdc01882ed0606125c81880b1004207740f680cd00661b0c7f184c10efa1b9c3a58257006e075435480e905620b6c3a88206806f0bb481880b902262d9c01b8ba0804300c47628021007a010c16d82df00c5010e181804280c7177c498404d822a092201ec77d05da40c405c8113126a0aa40848249022a026c03980d705821d2a01bc1090492026c08a4031806207b40198bb5007e3042019c1ed000630541918bb880630bb481880b902263b14018877d12a2261c4a082df007a04242f883150492040c04d81370e0e07a40aa4019801e175c00c802587b6039448f8af305b6091c5824019801e00640f685d7092e03942f2805f050e2d1a00cc00f0bae25c2007c00f003200dc019800506aa00945854037801e00640ee8fe30e9600141aa81f318360c8c5dd4033800600cc1ed8b25163205a405b403383ba3f8c3a58707000600141aa81f31796) (ReplayFast.packedGroup 6 0x3a005c0010512004c00380f90032002415e865900fa18e40a9801108021534005800f01623a1455a8b3d00462972009c00701f2006433b801700b5003e1bf820f001e0e1c1c18fb6801f0e3c3da400b80022e9c0198a508013001c07c801905da002400981cd0016024c20d822f07ae07e405e81591c1a01ec037841d041a003a005c013001208bc00380f900160bb412180ad1c1a00ac028401381ba0022005c1390975002600c82ed000e03e400a86110126004c00481cd045e002a009c0010032001c07c80150c22024c301802105da004c00481cd065208bc1eb808d068e059c51e8159004a003e20082508013000400d801f000e03e400c80150c22003c0018f03147a0024508402580023df47368f7702163dea00ac01f0042006c00380f900320bb401281e7001e005411780270292051c09a824900a212846ac855d0b3e168c0ae4027847a111200ac0010036007c00380f90032008401281e7001e0bb418780270292051c0a081350492057c2338055002a28f470f82ed206204d40258345009e015a013c00701f2009400c802103ce007c187803700360bb42228ddb005a009c823826302be132c25f80ab0bdd0096000801f0042006c00380f900320bb40098139088a376c016835f010201d40f3800f005e02341a38401004a0734117822703fa356451e857502b2055400180350986064474b8637005100d60008167041e2cf45f789f705b60cd2017c2ed01820cdc2b681b4804b000400d801f0032008400380f903ce003c200802502b2053c51e8d8107ea2c0c6068bb3140a00fc607402582aa0a5c01d401f8042001c07c801905da127c304802500b2007a012c001000e03e400c80250c12127c3228021003604e42228ddb005a110c03a85c9075e001433a8035007219ac044857505e60a5c5e8815b0802000c017899513ee00ce045837e805f000401882df06221c1c3728b0f1716065c0668208805300040d780d914b90096304849f02760a544608081003d008600c82ed000e03e401081cd004a1844017822f0126002e1eb805103f202f40ac800b026a1e42005c22f0596002a007c001125a253c4c288e9127e00a416d8663066e003a017c1cd00260d7404c820d045e024c0fc4025804a008400d800701f2006417681a7005e04ec0a48147028204d41318249005208bc29e83d71ab2168c31e402f800e03e40d38021039a0bb46ed802d004e057c09e8255059608bc6e34029800224b44a78983130a23a449f896305b6198c41b40258042001c07c801905da062424f8609034e007c09d813500950086000800701f200bc09d801905da006c0108025028204d4124815f147a11e40018029000224b40198982805f000400380f9003200840178611000a28f401dc0290005002613f800900623f8c16f8fee8053003413f8028806f0bb4232840d03020862017c001000e03e41768019004a007c6ed802d0922009c0af813d147a00140018029855e00343838fe30011003e000892d001e260a013c10f020a0152012c139013209cc0414021800e03e400c849f0c12069c00f81490a7a19d4044401f8886376c016840d005d006e1cb8018801300042d98b0e800f000400480a7000200244748007003601c449f81290936253c76c8021003e38940b18fe30e0e0dd447d40218002002405380010012044413180070042006c038894f12c624fc16f8485004a009c4c24025800e0a3c00d4021803e0094004401f8012006c32580208037006c004c001169e00040048019000600a4003803b006e0ca476c8043000200a40018009003d00de01b800d00020b8c24d804116fe3a24551403780020a3c0248037144d0126000801f85c6007a021c9df135200f614c803c807700240018029000224fc17182a311d1002600080190552001c001802905c610944bf8e8500120ca40218a27132a058424c829f046a0c4c50c8707007604043cc8ee70f26109c2f98ee31e4a4132021c001065225fc154804907ca1c1c5388c2b053e05ec021404980020ca456340438202040c7734009800e00640018029000a0024006800100863a245fd404380020ef455e4009800225fc742830905c607341178009008628144ca8485053e1dc2004c1cd05da0c2400440438002010c2308a7715023c3c73c4047890a2fea022c0010f2e1c3c1f28ac6808700043848fe9182d00f61718313049e116c0ed403386ca24fa015c711094100a601880010066000c0158029006f01244ef4029800600a4019c069003100ae00c802b00630004614402b800e09f40008c2a8053000416d801f893601045c540198002309a003c001000e006400f40279b521942010c5d9004900660008019000e00842ef85d9004a029c000894f12ee0b7c2418350804b00040bb4021800224b44e68b39038a3f8c383866f000227344968b39038a1afc36f8b5f07260e5c32c8b4501522a6200fc01f014e247200ec001014d00660038019003700040538980803300045ae400f9cf225da003c001000e2842006c0011421001e0008b0f0006001c00082e3093607544b74007800200340038003163e3c0c58e83930cb20e5c581854d152202cc0118a38801b000448e80078002000c16d800f0006001c0008a1105b60032003c001000609144748157000e26143208981072e01144868019127e)) (q (ReplayFast.packedGroup 2 0x79c0008e8500022b1c0008c29169e00f45c5400d8002003c004800c801f00641c9800b80020064004800b0bae25bc0008bbf1c82003c0188001008a011c328400f800226a45128e891409002e005800900060004006c00d008a30a460b8b4e8017000400380f900320a24009800b12b20af431c81530802) (ReplayFast.packedGroup 0 0x801d00090006001800f00160064004800701f2003408980651d36))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27777 : (runProg 6 (evenMask 217) (s27777,get4 s27777 0) p27777).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h60 h64 h76 h78 h80 h84 h103 h108 h120 h122
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u58 := (R u122 Z2946 122)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s27777 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4274 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1147,(R Z5278 u79 79),Z1147,Z1147⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R Z5795 u39 39) u103 103),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z3026,(R Z7088 u108 108),Z3026,Z3026⟩⟩,⟨⟨(R u65 Z130 65),Z4561,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1400,(R (R Z5411 u84 84) u112 112),Z1400,Z1400⟩,⟨(R u45 Z2334 45),Z6132,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3320,(R Z7313 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R Z483 u12 12),(R Z4801 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1566 29),Z5553,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2579 49),Z6512,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3591,Z7534,Z3591,Z3591⟩⟩,⟨⟨Z906,(R (R (R Z4895 u60 60) u72 72) u112 112),Z906,Z906⟩,⟨Z1830,(R Z5677 u60 60),Z1830,Z1830⟩,⟨(R u120 Z2818 120),Z6831,(R u120 Z2818 120),(R u120 Z2818 120)⟩,⟨Z3856,(R (R Z7642 u24 24) u64 64),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4326 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1193,(R (R Z5300 u60 60) u79 79),Z1193,Z1193⟩,⟨(R u122 Z2182 122),(R (R (R Z5825 u39 39) u60 60) u103 103),(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3048,(R Z7108 u24 24),Z3048,Z3048⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4623 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5446 u39 39) u103 103),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),Z6228,(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3359,(R Z7333 u24 24),Z3359,Z3359⟩⟩,⟨⟨Z512,(R Z4824 u72 72),Z512,Z512⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5580 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2617 113),(R Z6576 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3645,Z7555,Z3645,Z3645⟩⟩,⟨⟨Z979,(R Z5212 u79 79),Z979,Z979⟩,⟨Z1857,(R Z5708 u96 96),Z1857,Z1857⟩,⟨(R u120 Z2879 120),(R (R Z6868 u64 64) u108 108),(R u120 Z2879 120),(R u120 Z2879 120)⟩,⟨Z3886,(R Z7704 u64 64),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4422,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1299 93),(R Z5353 u84 84),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2237 u108 108),Z5956,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7143,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u78 Z293 78),Z4652,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1483 29),Z5479,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2507 113),Z6364,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3463,Z7492,Z3463,Z3463⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z4846 u60 60) u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1752,(R (R Z5617 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u49 Z2682 49),(R (R Z6651 u64 64) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3732,Z7582,Z3732,Z3732⟩⟩,⟨⟨Z1009,(R Z5233 u79 79),Z1009,Z1009⟩,⟨Z1936,(R (R (R (R Z5729 u39 39) u60 60) u96 96) u103 103),Z1936,Z1936⟩,⟨(R u122 (R u113 Z2927 113) 122),Z6957,(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩,⟨(R Z4041 u72 72),Z7770,(R Z4041 u72 72),(R Z4041 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4512,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1360,(R Z5380 u84 84),Z1360,Z1360⟩,⟨(R u45 Z2312 45),Z6048,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3242,(R Z7215 u24 24),Z3242,Z3242⟩⟩,⟨⟨Z354,(R (R (R Z4773 u72 72) u79 79) u96 96),Z354,Z354⟩,⟨(R u29 Z1505 29),(R Z5516 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),Z6444,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3530,Z7512,Z3530,Z3530⟩⟩,⟨⟨(R Z745 u16 16),(R Z4869 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1813 u103 103),(R Z5646 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2770,Z6798,Z2770,Z2770⟩,⟨Z3794,(R Z7605 u108 108),Z3794,Z3794⟩⟩,⟨⟨(R Z1118 u24 24),(R (R Z5255 u60 60) u79 79),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1968,(R (R (R Z5763 u39 39) u103 103) u112 112),Z1968,Z1968⟩,⟨(R u122 Z2989 122),Z7054,(R u122 Z2989 122),(R u122 Z2989 122)⟩,(R (R (R Z4224 u39 39) u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4282 u39 39) u84 84) u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1171 u24 24),(R Z5283 u79 79),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u109 Z2116 109),Z5801,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3031,(R Z7095 u24 24),Z3031,Z3031⟩⟩,⟨⟨Z148,Z4568,Z148,Z148⟩,⟨Z1406,(R Z5420 u96 96),Z1406,Z1406⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6168 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3326,Z7318,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z489 76),(R (R (R Z4805 u39 39) u72 72) u103 103),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1590 93),Z5558,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2589 49),(R Z6532 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3615,(R Z7539 u108 108),Z3615,Z3615⟩⟩,⟨⟨Z928,(R (R Z4902 u60 60) u72 72),Z928,Z928⟩,⟨Z1834,(R (R Z5681 u39 39) u103 103),Z1834,Z1834⟩,⟨Z2831,Z6840,Z2831,Z2831⟩,⟨Z3868,(R Z7654 u24 24),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4362,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1198,(R (R Z5310 u60 60) u79 79),Z1198,Z1198⟩,⟨Z2198,(R (R (R Z5830 u39 39) u103 103) u112 112),Z2198,Z2198⟩,⟨(R u122 Z3079 122),(R Z7112 u24 24),(R u122 Z3079 122),(R u122 Z3079 122)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4632 u39 39) u103 103) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u76 Z1449 76),(R Z5457 u96 96),(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6248 u24 24),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3385,(R Z7337 u24 24),Z3385,Z3385⟩⟩,⟨⟨Z531,(R (R (R Z4830 u39 39) u72 72) u103 103),Z531,Z531⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5589,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2650 u56 56) u60 60),Z6596,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,⟨Z3668,(R Z7567 u24 24),Z3668,Z3668⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z5217 u79 79) u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1866 u108 108),(R (R Z5714 u60 60) u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u120 Z2883 120),(R Z6889 u24 24),(R u120 Z2883 120),(R u120 Z2883 120)⟩,⟨(R (R Z3986 u72 72) u84 84),Z7733,(R (R Z3986 u72 72) u84 84),(R (R Z3986 u72 72) u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4450 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1328,(R (R Z5360 u60 60) u84 84),Z1328,Z1328⟩,⟨Z2241,(R Z5984 u24 24),Z2241,Z2241⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7174,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z303,Z4668,Z303,Z303⟩,⟨(R u93 Z1488 93),(R (R (R Z5485 u39 39) u60 60) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2511 113),Z6380,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3489,Z7496,Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4850 u72 72) u96 96),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨Z1761,Z5623,Z1761,Z1761⟩,⟨(R u113 Z2719 113),Z6668,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3756,Z7589,Z3756,Z3756⟩⟩,⟨⟨(R u29 Z1051 29),(R Z5238 u79 79),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1945,(R Z5736 u96 96),Z1945,Z1945⟩,⟨(R u113 Z2939 113),(R (R Z6975 u24 24) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨(R Z4198 u79 79),Z7789,(R Z4198 u79 79),(R Z4198 u79 79)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z4523 u39 39) u96 96) u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1369,(R (R Z5387 u60 60) u84 84),Z1369,Z1369⟩,⟨(R u109 Z2316 109),Z6064,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3259,Z7221,Z3259,Z3259⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R (R Z4779 u72 72) u79 79) u112 112),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R (R Z5524 u39 39) u103 103),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2551 113),(R Z6460 u24 24),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3555,Z7516,Z3555,Z3555⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4875 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1818,(R (R (R Z5655 u39 39) u96 96) u103 103),Z1818,Z1818⟩,⟨(R u120 Z2774 120),(R Z6806 u24 24),(R u120 Z2774 120),(R u120 Z2774 120)⟩,⟨Z3800,Z7610,Z3800,Z3800⟩⟩,⟨⟨Z1127,(R (R (R (R Z5260 u39 39) u79 79) u96 96) u103 103),Z1127,Z1127⟩,⟨Z1973,Z5768,Z1973,Z1973⟩,⟨(R u122 Z2994 122),Z7059,(R u122 Z2994 122),(R u122 Z2994 122)⟩,(R (R Z4236 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4294 u84 84) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1179,(R (R (R (R Z5287 u39 39) u79 79) u103 103) u112 112),Z1179,Z1179⟩,⟨Z2140,(R Z5814 u60 60),Z2140,Z2140⟩,⟨Z3035,Z7099,Z3035,Z3035⟩⟩,⟨⟨Z164,(R (R Z4592 u39 39) u103 103),Z164,Z164⟩,⟨Z1410,(R Z5426 u112 112),Z1410,Z1410⟩,⟨Z2382,Z6192,Z2382,Z2382⟩,⟨Z3335,Z7323,Z3335,Z3335⟩⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R Z4811 u72 72),(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R (R Z1627 u16 16) u24 24),(R (R (R Z5563 u39 39) u60 60) u103 103),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2603 113),(R Z6543 u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3620,Z7544,Z3620,Z3620⟩⟩,⟨⟨(R Z933 u84 84),(R (R (R Z5197 u79 79) u84 84) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1838,(R (R Z5686 u39 39) u103 103),Z1838,Z1838⟩,⟨(R u120 Z2871 120),Z6848,(R u120 Z2871 120),(R u120 Z2871 120)⟩,⟨Z3876,(R (R Z7660 u24 24) u108 108),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4386,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1248 u72 72) u84 84) u96 96),(R Z5317 u84 84),(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z2229,(R (R Z5837 u39 39) u103 103),Z2229,Z2229⟩,⟨Z3085,Z7120,Z3085,Z3085⟩⟩,⟨⟨Z247,(R (R Z4641 u39 39) u103 103),Z247,Z247⟩,⟨(R u29 Z1470 29),Z5464,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u49 Z2490 49),(R Z6268 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3413,Z7362,Z3413,Z3413⟩⟩,⟨⟨(R Z537 u12 12),(R Z4836 u72 72),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1729,Z5596,Z1729,Z1729⟩,⟨(R (R Z2654 u56 56) u60 60),Z6612,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,⟨Z3691,(R (R Z7571 u24 24) u108 108),Z3691,Z3691⟩⟩,⟨⟨Z992,(R Z5223 u79 79),Z992,Z992⟩,⟨(R Z1870 u108 108),(R Z5718 u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u120 Z2887 120),Z6946,(R u120 Z2887 120),(R u120 Z2887 120)⟩,⟨(R (R Z4006 u72 72) u96 96),(R Z7741 u108 108),(R (R Z4006 u72 72) u96 96),(R (R Z4006 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4474,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1341,(R (R (R Z5368 u84 84) u96 96) u112 112),Z1341,Z1341⟩,⟨(R (R Z2266 u12 12) u60 60),Z6000,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R (R Z3181 u58 58) u64 64),Z7204,(R (R Z3181 u58 58) u64 64),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4706 u112 112),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1493 93),Z5492,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),Z6408,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3498,(R Z7501 u24 24),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z605 76),(R (R (R Z4856 u60 60) u72 72) u96 96),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1786 u39 39),(R (R (R Z5629 u39 39) u60 60) u103 103),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2743,(R Z6688 u64 64),Z2743,Z2743⟩,⟨Z3762,Z7593,Z3762,Z3762⟩⟩,⟨⟨(R u93 Z1077 93),(R Z5245 u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1950,(R (R Z5746 u96 96) u112 112),Z1950,Z1950⟩,⟨(R u122 Z2978 122),(R Z7015 u64 64),(R u122 Z2978 122),(R u122 Z2978 122)⟩,⟨(R Z4208 u79 79),Z7810,(R Z4208 u79 79),(R Z4208 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4546 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1380,(R (R (R (R Z5392 u39 39) u84 84) u103 103) u112 112),Z1380,Z1380⟩,⟨(R u109 Z2322 109),Z6080,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3291,(R Z7271 u64 64),Z3291,Z3291⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4786 u72 72) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 (R u78 Z1536 78) 93),(R Z5535 u96 96),(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u113 Z2555 113),(R Z6476 u24 24),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3572,Z7522,Z3572,Z3572⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R (R Z4880 u39 39) u60 60) u72 72) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1822,(R Z5661 u96 96),Z1822,Z1822⟩,⟨Z2780,(R Z6817 u64 64),Z2780,Z2780⟩,⟨Z3818,(R (R Z7617 u64 64) u108 108),Z3818,Z3818⟩⟩,⟨⟨Z1137,(R (R Z5266 u79 79) u96 96),Z1137,Z1137⟩,⟨Z2030,(R Z5786 u60 60),Z2030,Z2030⟩,⟨(R u122 Z2998 122),Z7064,(R u122 Z2998 122),(R u122 Z2998 122)⟩,(R Z4248 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4306 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1184,(R (R Z5293 u79 79) u112 112),Z1184,Z1184⟩,⟨(R u122 Z2170 122),(R (R (R Z5820 u39 39) u60 60) u103 103),(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨Z3043,Z7103,Z3043,Z3043⟩⟩,⟨⟨(R u76 Z176 76),(R Z4604 u112 112),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1414,(R Z5438 u112 112),Z1414,Z1414⟩,⟨(R u45 Z2394 45),(R Z6208 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3352,Z7328,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z501 76),(R Z4816 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5571,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2613 113),Z6556,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3637,(R Z7548 u108 108),Z3637,Z3637⟩⟩,⟨⟨Z957,(R (R Z5206 u79 79) u84 84),Z957,Z957⟩,⟨Z1850,(R (R Z5699 u60 60) u112 112),Z1850,Z1850⟩,⟨(R u120 Z2875 120),(R Z6856 u108 108),(R u120 Z2875 120),(R u120 Z2875 120)⟩,⟨Z3880,Z7688,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4409 u60 60),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1286 93),(R (R Z5335 u84 84) u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2233,Z5852,Z2233,Z2233⟩,⟨(R u122 Z3093 122),(R Z7138 u108 108),(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4646 u39 39) u103 103),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u29 Z1474 29),(R (R Z5473 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2494 49),(R Z6292 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3427,Z7390,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z547 76),(R Z4840 u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1736,(R (R Z5603 u96 96) u112 112),Z1736,Z1736⟩,⟨(R u120 Z2665 120),(R Z6632 u108 108),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3715,(R (R Z7577 u24 24) u64 64),Z3715,Z3715⟩⟩,⟨⟨Z999,(R Z5228 u79 79),Z999,Z999⟩,⟨(R Z1920 u103 103),(R Z5724 u96 96),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2891 120),Z6950,(R u120 Z2891 120),(R u120 Z2891 120)⟩,⟨(R (R (R Z4019 u39 39) u72 72) u103 103),(R (R Z7753 u64 64) u108 108),(R (R (R Z4019 u39 39) u72 72) u103 103),(R (R (R Z4019 u39 39) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨Z88,(R Z4496 u112 112),Z88,Z88⟩,⟨(R u122 Z1348 122),(R Z5375 u84 84),(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨(R u45 Z2299 45),Z6016,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3208,(R Z7208 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R (R Z4769 u72 72) u79 79),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1500,(R Z5502 u112 112),Z1500,Z1500⟩,⟨Z2522,(R Z6424 u108 108),Z2522,Z2522⟩,⟨Z3506,(R (R Z7505 u24 24) u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4863 u72 72) u112 112),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R Z1791 u39 39),Z5636,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u120 Z2762 120),(R Z6736 u24 24),(R u120 Z2762 120),(R u120 Z2762 120)⟩,⟨Z3767,Z7599,Z3767,Z3767⟩⟩,⟨⟨Z1095,(R Z5249 u79 79),Z1095,Z1095⟩,⟨Z1961,Z5754,Z1961,Z1961⟩,⟨(R u122 Z2985 122),Z7039,(R u122 Z2985 122),(R u122 Z2985 122)⟩,⟨(R Z4216 u79 79),Z7844,(R Z4216 u79 79),(R Z4216 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4555,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1391,(R (R Z5400 u60 60) u84 84),Z1391,Z1391⟩,⟨Z2329,Z6113,Z2329,Z2329⟩,⟨(R (R Z3313 u96 96) u112 112),Z7309,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z479,(R (R (R (R Z4791 u39 39) u72 72) u84 84) u103 103),Z479,Z479⟩,⟨(R u29 Z1556 29),Z5542,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2575,Z6496,Z2575,Z2575⟩,⟨Z3582,Z7529,Z3582,Z3582⟩⟩,⟨⟨Z883,(R (R Z4886 u60 60) u72 72),Z883,Z883⟩,⟨Z1826,(R Z5669 u60 60),Z1826,Z1826⟩,⟨(R Z2809 u56 56),(R Z6823 u24 24),(R Z2809 u56 56),(R Z2809 u56 56)⟩,⟨Z3824,(R Z7634 u24 24),Z3824,Z3824⟩⟩,⟨⟨Z1143,(R (R Z5274 u60 60) u79 79),Z1143,Z1143⟩,⟨Z2048,(R (R Z5790 u39 39) u103 103),Z2048,Z2048⟩,⟨Z3015,Z7084,Z3015,Z3015⟩,(R Z4258 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4276 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1148,(R Z5279 u79 79),Z1148,Z1148⟩,⟨(R u45 Z2084 45),(R Z5797 u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3028,Z7089,Z3028,Z3028⟩⟩,⟨⟨Z139,Z4564,Z139,Z139⟩,⟨Z1401,(R (R Z5415 u60 60) u84 84),Z1401,Z1401⟩,⟨(R u45 Z2335 45),Z6136,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3323,Z7314,Z3323,Z3323⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4802 u72 72) u96 96),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u29 Z1567 29),(R Z5554 u112 112),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2586 49),Z6516,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3595,Z7535,Z3595,Z3595⟩⟩,⟨⟨Z907,(R (R Z4896 u72 72) u112 112),Z907,Z907⟩,⟨Z1831,Z5678,Z1831,Z1831⟩,⟨(R u120 Z2820 120),Z6833,(R u120 Z2820 120),(R u120 Z2820 120)⟩,⟨Z3857,(R Z7643 u24 24),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4338 u39 39) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1195,(R Z5302 u79 79),Z1195,Z1195⟩,⟨(R Z2184 u108 108),(R (R Z5826 u39 39) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3049,(R Z7109 u24 24),Z3049,Z3049⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4627 u39 39) u103 103),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1438 u12 12) u60 60),(R Z5449 u112 112),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨Z2440,(R Z6232 u64 64),Z2440,Z2440⟩,⟨Z3373,(R Z7334 u24 24),Z3373,Z3373⟩⟩,⟨⟨Z524,(R Z4825 u72 72),Z524,Z524⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5585 u60 60),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2628,Z6580,Z2628,Z2628⟩,⟨Z3647,(R Z7556 u64 64),Z3647,Z3647⟩⟩,⟨⟨Z980,(R (R (R Z5214 u39 39) u79 79) u103 103),Z980,Z980⟩,⟨Z1860,(R (R (R Z5709 u39 39) u96 96) u103 103),Z1860,Z1860⟩,⟨(R u120 Z2880 120),(R Z6873 u64 64),(R u120 Z2880 120),(R u120 Z2880 120)⟩,⟨(R (R Z3943 u39 39) u103 103),(R (R Z7717 u64 64) u108 108),(R (R Z3943 u39 39) u103 103),(R (R Z3943 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4426 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1304,(R (R (R Z5355 u39 39) u84 84) u103 103),Z1304,Z1304⟩,⟨(R Z2238 u108 108),Z5964,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7151 u64 64),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4655 u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1484 93),Z5480,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),Z6368,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3464,Z7493,Z3464,Z3464⟩⟩,⟨⟨(R u76 Z593 76),(R Z4847 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1756,Z5618,Z1756,Z1756⟩,⟨(R u49 Z2693 49),(R (R Z6652 u64 64) u108 108),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3733,Z7584,Z3733,Z3733⟩⟩,⟨⟨(R Z1010 u24 24),(R Z5234 u79 79),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1937,(R (R (R Z5730 u39 39) u96 96) u103 103),Z1937,Z1937⟩,⟨(R u122 (R u113 Z2928 113) 122),(R Z6959 u24 24),(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩,⟨(R Z4042 u72 72),(R Z7775 u64 64),(R Z4042 u72 72),(R Z4042 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4518 u96 96),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1362,(R Z5381 u84 84),Z1362,Z1362⟩,⟨(R u109 Z2313 109),Z6052,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3255,Z7217,Z3255,Z3255⟩⟩,⟨⟨Z357,(R (R Z4775 u72 72) u79 79),Z357,Z357⟩,⟨(R u29 Z1507 29),Z5519,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2529 49),(R Z6448 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3531,Z7513,Z3531,Z3531⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4871 u72 72) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1814 u103 103),Z5652,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 Z2771 120),(R Z6799 u108 108),(R u120 Z2771 120),(R u120 Z2771 120)⟩,⟨Z3795,Z7606,Z3795,Z3795⟩⟩,⟨⟨(R Z1119 u24 24),(R Z5256 u79 79),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1969,(R (R (R Z5765 u39 39) u60 60) u103 103),Z1969,Z1969⟩,⟨(R u122 Z2990 122),Z7055,(R u122 Z2990 122),(R u122 Z2990 122)⟩,(R Z4227 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4288 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1173 u24 24),(R Z5284 u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u109 Z2121 109),(R Z5804 u60 60),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3032,Z7096,Z3032,Z3032⟩⟩,⟨⟨Z160,Z4584,Z160,Z160⟩,⟨Z1407,Z5422,Z1407,Z1407⟩,⟨(R u109 Z2363 109),Z6172,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3327,(R Z7319 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z491 78),(R Z4806 u72 72),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1592 93),(R (R Z5559 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2590 49),Z6536,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3617,Z7540,Z3617,Z3617⟩⟩,⟨⟨(R Z930 u84 84),(R Z4903 u72 72),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1835,(R (R (R Z5682 u39 39) u103 103) u112 112),Z1835,Z1835⟩,⟨(R Z2839 u103 103),(R Z6841 u108 108),(R Z2839 u103 103),(R Z2839 u103 103)⟩,⟨Z3873,(R Z7655 u24 24),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4370,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1199,(R (R Z5311 u60 60) u79 79),Z1199,Z1199⟩,⟨Z2199,(R (R (R Z5831 u39 39) u103 103) u112 112),Z2199,Z2199⟩,⟨(R u122 Z3080 122),(R Z7113 u24 24),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4638 u39 39) u60 60) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u76 Z1455 76),(R Z5458 u96 96),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6252,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3395,(R Z7338 u24 24),Z3395,Z3395⟩⟩,⟨⟨(R Z533 u12 12),(R Z4831 u72 72),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5590 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2651 u56 56),(R Z6600 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3672,(R Z7568 u24 24),Z3672,Z3672⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z5219 u60 60) u79 79),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1867,(R Z5715 u96 96),Z1867,Z1867⟩,⟨(R u120 Z2884 120),Z6903,(R u120 Z2884 120),(R u120 Z2884 120)⟩,⟨(R Z3990 u72 72),(R Z7734 u108 108),(R Z3990 u72 72),(R Z3990 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4452 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1329 u58 58),(R Z5361 u84 84),(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2243,Z5988,Z2243,Z2243⟩,⟨Z3158,(R Z7176 u24 24),Z3158,Z3158⟩⟩,⟨⟨Z305,Z4671,Z305,Z305⟩,⟨(R u93 Z1489 93),(R (R Z5486 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2512 113),Z6396,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3493,Z7497,Z3493,Z3493⟩⟩,⟨⟨(R u76 Z599 76),(R (R (R (R Z4851 u39 39) u72 72) u96 96) u103 103),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1762,Z5624,Z1762,Z1762⟩,⟨Z2731,(R Z6672 u64 64),Z2731,Z2731⟩,⟨Z3758,(R Z7590 u108 108),Z3758,Z3758⟩⟩,⟨⟨Z1065,(R (R (R Z5239 u39 39) u79 79) u103 103),Z1065,Z1065⟩,⟨Z1946,(R Z5737 u96 96),Z1946,Z1946⟩,⟨(R u122 Z2973 122),(R (R Z6981 u24 24) u64 64),(R u122 Z2973 122),(R u122 Z2973 122)⟩,⟨(R Z4202 u79 79),(R Z7797 u108 108),(R Z4202 u79 79),(R Z4202 u79 79)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4524 u39 39) u96 96) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1370,(R Z5388 u84 84),Z1370,Z1370⟩,⟨(R u109 Z2318 109),Z6068,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3260,Z7223,Z3260,Z3260⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R (R Z4781 u60 60) u72 72) u79 79),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1533 93),(R Z5527 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2552 113),(R Z6464 u24 24),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3564,Z7517,Z3564,Z3564⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4876 u39 39) u72 72) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1819,(R Z5656 u96 96),Z1819,Z1819⟩,⟨(R u120 Z2775 120),Z6807,(R u120 Z2775 120),(R u120 Z2775 120)⟩,⟨Z3811,(R Z7611 u64 64),Z3811,Z3811⟩⟩,⟨⟨Z1132,(R (R Z5261 u79 79) u96 96),Z1132,Z1132⟩,⟨Z1974,(R Z5776 u60 60),Z1974,Z1974⟩,⟨(R u122 Z2995 122),Z7060,(R u122 Z2995 122),(R u122 Z2995 122)⟩,(R (R Z4243 u60 60) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4296 u84 84) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1180,(R (R (R (R Z5289 u39 39) u60 60) u79 79) u103 103),Z1180,Z1180⟩,⟨Z2151,(R Z5815 u60 60),Z2151,Z2151⟩,⟨Z3037,(R Z7100 u108 108),Z3037,Z3037⟩⟩,⟨⟨(R Z165 u12 12),Z4595,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1411,Z5434,Z1411,Z1411⟩,⟨(R u45 Z2383 45),Z6196,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3339,Z7324,Z3339,Z3339⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R Z4812 u72 72),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5564 u39 39) u103 103),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2604 113),(R Z6544 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3632,(R Z7545 u64 64),Z3632,Z3632⟩⟩,⟨⟨Z934,(R (R Z5198 u79 79) u84 84),Z934,Z934⟩,⟨Z1845,(R Z5690 u60 60),Z1845,Z1845⟩,⟨(R u120 Z2872 120),(R Z6849 u108 108),(R u120 Z2872 120),(R u120 Z2872 120)⟩,⟨Z3877,(R (R (R Z7672 u24 24) u64 64) u108 108),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4390 u39 39) u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u29 Z1255 29),(R Z5318 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2230,(R Z5846 u112 112),Z2230,Z2230⟩,⟨Z3087,(R Z7127 u64 64),Z3087,Z3087⟩⟩,⟨⟨Z263,(R (R Z4642 u39 39) u103 103),Z263,Z263⟩,⟨(R u29 Z1471 29),(R (R Z5465 u39 39) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2491 49),Z6272,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3417,(R Z7369 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z541 76),(R Z4837 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1730,(R Z5598 u96 96),Z1730,Z1730⟩,⟨(R u120 Z2659 120),Z6616,(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3708,(R Z7572 u24 24),Z3708,Z3708⟩⟩,⟨⟨Z993,(R (R Z5224 u79 79) u96 96),Z993,Z993⟩,⟨(R Z1894 u39 39),(R (R Z5720 u96 96) u112 112),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u120 Z2888 120),(R Z6947 u24 24),(R u120 Z2888 120),(R u120 Z2888 120)⟩,⟨(R Z4012 u72 72),Z7742,(R Z4012 u72 72),(R Z4012 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4482 u39 39) u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u122 Z1342 122),(R (R (R Z5370 u60 60) u84 84) u96 96),(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6004 u108 108),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3182 u64 64),Z7205,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z324 u39 39),(R Z4707 u112 112),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u93 Z1495 93),Z5493,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),Z6412,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3500,(R Z7502 u24 24),Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4857 u72 72) u96 96),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R Z1787 u39 39),(R (R Z5630 u39 39) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2752,(R Z6700 u64 64),Z2752,Z2752⟩,⟨Z3763,Z7595,Z3763,Z3763⟩⟩,⟨⟨(R u93 Z1082 93),(R Z5246 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1951,(R (R Z5750 u60 60) u96 96),Z1951,Z1951⟩,⟨(R u122 Z2979 122),(R (R Z7021 u64 64) u108 108),(R u122 Z2979 122),(R u122 Z2979 122)⟩,⟨(R (R Z4210 u79 79) u96 96),(R (R Z7822 u64 64) u108 108),(R (R Z4210 u79 79) u96 96),(R (R Z4210 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4550 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1382,(R (R (R (R Z5394 u39 39) u60 60) u84 84) u103 103),Z1382,Z1382⟩,⟨(R u109 Z2323 109),Z6084,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u120 Z3292 120),Z7285,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4787 u72 72) u84 84),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1553,(R (R Z5539 u60 60) u96 96),Z1553,Z1553⟩,⟨(R u122 (R u113 Z2556 113) 122),(R Z6480 u24 24),(R u122 (R u113 Z2556 113) 122),(R u122 (R u113 Z2556 113) 122)⟩,⟨Z3574,Z7523,Z3574,Z3574⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4881 u39 39) u72 72) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1823,(R Z5662 u96 96),Z1823,Z1823⟩,⟨Z2785,(R Z6818 u24 24),Z2785,Z2785⟩,⟨Z3820,(R Z7622 u64 64),Z3820,Z3820⟩⟩,⟨⟨Z1138,(R (R Z5267 u79 79) u96 96),Z1138,Z1138⟩,⟨Z2041,(R Z5787 u60 60),Z2041,Z2041⟩,⟨Z2999,Z7066,Z2999,Z2999⟩,(R Z4250 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4310 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1186,(R (R Z5295 u60 60) u79 79),Z1186,Z1186⟩,⟨Z2171,(R (R Z5821 u39 39) u103 103),Z2171,Z2171⟩,⟨Z3044,Z7105,Z3044,Z3044⟩⟩,⟨⟨(R u76 Z182 76),Z4614,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1415,Z5441,Z1415,Z1415⟩,⟨(R u45 Z2395 45),Z6212,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3353,Z7330,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z502 78),(R Z4819 u72 72),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R Z5572 u112 112),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2614 113),Z6564,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3641,(R Z7550 u108 108),Z3641,Z3641⟩⟩,⟨⟨Z959,(R (R Z5207 u79 79) u84 84),Z959,Z959⟩,⟨Z1851,(R Z5701 u112 112),Z1851,Z1851⟩,⟨(R u120 Z2876 120),Z6857,(R u120 Z2876 120),(R u120 Z2876 120)⟩,⟨Z3881,Z7691,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4414,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1287 93),(R Z5342 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2234,(R Z5861 u60 60),Z2234,Z2234⟩,⟨Z3096,Z7139,Z3096,Z3096⟩⟩,⟨⟨(R u78 Z282 78),(R (R Z4647 u39 39) u103 103),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1475 29),Z5475,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2501 49),Z6352,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3430,(R Z7489 u24 24),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z548 76),(R (R (R Z4841 u39 39) u72 72) u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1749,Z5611,Z1749,Z1749⟩,⟨(R u120 Z2666 120),(R Z6636 u108 108),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3725,Z7578,Z3725,Z3725⟩⟩,⟨⟨Z1003,(R Z5229 u79 79),Z1003,Z1003⟩,⟨Z1924,(R (R (R Z5725 u39 39) u96 96) u103 103),Z1924,Z1924⟩,⟨(R u120 Z2892 120),Z6951,(R u120 Z2892 120),(R u120 Z2892 120)⟩,⟨(R (R Z4032 u72 72) u112 112),(R Z7758 u64 64),(R (R Z4032 u72 72) u112 112),(R (R Z4032 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4501 u60 60),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1350,(R Z5376 u84 84),Z1350,Z1350⟩,⟨(R u45 Z2301 45),Z6024,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3211,Z7209,Z3211,Z3211⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4770 u72 72) u79 79),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1501 29),(R Z5506 u60 60),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2523 49),Z6428,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3512,(R Z7506 u24 24),Z3512,Z3512⟩⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z4865 u60 60) u72 72),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1799,Z5637,Z1799,Z1799⟩,⟨(R u120 Z2763 120),Z6793,(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3773,Z7600,Z3773,Z3773⟩⟩,⟨⟨Z1102,(R (R (R Z5250 u39 39) u79 79) u103 103),Z1102,Z1102⟩,⟨Z1962,Z5755,Z1962,Z1962⟩,⟨(R u122 Z2986 122),Z7040,(R u122 Z2986 122),(R u122 Z2986 122)⟩,⟨(R Z4218 u79 79),(R Z7848 u64 64),(R Z4218 u79 79),(R Z4218 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4556,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1394,(R (R Z5403 u84 84) u112 112),Z1394,Z1394⟩,⟨(R u45 Z2330 45),Z6115,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3317,Z7310,Z3317,Z3317⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R (R Z4794 u72 72) u84 84) u112 112),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u29 Z1557 29),(R (R Z5543 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2576 49),Z6500,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3585,Z7531,Z3585,Z3585⟩⟩,⟨⟨Z894,(R Z4887 u72 72),Z894,Z894⟩,⟨Z1827,(R (R Z5672 u39 39) u103 103),Z1827,Z1827⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z6828 u24 24) u64 64),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,⟨Z3830,(R (R Z7636 u24 24) u108 108),Z3830,Z3830⟩⟩,⟨⟨Z1144,(R Z5275 u79 79),Z1144,Z1144⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R (R Z5791 u39 39) u103 103) u112 112),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z3016,Z7085,Z3016,Z3016⟩,(R Z4262 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4278 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1167,(R (R Z5280 u79 79) u112 112),Z1167,Z1167⟩,⟨(R u109 Z2110 109),(R Z5799 u60 60),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3029,Z7091,Z3029,Z3029⟩⟩,⟨⟨Z141,Z4565,Z141,Z141⟩,⟨Z1403,(R (R Z5416 u60 60) u84 84),Z1403,Z1403⟩,⟨(R u45 Z2337 45),Z6148,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3324,Z7315,Z3324,Z3324⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z4803 u72 72),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u29 Z1568 29),(R Z5556 u60 60),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2587 49),Z6520,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3613,Z7537,Z3613,Z3613⟩⟩,⟨⟨Z926,(R (R Z4897 u72 72) u112 112),Z926,Z926⟩,⟨Z1832,Z5679,Z1832,Z1832⟩,⟨(R u120 Z2822 120),(R Z6838 u64 64),(R u120 Z2822 120),(R u120 Z2822 120)⟩,⟨Z3861,(R Z7652 u24 24),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4347,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1196,(R (R Z5305 u79 79) u112 112),Z1196,Z1196⟩,⟨Z2189,(R (R Z5827 u39 39) u103 103),Z2189,Z2189⟩,⟨Z3050,(R Z7110 u24 24),Z3050,Z3050⟩⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4630 u39 39) u103 103) u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u76 Z1442 76),Z5452,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2446,Z6240,Z2446,Z2446⟩,⟨Z3375,(R Z7335 u24 24),Z3375,Z3375⟩⟩,⟨⟨Z525,(R Z4826 u72 72),Z525,Z525⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5586,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2644,Z6584,Z2644,Z2644⟩,⟨Z3649,Z7557,Z3649,Z3649⟩⟩,⟨⟨(R Z983 u84 84),(R Z5215 u79 79),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1863,(R Z5710 u96 96),Z1863,Z1863⟩,⟨(R u120 Z2881 120),Z6876,(R u120 Z2881 120),(R u120 Z2881 120)⟩,⟨(R (R Z3982 u72 72) u79 79),(R Z7722 u64 64),(R (R Z3982 u72 72) u79 79),(R (R Z3982 u72 72) u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4432,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1307,(R Z5357 u84 84),Z1307,Z1307⟩,⟨(R Z2239 u108 108),Z5976,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7157 u64 64) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z300,(R Z4656 u112 112),Z300,Z300⟩,⟨(R u93 Z1485 93),(R (R Z5481 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2509 113),Z6372,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3465,(R Z7494 u108 108),Z3465,Z3465⟩⟩,⟨⟨(R u76 Z594 76),(R Z4848 u72 72),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1759,(R Z5620 u112 112),Z1759,Z1759⟩,⟨(R u113 Z2708 113),Z6656,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3735,(R Z7587 u64 64),Z3735,Z3735⟩⟩,⟨⟨Z1042,(R Z5235 u79 79),Z1042,Z1042⟩,⟨Z1940,(R (R (R Z5731 u39 39) u96 96) u103 103),Z1940,Z1940⟩,⟨(R u113 Z2933 113),(R Z6971 u24 24),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨(R Z4046 u72 72),(R Z7776 u108 108),(R Z4046 u72 72),(R Z4046 u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4519 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1366,(R (R (R Z5382 u39 39) u84 84) u103 103),Z1366,Z1366⟩,⟨(R u109 Z2314 109),(R Z6056 u24 24),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3256,Z7218,Z3256,Z3256⟩⟩,⟨⟨Z360,(R (R (R (R Z4776 u39 39) u72 72) u79 79) u103 103),Z360,Z360⟩,⟨(R u29 Z1509 29),Z5520,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2532 49),(R Z6452 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3536,Z7514,Z3536,Z3536⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4873 u60 60) u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1815,(R Z5653 u96 96),Z1815,Z1815⟩,⟨(R u120 Z2772 120),Z6800,(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3797,Z7607,Z3797,Z3797⟩⟩,⟨⟨(R Z1121 u24 24),(R Z5257 u79 79),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1971,(R (R Z5766 u39 39) u103 103),Z1971,Z1971⟩,⟨(R u122 Z2991 122),(R Z7056 u24 24),(R u122 Z2991 122),(R u122 Z2991 122)⟩,(R Z4231 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4289 u84 84),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1175,(R (R (R Z5285 u39 39) u79 79) u103 103),Z1175,Z1175⟩,⟨(R u109 Z2122 109),(R Z5809 u112 112),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3033,Z7097,Z3033,Z3033⟩⟩,⟨⟨(R Z162 u12 12),Z4587,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1408,Z5424,Z1408,Z1408⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6184,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3328,(R Z7320 u24 24),Z3328,Z3328⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4808 u72 72) u112 112),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u93 Z1594 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2591 49),Z6540,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3618,Z7541,Z3618,Z3618⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z5193 u79 79) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1836,(R (R (R Z5684 u39 39) u60 60) u103 103),Z1836,Z1836⟩,⟨(R u120 Z2867 120),Z6842,(R u120 Z2867 120),(R u120 Z2867 120)⟩,⟨Z3874,(R Z7656 u24 24),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z35,(R Z4377 u96 96),Z35,Z35⟩,⟨Z1200,(R Z5312 u79 79),Z1200,Z1200⟩,⟨Z2205,(R (R (R Z5835 u39 39) u60 60) u103 103),Z2205,Z2205⟩,⟨(R u122 Z3082 122),(R (R Z7117 u24 24) u64 64),(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z4639 u39 39) u60 60) u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1461 u84 84) u96 96),(R (R Z5461 u60 60) u96 96),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6256,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3399,(R Z7339 u24 24),Z3399,Z3399⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4833 u72 72) u112 112),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1712,(R Z5593 u112 112),Z1712,Z1712⟩,⟨(R Z2652 u60 60),(R Z6604 u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩,⟨Z3675,(R Z7569 u24 24),Z3675,Z3675⟩⟩,⟨⟨Z988,(R Z5220 u79 79),Z988,Z988⟩,⟨(R Z1868 u108 108),(R Z5716 u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u120 Z2885 120),Z6918,(R u120 Z2885 120),(R u120 Z2885 120)⟩,⟨(R Z3998 u72 72),Z7735,(R Z3998 u72 72),(R Z3998 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4469 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1330 u58 58),(R (R Z5363 u84 84) u96 96),(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2247,Z5992,Z2247,Z2247⟩,⟨(R (R Z3179 u58 58) u64 64),Z7202,(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨Z308,(R Z4675 u112 112),Z308,Z308⟩,⟨(R u93 Z1490 93),(R (R Z5487 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2513 113),(R Z6400 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3495,Z7499,Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4852 u72 72) u96 96),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1763,(R (R Z5625 u39 39) u103 103),Z1763,Z1763⟩,⟨Z2734,Z6676,Z2734,Z2734⟩,⟨Z3759,Z7591,Z3759,Z3759⟩⟩,⟨⟨(R u93 Z1070 93),(R (R Z5242 u79 79) u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1947,(R (R Z5740 u60 60) u96 96),Z1947,Z1947⟩,⟨(R u122 Z2975 122),Z6984,(R u122 Z2975 122),(R u122 Z2975 122)⟩,⟨(R Z4204 u79 79),(R (R Z7802 u64 64) u108 108),(R Z4204 u79 79),(R Z4204 u79 79)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4534 u96 96) u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1374,(R Z5389 u84 84),Z1374,Z1374⟩,⟨(R u109 Z2319 109),Z6072,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3261,(R Z7227 u24 24),Z3261,Z3261⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4782 u72 72) u79 79),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5533 u96 96),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u122 (R u113 Z2553 113) 122),(R (R Z6468 u24 24) u108 108),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩,⟨Z3566,Z7520,Z3566,Z3566⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4877 u39 39) u72 72) u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1820,(R (R Z5658 u96 96) u112 112),Z1820,Z1820⟩,⟨(R u120 Z2776 120),(R Z6811 u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3813,(R Z7612 u108 108),Z3813,Z3813⟩⟩,⟨⟨Z1133,(R (R Z5262 u79 79) u96 96),Z1133,Z1133⟩,⟨Z1975,Z5777,Z1975,Z1975⟩,⟨(R u122 Z2996 122),(R Z7061 u108 108),(R u122 Z2996 122),(R u122 Z2996 122)⟩,(R Z4246 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4302 u60 60) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1181,(R (R (R Z5290 u39 39) u79 79) u103 103),Z1181,Z1181⟩,⟨(R Z2157 u58 58),Z5816,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3038,Z7101,Z3038,Z3038⟩⟩,⟨⟨(R Z166 u12 12),Z4599,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1412,(R (R Z5435 u39 39) u103 103),Z1412,Z1412⟩,⟨(R u45 Z2385 45),Z6200,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3341,Z7326,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z499 76),(R Z4814 u72 72),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5569 u60 60),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2605 113),Z6548,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3633,(R Z7546 u108 108),Z3633,Z3633⟩⟩,⟨⟨Z936,(R (R (R Z5203 u79 79) u84 84) u112 112),Z936,Z936⟩,⟨Z1847,Z5691,Z1847,Z1847⟩,⟨(R u120 Z2873 120),Z6850,(R u120 Z2873 120),(R u120 Z2873 120)⟩,⟨Z3878,(R (R Z7677 u24 24) u64 64),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4402 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1278,(R (R Z5324 u60 60) u84 84),Z1278,Z1278⟩,⟨Z2231,(R Z5850 u60 60),Z2231,Z2231⟩,⟨(R u122 Z3089 122),Z7128,(R u122 Z3089 122),(R u122 Z3089 122)⟩⟩,⟨⟨Z270,(R (R Z4643 u39 39) u103 103),Z270,Z270⟩,⟨(R u29 Z1472 29),(R Z5468 u112 112),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2492 49),Z6280,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3418,(R Z7376 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4838 u72 72) u96 96),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1734,(R (R (R Z5600 u39 39) u96 96) u103 103),Z1734,Z1734⟩,⟨(R u120 Z2660 120),Z6624,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3710,(R Z7574 u24 24),Z3710,Z3710⟩⟩,⟨⟨Z997,(R Z5226 u79 79),Z997,Z997⟩,⟨(R u109 Z1905 109),(R (R Z5722 u60 60) u96 96),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u120 Z2889 120),Z6948,(R u120 Z2889 120),(R u120 Z2889 120)⟩,⟨(R Z4016 u72 72),(R Z7747 u64 64),(R Z4016 u72 72),(R Z4016 u72 72)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4488,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1344,(R Z5373 u84 84),Z1344,Z1344⟩,⟨(R (R Z2268 u12 12) u60 60),Z6008,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u122 Z3195 122),Z7206,(R u122 Z3195 122),(R u122 Z3195 122)⟩⟩,⟨⟨(R Z325 u39 39),Z4730,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1497 93),(R Z5496 u60 60),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2519 113),Z6416,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3503,(R Z7503 u24 24),Z3503,Z3503⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4858 u72 72) u96 96),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R Z1788 u39 39),(R (R Z5631 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2754,(R Z6712 u64 64),Z2754,Z2754⟩,⟨Z3764,Z7597,Z3764,Z3764⟩⟩,⟨⟨(R u93 Z1083 93),(R (R Z5247 u79 79) u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1957,(R Z5752 u96 96),Z1957,Z1957⟩,⟨(R u122 Z2983 122),Z7029,(R u122 Z2983 122),(R u122 Z2983 122)⟩,⟨(R (R Z4211 u79 79) u96 96),(R Z7825 u108 108),(R (R Z4211 u79 79) u96 96),(R (R Z4211 u79 79) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4552 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1383,(R (R (R Z5395 u39 39) u84 84) u103 103),Z1383,Z1383⟩,⟨(R u109 Z2325 109),Z6096,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u120 Z3295 120),Z7307,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨Z459,(R (R Z4789 u72 72) u84 84),Z459,Z459⟩,⟨(R u29 Z1554 29),(R Z5540 u96 96),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u122 (R u113 Z2557 113) 122),(R Z6488 u24 24),(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩,⟨Z3575,(R Z7524 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4882 u39 39) u72 72) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1824,(R (R Z5664 u39 39) u103 103),Z1824,Z1824⟩,⟨Z2787,(R Z6821 u24 24),Z2787,Z2787⟩,⟨Z3821,Z7625,Z3821,Z3821⟩⟩,⟨⟨Z1140,(R (R (R Z5269 u39 39) u79 79) u103 103),Z1140,Z1140⟩,⟨Z2043,Z5788,Z2043,Z2043⟩,⟨Z3011,Z7082,Z3011,Z3011⟩,(R Z4252 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4312 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1187,(R Z5296 u79 79),Z1187,Z1187⟩,⟨(R u122 Z2179 122),(R (R Z5822 u39 39) u103 103),(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3046,(R Z7106 u64 64),Z3046,Z3046⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4618,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1418,Z5444,Z1418,Z1418⟩,⟨(R u45 Z2398 45),Z6216,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3355,(R Z7331 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4821 u72 72) u112 112),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5578 u60 60) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2615 113),(R Z6568 u64 64),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3642,(R (R Z7551 u64 64) u108 108),Z3642,Z3642⟩⟩,⟨⟨Z960,(R Z5210 u79 79),Z960,Z960⟩,⟨Z1854,(R Z5705 u60 60),Z1854,Z1854⟩,⟨(R u120 Z2877 120),(R Z6862 u64 64),(R u120 Z2877 120),(R u120 Z2877 120)⟩,⟨Z3882,(R Z7696 u64 64),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4418,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1292 93),(R (R Z5347 u84 84) u112 112),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2235,(R (R Z5867 u60 60) u112 112),Z2235,Z2235⟩,⟨(R Z3103 u108 108),Z7140,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4648 u39 39) u103 103),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u29 Z1476 29),(R Z5476 u112 112),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2505 49),(R Z6356 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3460,Z7490,Z3460,Z3460⟩⟩,⟨⟨Z554,(R Z4842 u72 72),Z554,Z554⟩,⟨Z1750,(R Z5612 u112 112),Z1750,Z1750⟩,⟨(R u120 Z2671 120),(R Z6640 u108 108),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3726,Z7579,Z3726,Z3726⟩⟩,⟨⟨Z1004,(R (R Z5230 u79 79) u112 112),Z1004,Z1004⟩,⟨Z1925,(R (R (R Z5726 u39 39) u96 96) u103 103),Z1925,Z1925⟩,⟨Z2893,(R Z6952 u108 108),Z2893,Z2893⟩,⟨(R (R Z4037 u60 60) u72 72),Z7761,(R (R Z4037 u60 60) u72 72),(R (R Z4037 u60 60) u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4505,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u122 Z1353 122),(R (R Z5377 u84 84) u112 112),(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u45 Z2303 45),(R Z6028 u64 64),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3234 u64 64),Z7213,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R (R Z4771 u72 72) u79 79),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1502 29),Z5508,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2525 49),Z6432,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3519,(R Z7507 u24 24),Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R Z4866 u72 72),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1800,(R (R Z5644 u60 60) u112 112),Z1800,Z1800⟩,⟨(R u120 Z2764 120),(R Z6794 u24 24),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3774,Z7601,Z3774,Z3774⟩⟩,⟨⟨Z1114,(R Z5251 u79 79),Z1114,Z1114⟩,⟨Z1963,(R Z5758 u60 60),Z1963,Z1963⟩,⟨(R u122 Z2987 122),(R Z7041 u24 24),(R u122 Z2987 122),(R u122 Z2987 122)⟩,(R (R (R Z4222 u39 39) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4559 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1395,(R (R Z5405 u60 60) u84 84),Z1395,Z1395⟩,⟨(R u45 Z2331 45),Z6120,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3318,Z7311,Z3318,Z3318⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R (R Z4796 u60 60) u72 72) u84 84),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1564 29),(R (R Z5551 u39 39) u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2577 49),Z6504,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3586,(R Z7532 u108 108),Z3586,Z3586⟩⟩,⟨⟨Z900,(R Z4888 u72 72),Z900,Z900⟩,⟨Z1828,Z5673,Z1828,Z1828⟩,⟨(R u120 Z2815 120),Z6829,(R u120 Z2815 120),(R u120 Z2815 120)⟩,⟨Z3854,(R Z7637 u24 24),Z3854,Z3854⟩⟩,⟨⟨Z1145,(R Z5276 u79 79),Z1145,Z1145⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R (R Z5793 u39 39) u60 60) u103 103),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z3018,Z7086,Z3018,Z3018⟩,(R Z4266 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4280 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1169 u24 24),(R (R Z5282 u60 60) u79 79),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u109 Z2115 109),Z5800,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3030,Z7093,Z3030,Z3030⟩⟩,⟨⟨Z147,Z4566,Z147,Z147⟩,⟨Z1404,(R Z5417 u84 84),Z1404,Z1404⟩,⟨(R u109 Z2360 109),Z6152,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3325,Z7316,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z488 76),(R Z4804 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u29 Z1569 29),Z5557,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2588 49),Z6528,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3614,(R Z7538 u64 64),Z3614,Z3614⟩⟩,⟨⟨Z927,(R (R Z4901 u60 60) u72 72),Z927,Z927⟩,⟨Z1833,(R (R Z5680 u39 39) u103 103),Z1833,Z1833⟩,⟨Z2828,Z6839,Z2828,Z2828⟩,⟨Z3866,(R (R Z7653 u24 24) u108 108),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4358 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1197,(R (R Z5306 u79 79) u112 112),Z1197,Z1197⟩,⟨Z2197,(R (R (R (R Z5829 u39 39) u60 60) u103 103) u112 112),Z2197,Z2197⟩,⟨Z3051,(R (R Z7111 u24 24) u108 108),Z3051,Z3051⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4631 u39 39) u103 103) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1443,(R (R (R Z5456 u39 39) u96 96) u103 103),Z1443,Z1443⟩,⟨(R Z2457 u16 16),Z6244,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3382,(R (R Z7336 u24 24) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z530,(R (R Z4827 u72 72) u96 96),Z530,Z530⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5587 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6588,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3651,Z7559,Z3651,Z3651⟩⟩,⟨⟨(R Z984 u84 84),(R Z5216 u79 79),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1865 u108 108),(R (R Z5712 u96 96) u112 112),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2882 120),Z6887,(R u120 Z2882 120),(R u120 Z2882 120)⟩,⟨(R (R Z3983 u72 72) u79 79),Z7725,(R (R Z3983 u72 72) u79 79),(R (R Z3983 u72 72) u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4434,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1321,(R (R Z5358 u84 84) u112 112),Z1321,Z1321⟩,⟨(R Z2240 u108 108),Z5980,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7165,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z302,(R Z4663 u60 60),Z302,Z302⟩,⟨(R u93 Z1486 93),(R (R (R Z5483 u39 39) u103 103) u112 112),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2510 113),(R Z6376 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3467,Z7495,Z3467,Z3467⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4849 u72 72) u96 96),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1760,(R Z5622 u60 60),Z1760,Z1760⟩,⟨(R u113 Z2713 113),Z6660,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3741,Z7588,Z3741,Z3741⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5236 u79 79) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1943,(R (R Z5735 u60 60) u96 96),Z1943,Z1943⟩,⟨(R u113 Z2934 113),(R Z6974 u24 24),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨(R (R Z4190 u79 79) u84 84),(R (R Z7781 u64 64) u108 108),(R (R Z4190 u79 79) u84 84),(R (R Z4190 u79 79) u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z4522 u39 39) u96 96) u103 103),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1368,(R Z5383 u84 84),Z1368,Z1368⟩,⟨(R u109 Z2315 109),Z6060,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3258,Z7219,Z3258,Z3258⟩⟩,⟨⟨Z366,(R (R Z4777 u72 72) u79 79),Z366,Z366⟩,⟨(R u93 Z1531 93),Z5523,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u122 (R u113 Z2550 113) 122),(R Z6456 u24 24),(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩,⟨Z3540,(R Z7515 u108 108),Z3540,Z3540⟩⟩,⟨⟨Z830,(R Z4874 u72 72),Z830,Z830⟩,⟨(R Z1817 u103 103),(R Z5654 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2773 120),(R Z6805 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3799,Z7608,Z3799,Z3799⟩⟩,⟨⟨Z1122,(R (R Z5259 u79 79) u96 96),Z1122,Z1122⟩,⟨Z1972,(R (R Z5767 u39 39) u103 103),Z1972,Z1972⟩,⟨(R u122 Z2993 122),Z7058,(R u122 Z2993 122),(R u122 Z2993 122)⟩,(R (R Z4234 u79 79) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4292 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1177,(R (R (R Z5286 u39 39) u79 79) u103 103),Z1177,Z1177⟩,⟨Z2136,(R Z5810 u112 112),Z2136,Z2136⟩,⟨Z3034,Z7098,Z3034,Z3034⟩⟩,⟨⟨(R Z163 u12 12),(R (R Z4591 u39 39) u103 103),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1409,Z5425,Z1409,Z1409⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z6188 u24 24),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3331,Z7322,Z3331,Z3331⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R (R Z4810 u60 60) u72 72),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R (R Z5561 u39 39) u103 103) u112 112),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2602 113),(R Z6541 u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3619,Z7542,Z3619,Z3619⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z5196 u79 79) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1837,(R (R Z5685 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u120 Z2868 120),(R Z6847 u64 64),(R u120 Z2868 120),(R u120 Z2868 120)⟩,⟨Z3875,(R Z7658 u24 24),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4378 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u120 Z1231 120),(R Z5314 u84 84),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2209,(R (R (R Z5836 u39 39) u60 60) u103 103),Z2209,Z2209⟩,⟨Z3083,Z7119,Z3083,Z3083⟩⟩,⟨⟨(R Z244 u77 77),(R (R (R Z4640 u39 39) u60 60) u103 103),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u29 Z1468 29),(R Z5462 u96 96),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6260,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3412,(R Z7341 u24 24),Z3412,Z3412⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z4835 u60 60) u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1723,(R Z5595 u60 60),Z1723,Z1723⟩,⟨(R (R Z2653 u56 56) u60 60),Z6608,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,⟨Z3689,(R Z7570 u24 24),Z3689,Z3689⟩⟩,⟨⟨Z991,(R Z5221 u79 79),Z991,Z991⟩,⟨(R Z1869 u108 108),(R (R (R Z5717 u39 39) u96 96) u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u120 Z2886 120),(R Z6920 u24 24),(R u120 Z2886 120),(R u120 Z2886 120)⟩,⟨(R (R Z4005 u72 72) u96 96),(R Z7740 u64 64),(R (R Z4005 u72 72) u96 96),(R (R Z4005 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4470 u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1335,(R (R Z5366 u84 84) u96 96),Z1335,Z1335⟩,⟨Z2253,Z5996,Z2253,Z2253⟩,⟨(R (R Z3180 u58 58) u64 64),(R Z7203 u24 24),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨Z314,(R Z4702 u112 112),Z314,Z314⟩,⟨(R u93 Z1492 93),(R Z5491 u60 60),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2514 113),(R Z6404 u24 24),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3496,(R Z7500 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R (R (R Z4854 u72 72) u96 96) u112 112),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1765,(R (R (R Z5627 u39 39) u103 103) u112 112),Z1765,Z1765⟩,⟨Z2742,Z6684,Z2742,Z2742⟩,⟨Z3761,Z7592,Z3761,Z3761⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5244 u60 60) u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1948,(R Z5741 u96 96),Z1948,Z1948⟩,⟨(R u122 Z2976 122),(R Z6991 u64 64),(R u122 Z2976 122),(R u122 Z2976 122)⟩,⟨(R Z4206 u79 79),(R Z7807 u64 64),(R Z4206 u79 79),(R Z4206 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4542 u60 60) u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1376,(R (R (R Z5390 u39 39) u84 84) u103 103),Z1376,Z1376⟩,⟨(R u109 Z2320 109),(R Z6076 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3263,(R Z7229 u24 24),Z3263,Z3263⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4783 u72 72) u79 79),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1535 93),(R (R (R Z5534 u39 39) u96 96) u103 103),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2554 113),(R Z6472 u24 24),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3570,(R Z7521 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R Z4878 u39 39) u72 72) u103 103) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1821,(R (R Z5660 u60 60) u96 96),Z1821,Z1821⟩,⟨Z2779,Z6812,Z2779,Z2779⟩,⟨Z3814,(R Z7614 u108 108),Z3814,Z3814⟩⟩,⟨⟨Z1134,(R (R (R Z5265 u60 60) u79 79) u96 96),Z1134,Z1134⟩,⟨Z1976,(R Z5782 u112 112),Z1976,Z1976⟩,⟨(R u122 Z2997 122),Z7062,(R u122 Z2997 122),(R u122 Z2997 122)⟩,(R Z4247 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4304 u60 60) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1182,(R (R (R Z5291 u39 39) u79 79) u103 103),Z1182,Z1182⟩,⟨(R Z2159 u58 58),(R (R (R Z5818 u39 39) u103 103) u112 112),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3042,Z7102,Z3042,Z3042⟩⟩,⟨⟨(R Z167 u12 12),(R Z4603 u112 112),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1413,Z5437,Z1413,Z1413⟩,⟨(R u45 Z2386 45),Z6204,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3351,Z7327,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4815 u72 72) u96 96),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5570,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2612 113),Z6552,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3635,(R Z7547 u108 108),Z3635,Z3635⟩⟩,⟨⟨Z941,(R (R (R Z5205 u60 60) u79 79) u84 84),Z941,Z941⟩,⟨Z1848,(R Z5693 u112 112),Z1848,Z1848⟩,⟨(R u120 Z2874 120),(R Z6855 u64 64),(R u120 Z2874 120),(R u120 Z2874 120)⟩,⟨Z3879,(R Z7680 u24 24),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4404 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1281 93),(R Z5326 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2232,(R Z5851 u60 60),Z2232,Z2232⟩,⟨(R u122 Z3091 122),Z7137,(R u122 Z3091 122),(R u122 Z3091 122)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4644 u39 39) u103 103),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u29 Z1473 29),Z5471,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2493 49),Z6288,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3422,(R (R Z7382 u64 64) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z546 76),(R Z4839 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1735,(R Z5601 u96 96),Z1735,Z1735⟩,⟨Z2662,(R Z6628 u64 64),Z2662,Z2662⟩,⟨Z3712,(R Z7576 u24 24),Z3712,Z3712⟩⟩,⟨⟨Z998,(R (R (R Z5227 u39 39) u79 79) u103 103),Z998,Z998⟩,⟨(R u109 Z1906 109),(R Z5723 u96 96),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2890 120),Z6949,(R u120 Z2890 120),(R u120 Z2890 120)⟩,⟨(R (R (R Z4018 u39 39) u72 72) u103 103),(R Z7748 u108 108),(R (R (R Z4018 u39 39) u72 72) u103 103),(R (R (R Z4018 u39 39) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨Z87,Z4492,Z87,Z87⟩,⟨(R u122 Z1346 122),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u122 Z1346 122),(R u122 Z1346 122)⟩,⟨(R u45 Z2297 45),Z6012,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u122 Z3197 122),Z7207,(R u122 Z3197 122),(R u122 Z3197 122)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R (R (R Z4768 u72 72) u79 79) u84 84),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5498,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2521 113),Z6420,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3505,(R Z7504 u24 24),Z3505,Z3505⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4860 u39 39) u72 72) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1789,(R Z5635 u60 60),Z1789,Z1789⟩,⟨(R Z2757 u56 56),(R Z6719 u24 24),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3765,(R Z7598 u108 108),Z3765,Z3765⟩⟩,⟨⟨Z1091,(R Z5248 u79 79),Z1091,Z1091⟩,⟨Z1960,(R (R Z5753 u39 39) u103 103),Z1960,Z1960⟩,⟨(R u122 Z2984 122),Z7037,(R u122 Z2984 122),(R u122 Z2984 122)⟩,⟨(R Z4215 u79 79),Z7835,(R Z4215 u79 79),(R Z4215 u79 79)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4553,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1388,(R (R Z5398 u84 84) u112 112),Z1388,Z1388⟩,⟨(R u109 (R Z2328 u77 77) 109),(R Z6100 u64 64),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u120 Z3301 120),(R Z7308 u24 24),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩,⟨⟨Z469,(R (R Z4790 u72 72) u84 84),Z469,Z469⟩,⟨(R u29 Z1555 29),(R Z5541 u96 96),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2558 113),(R (R Z6492 u24 24) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3581,Z7525,Z3581,Z3581⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4884 u72 72) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1825,Z5666,Z1825,Z1825⟩,⟨Z2802,(R (R Z6822 u24 24) u108 108),Z2802,Z2802⟩,⟨Z3823,(R Z7633 u24 24),Z3823,Z3823⟩⟩,⟨⟨Z1142,(R (R Z5272 u79 79) u112 112),Z1142,Z1142⟩,⟨Z2045,(R (R Z5789 u39 39) u103 103),Z2045,Z2045⟩,⟨Z3012,(R Z7083 u24 24),Z3012,Z3012⟩,(R Z4254 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1191,(R Z5297 u79 79),Z1191,Z1191⟩,⟨Z2180,(R (R (R Z5823 u39 39) u103 103) u112 112),Z2180,Z2180⟩,⟨Z3047,(R Z7107 u24 24),Z3047,Z3047⟩⟩,⟨⟨Z194,Z4619,Z194,Z194⟩,⟨Z1424,Z5445,Z1424,Z1424⟩,⟨(R u109 Z2420 109),Z6220,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3357,(R Z7332 u24 24),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z504 78),(R (R Z4823 u60 60) u72 72),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5579 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2616 113),Z6572,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3644,Z7552,Z3644,Z3644⟩⟩,⟨⟨Z962,(R (R Z5211 u79 79) u96 96),Z962,Z962⟩,⟨Z1856,Z5707,Z1856,Z1856⟩,⟨(R u120 Z2878 120),(R Z6863 u108 108),(R u120 Z2878 120),(R u120 Z2878 120)⟩,⟨Z3885,Z7699,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4420,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1293 93),(R (R Z5352 u84 84) u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2236 u108 108),(R Z5868 u112 112),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7141,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u78 Z291 78),Z4651,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1477 29),(R Z5478 u60 60),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),Z6360,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3462,Z7491,Z3462,Z3462⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z4844 u72 72) u112 112),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1751,(R Z5614 u60 60),Z1751,Z1751⟩,⟨(R Z2678 u84 84),(R Z6648 u108 108),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3729,Z7580,Z3729,Z3729⟩⟩,⟨⟨Z1005,(R (R Z5232 u60 60) u79 79),Z1005,Z1005⟩,⟨Z1930,(R (R (R (R Z5727 u39 39) u96 96) u103 103) u112 112),Z1930,Z1930⟩,⟨(R u122 (R u113 Z2921 113) 122),Z6955,(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩,⟨(R (R Z4038 u60 60) u72 72),(R Z7769 u108 108),(R (R Z4038 u60 60) u72 72),(R (R Z4038 u60 60) u72 72)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4506,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1354,(R (R Z5379 u60 60) u84 84),Z1354,Z1354⟩,⟨(R u45 Z2304 45),Z6036,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z3235 u64 64),(R Z7214 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4772 u72 72) u79 79),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1504 29),(R (R Z5513 u39 39) u103 103),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2526 49),Z6436,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3528,(R (R Z7511 u24 24) u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R (R Z4868 u39 39) u72 72) u103 103),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1811,(R Z5645 u112 112),Z1811,Z1811⟩,⟨Z2768,Z6795,Z2768,Z2768⟩,⟨Z3793,Z7603,Z3793,Z3793⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z5253 u79 79) u112 112),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1967,(R (R Z5762 u39 39) u103 103),Z1967,Z1967⟩,⟨(R u122 Z2988 122),Z7044,(R u122 Z2988 122),(R u122 Z2988 122)⟩,(R (R (R Z4223 u39 39) u79 79) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4560 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1396,(R (R (R Z5409 u60 60) u84 84) u112 112),Z1396,Z1396⟩,⟨(R u45 Z2332 45),(R Z6124 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3319,Z7312,Z3319,Z3319⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z4797 u72 72) u84 84),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u29 Z1565 29),Z5552,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2578 49),(R Z6508 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3589,Z7533,Z3589,Z3589⟩⟩,⟨⟨Z901,(R (R Z4891 u60 60) u72 72),Z901,Z901⟩,⟨Z1829,(R Z5675 u112 112),Z1829,Z1829⟩,⟨(R u120 Z2817 120),Z6830,(R u120 Z2817 120),(R u120 Z2817 120)⟩,⟨Z3855,(R Z7641 u24 24),Z3855,Z3855⟩⟩,⟨⟨Z1146,(R (R (R Z5277 u39 39) u79 79) u103 103),Z1146,Z1146⟩,⟨(R u120 Z2068 120),(R (R Z5794 u39 39) u103 103),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3023 u60 60),Z7087,(R Z3023 u60 60),(R Z3023 u60 60)⟩,(R (R Z4270 u84 84) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27777 ok27777)
