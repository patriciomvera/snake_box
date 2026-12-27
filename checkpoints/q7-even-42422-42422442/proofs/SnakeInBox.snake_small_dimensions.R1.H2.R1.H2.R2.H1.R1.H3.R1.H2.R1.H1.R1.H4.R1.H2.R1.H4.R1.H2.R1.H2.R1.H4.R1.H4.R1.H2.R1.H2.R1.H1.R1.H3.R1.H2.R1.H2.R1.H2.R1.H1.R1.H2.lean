import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s33234 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3473717) (lf 891795195497594902) (lf 155653)) (node (lf 3154436103) (lf 1135014321366990912) (lf 3154436103) (lf 3154436103)) (node (lf 1035945575395639430) (lf 8264925065921484406828) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 9372026969911710318676) (lf 16443547813) (lf 16443547813))) (node (node (lf 10268778631) (lf 3408225) (lf 8707691956389057855526) (lf 10268778631)) (node (lf 1466419) (lf 1144031961552699459) (lf 1466419) (lf 1466419)) (node (lf 130306960629957) (lf 7822338317239982850094) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298240007368016167084) (lf 1048603) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161207443) (lf 10201096216) (lf 7674728341350577111096) (lf 14161207443)) (node (lf 31339772813337) (lf 100065759117336) (lf 31339772813337) (lf 31339772813337)) (node (lf 103366625961301253300994070) (lf 7896071254737473241142) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549845) (lf 6789140484234552836104) (lf 16980549845) (lf 16980549845))) (node (node (lf 1677893641) (lf 1135014320024813612) (lf 1677893641) (lf 1677893641)) (node (lf 4228243487) (lf 95668115193886) (lf 4228243487) (lf 4228243487)) (node (lf 1826911) (lf 112163608428616) (lf 1826911) (lf 1826911)) (node (lf 115457101795695841518534718) (lf 738668412804562958) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1335443) (lf 3375425) (lf 108862657576996) (lf 1335443)) (node (lf 7046750217) (lf 13691543628) (lf 7046750217) (lf 7046750217)) (node (lf 48933166948361) (lf 7896071249239915102252) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 1130531058946473992) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 3482023) (lf 108863999754296) (lf 1155085)) (node (lf 93089501971846011145191444) (lf 1144052856904466556) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1513271053890756684) (lf 9298167915131978907694) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 1080995317913796782) (lf 1130534361507938372) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 117108257235077) (lf 783715955963707422) (lf 1062950675720011832) (lf 117108257235077)) (node (lf 12416622745) (lf 7527172385566955733016) (lf 12416622745) (lf 12416622745)) (node (lf 48934106505241) (lf 123157516910646) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577880279) (lf 114358336749576) (lf 16577880279) (lf 16577880279))) (node (node (lf 828746454143238280) (lf 878307492533633076) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8657575993) (lf 7084369466302363254814) (lf 8657575993) (lf 8657575993)) (node (lf 6510321753) (lf 9298122893429356281928) (lf 6510321753) (lf 6510321753)) (node (lf 3195139) (lf 7674521155976508391444) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 828752499980042276) (lf 13221568645)) (node (lf 1417261) (lf 14228676692) (lf 1417261) (lf 1417261)) (node (lf 1044949476249747652) (lf 131952938975276) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241481) (lf 1130531059751780372) (lf 15638241481) (lf 15638241481))) (node (node (lf 13758734477) (lf 3441021) (lf 13154385988) (lf 13758734477)) (node (lf 9002857885867424759956) (lf 7084324427007554584600) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14295916691) (lf 8265006135112823734324) (lf 14295916691) (lf 14295916691)) (node (lf 13577380161132188991568) (lf 138004682096728) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 84023517546404981246148614) (lf 954870333990141982) (lf 8707908145663846449220) (lf 84023517546404981246148614)) (node (lf 1564851) (lf 131951596797976) (lf 1564851) (lf 1564851)) (node (lf 680011) (lf 8265042170506912530496) (lf 680011) (lf 680011)) (node (lf 16577896633) (lf 8560172030501967134728) (lf 16577896633) (lf 16577896633))) (node (node (lf 122056462221454) (lf 1144013269854871604) (lf 122056462221454) (lf 122056462221454)) (node (lf 1613893) (lf 9371810767442782191646) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 9298113888429124780108) (lf 1925349) (lf 1925349)) (node (lf 3162383) (lf 9933160468) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764917767) (lf 3408215) (lf 9076870031144286797860) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 17047249022) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 9371756733043346669614) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091627) (lf 137999850078246) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14026924173) (lf 774702703288090648) (lf 15838576728) (lf 14026924173)) (node (lf 105015777091751) (lf 8855220865286147522584) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704470319301) (lf 131953475846196) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 6789032397843495747592) (lf 16577880243) (lf 16577880243))) (node (node (lf 118209782145159) (lf 878307491996762156) (lf 1044949469739286608) (lf 118209782145159)) (node (lf 1581245) (lf 6420241643651337650206) (lf 1581245) (lf 1581245)) (node (lf 6510321749) (lf 139650862661696) (lf 6510321749) (lf 6510321749)) (node (lf 70926889558125) (lf 8707908112678497615880) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1351717) (lf 900825483422752832) (lf 1351717) (lf 1351717)) (node (lf 8412634141899923931268) (lf 7896161313535881281566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 131955757547606) (lf 7315726437) (lf 7315726437)) (node (lf 3162407) (lf 107762206408726) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3408183) (lf 8560226081394077073430) (lf 1106053)) (node (lf 127005338427527) (lf 918844280247222339) (lf 127005338427527) (lf 127005338427527)) (node (lf 57729259987013) (lf 98967589650476) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 9372081014206750490710) (lf 7986815079) (lf 7986815079))) (node (node (lf 13490004101) (lf 3539297) (lf 9002902911963730853926) (lf 13490004101)) (node (lf 16308936883) (lf 1135030259721961539) (lf 16308936883) (lf 16308936883)) (node (lf 8707800064226900869260) (lf 116559910174766) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9298240007367613317292) (lf 138001058037816) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 46732801122309) (lf 963853888912908312) (lf 7674737348549831868472) (lf 46732801122309)) (node (lf 4362543157) (lf 8855256894083166552088) (lf 4362543157) (lf 4362543157)) (node (lf 135804116066455) (lf 109963377180726) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443416757) (lf 9002749773083725561864) (lf 16443416757) (lf 16443416757))) (node (node (lf 48932092846101) (lf 864786796906020910) (lf 48932092846101) (lf 48932092846101)) (node (lf 12953575599) (lf 8855220868584682405918) (lf 12953575599) (lf 12953575599)) (node (lf 8523604055) (lf 116561655005256) (lf 8523604055) (lf 8523604055)) (node (lf 1148555359906676926) (lf 9530179598) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1409359877) (lf 3522881) (lf 129753378816036) (lf 1409359877)) (node (lf 7046897673) (lf 954875284275494988) (lf 7046897673) (lf 7046897673)) (node (lf 57729796874249) (lf 109962706092076) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 16845471756) (lf 16577781959) (lf 16577781959))) (node (node (lf 11610988683) (lf 3342709) (lf 129754720993336) (lf 11610988683)) (node (lf 101716973740197) (lf 6715326495137909162008) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178579145) (lf 9372080992216517935150) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 1130517868967493702) (lf 1974385) (lf 1974385))) (node (node (lf 14295670933) (lf 819741998096760862) (lf 8560181070686570725444) (lf 14295670933)) (node (lf 499755) (lf 8855337958876459368472) (lf 499755) (lf 499755)) (node (lf 53332287234073) (lf 7896161326730020814902) (lf 53332287234073) (lf 53332287234073)) (node (lf 17114783927) (lf 130851011411976) (lf 17114783927) (lf 17114783927))) (node (node (lf 221203) (lf 918841538447507508) (lf 221203) (lf 221203)) (node (lf 106115624304824) (lf 7896026205547059920926) (lf 106115624304824) (lf 106115624304824)) (node (lf 106390194929471084095537232) (lf 9298239987019668127816) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3318163) (lf 738671708655091732) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 3457357) (lf 9002893903664964468772) (lf 11074183301)) (node (lf 11068532857727317475340) (lf 15033720928) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1044949476249747592) (lf 8855392013067104190508) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 16845553686) (lf 16040960235) (lf 16040960235))) (node (node (lf 1215997189164187654) (lf 3359103) (lf 129755660517446) (lf 1215997189164187654)) (node (lf 1499191) (lf 7822194189957278826520) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 7527172400960118521908) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507057856721) (lf 1130533264412213352) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 87421443301511) (lf 1008893184392585246) (lf 936857580050448454) (lf 87421443301511)) (node (lf 2056371) (lf 8855392002071987912728) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 112163071557696) (lf 1827037) (lf 1827037)) (node (lf 135256306679992) (lf 7674737322161552801800) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 4362330137) (lf 900827140072210486) (lf 4362330137) (lf 4362330137)) (node (lf 97926681115943860034904130) (lf 7822338308443889827870) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925351) (lf 8855446073854818779212) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 90170020102166) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3178841) (lf 107763280150566) (lf 11208302727)) (node (lf 11142112669538808283150) (lf 1008922875703066708) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344237589254090412032012) (lf 8264961095818015064110) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639725) (lf 1130537658029604902) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114358739894408) (lf 819744752580083736) (lf 1048664) (lf 114358739894408)) (node (lf 135802102669463) (lf 7379508360984463310872) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 8855392017465150701620) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329300565) (lf 6124985639985762959368) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 7896026202252887867526) (lf 11543273516) (lf 1062963869859545168) (lf 7896026202252887867526)) (node (lf 16980091061) (lf 7527046288075924013086) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 9298113881832055013440) (lf 8389369941) (lf 8389369941)) (node (lf 114852675792889672121417788) (lf 90169349013516) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29140078338053) (lf 12886237248) (lf 29140078338053) (lf 29140078338053)) (node (lf 12027736550504451858498) (lf 9371900839435329765406) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7315693637) (lf 138553498501216) (lf 7315693637) (lf 7315693637)) (node (lf 3375405) (lf 129752439291926) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1071939183277096982) (lf 1597573)) (node (lf 1035923583015338118) (lf 13423370312) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453641) (lf 100067101294636) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 9372081028500401651824) (lf 7449927751) (lf 7449927751))) (node (node (lf 1138699) (lf 3211625) (lf 1098969576328855590) (lf 1138699)) (node (lf 8929043885775664726162) (lf 1144037463741677664) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 138550143057966) (lf 1712209) (lf 1712209)) (node (lf 140203907735787) (lf 891820483057057819) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108257235091) (lf 1134996726496591896) (lf 8707800052675719594040) (lf 117108257235091)) (node (lf 106115288719541) (lf 7527136356769936703512) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108003719927611542) (lf 9371846809433940754486) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023543) (lf 747672310840082440) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846089) (lf 1008901984982138926) (lf 48932092846089) (lf 48932092846089)) (node (lf 12819292319) (lf 7527082316872943042590) (lf 12819292319) (lf 12819292319)) (node (lf 17114603743) (lf 138551887888456) (lf 17114603743) (lf 17114603743)) (node (lf 70927023841345) (lf 7674737325460087685134) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 11006902308) (lf 4630618117)) (node (lf 3154485291) (lf 1080976073842098252) (lf 3154485291) (lf 3154485291)) (node (lf 110514274869385) (lf 9298059827641410191404) (lf 110514274869385) (lf 110514274869385)) (node (lf 1908841) (lf 1130494775464869902) (lf 1908841) (lf 1908841))) (node (node (lf 1155205) (lf 3309943) (lf 12349079608) (lf 1155205)) (node (lf 103916265447573) (lf 7822131139562495524888) (lf 103916265447573) (lf 103916265447573)) (node (lf 132506252353737) (lf 8264961099116549947444) (lf 132506252353737) (lf 132506252353737)) (node (lf 70926084202601) (lf 1130538759688732742) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 30238650343447) (lf 900806791725080606) (lf 8560226106682844512324) (lf 30238650343447)) (node (lf 516139) (lf 7822338305145354944536) (lf 516139) (lf 516139)) (node (lf 12691792317210438467608) (lf 8265105215404137693238) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140204310421719) (lf 828737104132898824) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 14765162636) (lf 963869287243235380) (lf 14765162636) (lf 14765162636)) (node (lf 565315) (lf 9371765731446508404766) (lf 565315) (lf 565315)) (node (lf 123709958095056) (lf 117661435084876) (lf 123709958095056) (lf 123709958095056)) (node (lf 3482023) (lf 91269397528596) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1006706695) (lf 3260753) (lf 891802894763343908) (lf 1006706695)) (node (lf 130303739125925) (lf 16107044931) (lf 130303739125925) (lf 130303739125925)) (node (lf 15772262603) (lf 8855446056262632734764) (lf 15772262603) (lf 15772262603)) (node (lf 16040943787) (lf 11006148635) (lf 16040943787) (lf 16040943787))) (node (node (lf 11745222795) (lf 3473791) (lf 13288603718) (lf 11745222795)) (node (lf 30239992635415) (lf 9297933715856727310360) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610133) (lf 8855337974269622157364) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507124990160) (lf 1130534364192292972) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 118207768879239) (lf 1135014319085289502) (lf 1044943972181147718) (lf 118207768879239)) (node (lf 4362575925) (lf 8855401009271242670104) (lf 4362575925) (lf 4362575925)) (node (lf 1827027) (lf 8855355995265201438784) (lf 1827027) (lf 1827027)) (node (lf 16376463544) (lf 9002902895471056437256) (lf 16376463544) (lf 16376463544))) (node (node (lf 158333969612824) (lf 954863182198366262) (lf 158333969612824) (lf 158333969612824)) (node (lf 97926681115943859833552900) (lf 9298077834343338311710) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 9372026965513663807564) (lf 1990891) (lf 1990891)) (node (lf 3326231) (lf 8560027923010472411158) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13355835527) (lf 3342681) (lf 127554489745446) (lf 13355835527)) (node (lf 131403384971407) (lf 1080980466318344259) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114897932) (lf 105564793733166) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 16845946950) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13959790728) (lf 864774695835664408) (lf 15570305128) (lf 13959790728)) (node (lf 9076653869361651925158) (lf 7896017195049270280216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098995421161226388) (lf 9298167918430513791028) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13724936101521842143284) (lf 666607517547266056) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1677910037) (lf 963864884029186092) (lf 129750962896984) (lf 1677910037)) (node (lf 1564735) (lf 8264916051025648255006) (lf 1564735) (lf 1564735)) (node (lf 16980386013) (lf 9298122889031309770816) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054572732) (lf 108861046964236) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 125906229436549) (lf 954868679756505152) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736550504384708614) (lf 9371909846634584522782) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906709733) (lf 139654889193596) (lf 15906709733) (lf 15906709733)) (node (lf 3506477) (lf 10067378198) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597575) (lf 3473723) (lf 8560036937906308562980) (lf 1597575)) (node (lf 2617548809) (lf 1080973874818842696) (lf 2617548809) (lf 2617548809)) (node (lf 48933703852101) (lf 7379562415175108132908) (lf 48933703852101) (lf 48933703852101)) (node (lf 6912794663) (lf 1130511267736879112) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624254603) (lf 3285391) (lf 9003074048749571244070) (lf 13624254603)) (node (lf 31339638464533) (lf 1144046259834699888) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192777) (lf 8855392014166615818286) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735727) (lf 107758045659163) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10268876933) (lf 1144021517937393688) (lf 1098979471933505592) (lf 10268876933)) (node (lf 12953526455) (lf 8265006119719660945432) (lf 12953526455) (lf 12953526455)) (node (lf 48934106603593) (lf 9298077847537477845046) (lf 48934106603593) (lf 48934106603593)) (node (lf 13798732086116386258998) (lf 747672313524437000) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 101715094446217) (lf 819754099167117364) (lf 101715094446217) (lf 101715094446217)) (node (lf 17114325151) (lf 8264952079822667284510) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 9298113886230101524552) (lf 17114587295) (lf 17114587295)) (node (lf 70926889525345) (lf 8560226076996030562318) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 78582687194285503361908741) (lf 3211591) (lf 8707691955289546227748) (lf 78582687194285503361908741)) (node (lf 15772000427) (lf 1144026463994478659) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035269) (lf 9371864818334892130348) (lf 128107132035269) (lf 128107132035269)) (node (lf 132506789404873) (lf 1130531059349127182) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1679501) (lf 3219847) (lf 127556503011396) (lf 1679501)) (node (lf 103915996881045) (lf 9297870665461944008728) (lf 103915996881045) (lf 103915996881045)) (node (lf 1080987069898653896) (lf 7527136372163099492404) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084186193) (lf 1130537660848177232) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 47832447049751) (lf 10940039198) (lf 1062957271447437380) (lf 47832447049751)) (node (lf 1564861) (lf 9371864807339775852568) (lf 1564861) (lf 1564861)) (node (lf 761931) (lf 9372026953419035902006) (lf 761931) (lf 761931)) (node (lf 140204310323383) (lf 828737106817253384) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1302559) (lf 1080962877555081268) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 7896071241543333707806) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 139651667968076) (lf 942181) (lf 942181)) (node (lf 3260681) (lf 9932832788) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1543626759) (lf 3473749) (lf 90168544133156) (lf 1543626759)) (node (lf 846771849111306380) (lf 16912449603) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 9372080991117006307372) (lf 1679437) (lf 1679437)) (node (lf 68727060930605) (lf 1130504672680280102) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 96217938911371) (lf 734173610880778264) (lf 130855843250256) (lf 96217938911371)) (node (lf 93696104730989123407855638) (lf 7527055291976643887128) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632852) (lf 8265060178308352278580) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577896691) (lf 1130538762775740532) (lf 16577896691) (lf 16577896691))) (node (node (lf 118209782145171) (lf 819749701120606252) (lf 1044943973791891526) (lf 118209782145171)) (node (lf 8389107765) (lf 9371954879332323426328) (lf 8389107765) (lf 8389107765)) (node (lf 2056403) (lf 117660629778496) (lf 2056403) (lf 2056403)) (node (lf 2089211) (lf 1044909887320686600) (lf 2089211) (lf 2089211))) (node (node (lf 1351843) (lf 1135007172595253302) (lf 1351843) (lf 1351843)) (node (lf 117111478853765) (lf 123155906297886) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 131955623329876) (lf 1990819) (lf 1990819)) (node (lf 3211553) (lf 738672810851074070) (lf 3211553) (lf 3211553)))) (node (node (node (lf 7305658333200028598407) (lf 3473755) (lf 11141120038) (lf 7305658333200028598407)) (node (lf 1071952929991475342) (lf 1144030862041055299) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886871693) (lf 9371810776238875213870) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590605) (lf 16846258284) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10134659219) (lf 900827138058944536) (lf 15972958318) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 9371756720948718764056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 7379562420672666271798) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104664576213) (lf 675614716802023432) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 3825410071) (lf 1080958479508570156) (lf 1062977063999078504) (lf 3825410071)) (node (lf 8523358271) (lf 6641611579735509680158) (lf 8523358271) (lf 8523358271)) (node (lf 1810645) (lf 9371954901322555981888) (lf 1810645) (lf 1810645)) (node (lf 70927023792239) (lf 9002839847275296391180) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1026919682161262724) (lf 1008911876090257472) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1035945575462789314) (lf 9372026940224896368670) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443613413) (lf 9371909876321398472788) (lf 16443613413) (lf 16443613413)) (node (lf 3457327) (lf 9002839852772854530070) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90119) (lf 3506485) (lf 8560181045397803286550) (lf 90119)) (node (lf 88859811120685952352403462) (lf 1144019869408149568) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 8855220876281263800364) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 9372081013107238862932) (lf 15369543845) (lf 15369543845))) (node (node (lf 13490004103) (lf 3473761) (lf 9002839861568947552294) (lf 13490004103)) (node (lf 3691421747) (lf 1080987066810892384) (lf 3691421747) (lf 3691421747)) (node (lf 130305886822541) (lf 8265060175009817395246) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855504637150434525356) (lf 2056320) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 945853788350218387) (lf 13087473688) (lf 8707746009480191049784) (lf 945853788350218387)) (node (lf 4362543159) (lf 7822239225953552613400) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151126) (lf 8265006136212335362102) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 738665111585325064) (lf 16980549813) (lf 16980549813))) (node (node (lf 3825410069) (lf 1144008874291871788) (lf 3825410069) (lf 3825410069)) (node (lf 8523341871) (lf 7822203200455068467230) (lf 8523341871) (lf 8523341871)) (node (lf 6510338135) (lf 8265060189303468556360) (lf 6510338135) (lf 6510338135)) (node (lf 1148555360443678942) (lf 101164599672846) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597587) (lf 3408193) (lf 114360215797796) (lf 1597587)) (node (lf 3825508361) (lf 13690830915) (lf 3825508361) (lf 3825508361)) (node (lf 57729259970569) (lf 8265006130714777223212) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 1130534357481406472) (lf 16577847527) (lf 16577847527))) (node (node (lf 42334217674757) (lf 3195253) (lf 114361557975096) (lf 42334217674757)) (node (lf 93091568025198314593337380) (lf 6346391613663047041048) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1513271053890756680) (lf 9371954891426951331886) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1144046262788374702) (lf 1130538759554515012) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 117110136316053) (lf 810737553727979550) (lf 1098979472739041336) (lf 117110136316053)) (node (lf 12953526425) (lf 109961363914776) (lf 12953526425) (lf 12953526425)) (node (lf 53332287332425) (lf 131953610063926) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577880247) (lf 9127526408) (lf 16577880247) (lf 16577880247))) (node (node (lf 101165338640520) (lf 900818886352986164) (lf 101165338640520) (lf 101165338640520)) (node (lf 11806492703664705601592) (lf 7527091324072197799966) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6510288977) (lf 8855446071655795523656) (lf 6510288977) (lf 6510288977)) (node (lf 3219847) (lf 675621313871790100) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3375437) (lf 7305793448880598712356) (lf 10000375941)) (node (lf 24741897609229) (lf 14362632278) (lf 24741897609229) (lf 24741897609229)) (node (lf 936859236700815496) (lf 138550008840236) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175145161) (lf 1130533258775068692) (lf 16175145161) (lf 16175145161))) (node (node (lf 1171471) (lf 3473789) (lf 114362497499206) (lf 1171471)) (node (lf 9002839869819446395028) (lf 7379472332187444281368) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 8855301945472603127860) (lf 16309215443) (lf 16309215443)) (node (lf 132507192107241) (lf 138005084799064) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 87421443301523) (lf 963857187447791646) (lf 1044942874280263748) (lf 87421443301523)) (node (lf 1564843) (lf 138548666662936) (lf 1564843) (lf 1564843)) (node (lf 679963) (lf 8855337980866691924032) (lf 679963) (lf 679963)) (node (lf 16577798329) (lf 8707745983091911983112) (lf 16577798329) (lf 16577798329))) (node (node (lf 122058542669974) (lf 864791194952532022) (lf 122058542669974) (lf 122058542669974)) (node (lf 46734412161093) (lf 109961766567966) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 9371900864724097204300) (lf 1990885) (lf 1990885)) (node (lf 3244303) (lf 828743701202665492) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4765048839) (lf 3424599) (lf 1071946879858491428) (lf 4765048839)) (node (lf 1062952877763625100) (lf 963886879429279828) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162573) (lf 7084369475098456277038) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057873101) (lf 1130531060959739942) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14026924169) (lf 783715955561054232) (lf 15972810840) (lf 14026924169)) (node (lf 105015777091735) (lf 9371729699350954491928) (lf 105015777091735) (lf 105015777091735)) (node (lf 117112149942421) (lf 138550545711156) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 8559919828922833928200) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6715326495144419672198) (lf 900827139401121836) (lf 114357799944272) (lf 6715326495144419672198)) (node (lf 16980123837) (lf 6641602572536254922782) (lf 16980123837) (lf 16980123837)) (node (lf 6510321741) (lf 7896161332227578953792) (lf 6510321741) (lf 6510321741)) (node (lf 114852675792889672658419804) (lf 1044909888931430408) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3557138469) (lf 900827140743299136) (lf 3557138469) (lf 3557138469)) (node (lf 8412670170696942895236) (lf 8265096195010743402526) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 138552827412566) (lf 7852597349) (lf 7852597349)) (node (lf 3326247) (lf 108861718052886) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138821) (lf 3424567) (lf 936831194455736342) (lf 1138821)) (node (lf 127005875298439) (lf 918844288233209928) (lf 127005875298439) (lf 127005875298439)) (node (lf 40136939708425) (lf 8264952087519248678956) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 9298240000213807661152) (lf 7047274567) (lf 7047274567))) (node (node (lf 110511187370117) (lf 3195235) (lf 891803994274971686) (lf 110511187370117)) (node (lf 12282388627) (lf 1135030264486920288) (lf 12282388627) (lf 12282388627)) (node (lf 8707854109071898132620) (lf 117659421818926) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 1130531062167699512) (lf 1957999) (lf 1957999))) (node (node (lf 83418980840614172431630340) (lf 963877532842246168) (lf 8707755016679445807160) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 9297978751853001097240) (lf 35737953542169) (lf 35737953542169)) (node (lf 1108007568553951430) (lf 8265042165009354391606) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664461525) (lf 738665114269679624) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 3825410057) (lf 864786790463569966) (lf 3825410057) (lf 3825410057)) (node (lf 12953575583) (lf 9297942726354516951070) (lf 12953575583) (lf 12953575583)) (node (lf 6376054815) (lf 117661166649416) (lf 6376054815) (lf 6376054815)) (node (lf 9408965512754617893054) (lf 127552879132686) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 130852890460196) (lf 2483101701)) (node (lf 1333096278577676296) (lf 963882476215304259) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 57730333745161) (lf 7822320301741961707564) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 1130512367516958732) (lf 16577781927) (lf 16577781927))) (node (node (lf 13758472331) (lf 3211639) (lf 130854232637496) (lf 13758472331)) (node (lf 99517816152213) (lf 7084261376612771282968) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027432137) (lf 7379517383576880857140) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946281) (lf 138001997561926) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117110136283269) (lf 864780749256523806) (lf 8707755023276515573828) (lf 117110136283269)) (node (lf 499739) (lf 9298059816646293913624) (lf 499739) (lf 499739)) (node (lf 12691792317210438565960) (lf 8265096208204882935862) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16577781975) (lf 134149546344456) (lf 16577781975) (lf 16577781975))) (node (node (lf 221195) (lf 12080930868) (lf 221195) (lf 221195)) (node (lf 12953567420) (lf 8264961087021922041886) (lf 12953567420) (lf 12953567420)) (node (lf 123709958095056) (lf 9372026963314640552008) (lf 123709958095056) (lf 123709958095056)) (node (lf 3350935) (lf 8560027921910960783380) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3490125) (lf 9076680879959936892964) (lf 13221666949)) (node (lf 11068532865973856059404) (lf 15033172035) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 1044949476249731208) (lf 9298113870836938735660) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726091) (lf 1130511268676403222) (lf 15906726091) (lf 15906726091))) (node (node (lf 1215997190170861578) (lf 3383707) (lf 130855172161606) (lf 1215997190170861578)) (node (lf 31339772698647) (lf 7895981166252251250712) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 109963242962996) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587536) (lf 1130534363923857512) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 100615985504407) (lf 1080971123556745246) (lf 8560226107782356140102) (lf 100615985504407)) (node (lf 2056363) (lf 9298113859841822457880) (lf 2056363) (lf 2056363)) (node (lf 1810643) (lf 7822338327135587500096) (lf 1810643) (lf 1810643)) (node (lf 16510779576) (lf 891787498916200456) (lf 16510779576) (lf 16510779576))) (node (node (lf 6509813785) (lf 918834390481076278) (lf 6509813785) (lf 6509813785)) (node (lf 97926090784102505085681668) (lf 7896125284738862252062) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1990887) (lf 9298167931624653324364) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 6789140491931134230550) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13355786375) (lf 3211609) (lf 108862791794726) (lf 13355786375)) (node (lf 11142328850567594852390) (lf 1008922871206674499) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827885064449117683724) (lf 8855256906177794457646) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307900154029) (lf 1130538757541249062) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114358739894408) (lf 819738699561877528) (lf 129757942218856) (lf 114358739894408)) (node (lf 135801968418967) (lf 7527082313574408159256) (lf 135801968418967) (lf 135801968418967)) (node (lf 1098999269653364932) (lf 8265105214304626065460) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727329169461) (lf 81372987424776) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7896026205551489900678) (lf 13087637548) (lf 1071971069114302544) (lf 7896026205551489900678)) (node (lf 1548461) (lf 94568603549726) (lf 1548461) (lf 1548461)) (node (lf 8389369933) (lf 9371900858127027437632) (lf 8389369933) (lf 8389369933)) (node (lf 114852565098911132447113276) (lf 738667313292935180) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 88255274414894044026257412) (lf 12885450816) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027664485213765386246) (lf 8265105202209998159902) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7852564549) (lf 139653010145376) (lf 7852564549) (lf 7852564549)) (node (lf 3391789) (lf 130851950936086) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 91270471270436) (lf 1138823)) (node (lf 1035927981061849222) (lf 954873077803057219) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57730333745223) (lf 8264961094718503436332) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449927719) (lf 1130494775062216712) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 3228009) (lf 91268055760934) (lf 1006739467)) (node (lf 1482805) (lf 1135039058432458864) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 139649654702126) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090799) (lf 891820486613844036) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12147925139) (lf 1135014318682636312) (lf 9002947957855609290808) (lf 12147925139)) (node (lf 101717107974297) (lf 105563317338136) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553853078) (lf 112162400469046) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69826975031351) (lf 8560036922513145774088) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 84122774184073) (lf 1008901980485607470) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114325175) (lf 98966650126366) (lf 17114325175) (lf 17114325175)) (node (lf 15101321375) (lf 139651399532616) (lf 15101321375) (lf 15101321375)) (node (lf 70927023743073) (lf 891790797451083790) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 7231952429390097743908) (lf 2483200005)) (node (lf 3020251147) (lf 1135019267223158860) (lf 3020251147) (lf 3020251147)) (node (lf 128107132035271) (lf 9371846803936382615596) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584161865) (lf 16845488142) (lf 7584161865) (lf 7584161865))) (node (node (lf 11610988677) (lf 3342711) (lf 108864805060676) (lf 11610988677)) (node (lf 101716973625493) (lf 7895918115857467949080) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206729) (lf 8855256909476329340980) (lf 15101206729) (lf 15101206729)) (node (lf 62129856913489) (lf 138001997889606) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47830836387863) (lf 900827138461597726) (lf 8781587035567761784900) (lf 47830836387863)) (node (lf 516123) (lf 7896125281440327368728) (lf 516123) (lf 516123)) (node (lf 12691792317210304249880) (lf 8855446061760190873654) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 140204310421687) (lf 8560117987306438590472) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14765490324) (lf 963869282075697204) (lf 14765490324) (lf 14765490324)) (node (lf 581699) (lf 7527136360068471586846) (lf 581699) (lf 581699)) (node (lf 15101313232) (lf 123158993305676) (lf 15101313232) (lf 15101313232)) (node (lf 3547567) (lf 101165002326036) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 3375445) (lf 1044925280483475492) (lf 1543577607)) (node (lf 130303739125901) (lf 16107724912) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 9298167914032467279916) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 16845668388) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480967) (lf 3506559) (lf 13959364688) (lf 10671480967)) (node (lf 65424633159703) (lf 9371720692151699734552) (lf 65424633159703) (lf 65424633159703)) (node (lf 64327135043605) (lf 9298059832039456702516) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507124957392) (lf 1130537662727225452) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 118209782161559) (lf 1144001175226966046) (lf 1062958370959065158) (lf 118209782161559)) (node (lf 4362575917) (lf 9298122867041077215256) (lf 4362575917) (lf 4362575917)) (node (lf 1827019) (lf 9298077853035035983936) (lf 1827019) (lf 1827019)) (node (lf 1024123) (lf 891787501600555016) (lf 1024123) (lf 1024123))) (node (node (lf 158336117096472) (lf 1008906383028650038) (lf 158336117096472) (lf 158336117096472)) (node (lf 117111747322053) (lf 9371864810638310735902) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 9372081008709192351820) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 8781388851895389683734) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208417415) (lf 3359067) (lf 129753513033766) (lf 11208417415)) (node (lf 131403384938639) (lf 1080980471888609364) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082885) (lf 7822284274044454305838) (lf 114912724082885) (lf 114912724082885)) (node (lf 139104396091597) (lf 16846028880) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1204243) (lf 878307490654584856) (lf 130857722298476) (lf 1204243)) (node (lf 9076653869361651925142) (lf 8264952076524132401176) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098999269653250196) (lf 9371954894725486215220) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980549875) (lf 8559955857719852957704) (lf 16980549875) (lf 16980549875))) (node (node (lf 13745439023113) (lf 1008900885470511148) (lf 130850474541144) (lf 13745439023113)) (node (lf 4362592311) (lf 8855211861385427648542) (lf 4362592311) (lf 4362592311)) (node (lf 1843421) (lf 9371909865326282195008) (lf 1843421) (lf 1843421)) (node (lf 1139548160517701820) (lf 9395961868) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 810742502000967812) (lf 963875884313002048) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127008023060679) (lf 9298167906335885885470) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443580645) (lf 8265105231896812109908) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 7231952421693516349462) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 747687706687225892) (lf 1204363)) (node (lf 7046750245) (lf 1135017070347386952) (lf 7046750245) (lf 7046750245)) (node (lf 57729796874309) (lf 7527136367765052981292) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 1130512367248523272) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3375473) (lf 1062940780115361830) (lf 11476787339)) (node (lf 64325255864357) (lf 1144052852273938467) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716473473078755400) (lf 9371900848231422787630) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 140203773485231) (lf 138001863344196) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12147957909) (lf 774708756708950046) (lf 101163660410936) (lf 12147957909)) (node (lf 12416639129) (lf 8855301930079440338968) (lf 12416639129) (lf 12416639129)) (node (lf 48934106603545) (lf 9371864823832450269238) (lf 48934106603545) (lf 48934106603545)) (node (lf 13798700558169410289718) (lf 101164197019656) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 828746454143238280) (lf 819754092724666420) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9371810785588483047582) (lf 8855247890182446678046) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1144037465621446814) (lf 9371900862525073948744) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70926889525313) (lf 1044913185855569934) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 8781478931584518651940) (lf 9463472261)) (node (lf 11745452171) (lf 1144026468625399884) (lf 11745452171) (lf 11745452171)) (node (lf 114912455598217) (lf 116559775957036) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 1130533258372415502) (lf 15638257865) (lf 15638257865))) (node (node (lf 13758734477) (lf 3375485) (lf 129755526299716) (lf 13758734477)) (node (lf 134702322458773) (lf 9371657641756916432920) (lf 134702322458773) (lf 134702322458773)) (node (lf 5839167571) (lf 105565196386356) (lf 5839167571) (lf 5839167571)) (node (lf 70926084153425) (lf 138004279394392) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 47832446984199) (lf 10603749406) (lf 1098986069003272260) (lf 47832446984199)) (node (lf 1548467) (lf 116558433779736) (lf 1548467) (lf 1548467)) (node (lf 761883) (lf 9372080996614564446262) (lf 761883) (lf 761883)) (node (lf 140204310192311) (lf 7305793433487435923464) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 2080563215) (lf 1080962874132160564) (lf 2080563215) (lf 2080563215)) (node (lf 1630403) (lf 8265006123018195828766) (lf 1630403) (lf 1630403)) (node (lf 942183) (lf 7896161338824648720460) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 127553281785876) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617368583) (lf 3490133) (lf 9076843009546522525732) (lf 2617368583)) (node (lf 1062952877763674276) (lf 16913031292) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388921925) (lf 98967723868206) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129722466349) (lf 1130511269750145062) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96217938911367) (lf 711652308504789016) (lf 134154378182736) (lf 96217938911367)) (node (lf 93696104703966975552176150) (lf 95667712540696) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974708232082422267924) (lf 8855355988668131672116) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16443662547) (lf 134149009473563) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488007) (lf 864785690750451747) (lf 9003074066341757288518) (lf 100615985488007)) (node (lf 8389107757) (lf 9298239960631389061144) (lf 8389107757) (lf 8389107757)) (node (lf 2056395) (lf 123158187999296) (lf 2056395) (lf 2056395)) (node (lf 2056435) (lf 1062924286098604040) (lf 2056435) (lf 2056435))) (node (node (lf 1368227) (lf 1135007169977540662) (lf 1368227) (lf 1368227)) (node (lf 117111747289221) (lf 131951999451166) (lf 117111747289221) (lf 117111747289221)) (node (lf 1597603) (lf 138552693194836) (lf 1597603) (lf 1597603)) (node (lf 3244321) (lf 91269531746326) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1122313) (lf 3490139) (lf 7231952430489609371686) (lf 1122313)) (node (lf 1071961176664260750) (lf 1144030866671910996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306155323589) (lf 109962840309806) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590573) (lf 16846274670) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013707411) (lf 918817891968114712) (lf 16375611508) (lf 12013707411)) (node (lf 1515577) (lf 7084369463003828371480) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 7527136373262611120182) (lf 65426915254295) (lf 65426915254295)) (node (lf 139104664576181) (lf 8707538817509052563464) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5972893719) (lf 1080958476085649452) (lf 1071984263253835880) (lf 5972893719)) (node (lf 4228309039) (lf 6715398556030482104350) (lf 4228309039) (lf 4228309039)) (node (lf 16980353229) (lf 9298239982621621616704) (lf 16980353229) (lf 16980353229)) (node (lf 115457138711704186634747998) (lf 828739305840508940) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 8412526040113556504708) (lf 1080969474624847936) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 963880284776317062) (lf 9372080983420424912926) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676933) (lf 8855446078252865290324) (lf 15906676933) (lf 15906676933)) (node (lf 3375413) (lf 8707745990788493377558) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155659) (lf 3522869) (lf 891795198181949462) (lf 155659)) (node (lf 100617059360903) (lf 1144019866924638272) (lf 100617059360903) (lf 100617059360903)) (node (lf 44535120453701) (lf 7084360466799689891884) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 9371954913417183887446) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370119) (lf 3490145) (lf 828753599491670054) (lf 110511187370119)) (node (lf 12282405043) (lf 1080987068958376032) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132676) (lf 8855355985369596788782) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368015970476) (lf 1130512370469748792) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1220629) (lf 954846689523949592) (lf 9002893914660080746552) (lf 1220629)) (node (lf 35737953558553) (lf 7896026202248525037592) (lf 35737953558553) (lf 35737953558553)) (node (lf 135804116164807) (lf 8855301946572114755638) (lf 135804116164807) (lf 135804116164807)) (node (lf 16443547861) (lf 8560027915313891016712) (lf 16443547861) (lf 16443547861))) (node (node (lf 5972893717) (lf 1144008871808360492) (lf 5972893717) (lf 5972893717)) (node (lf 8523341855) (lf 7895990176750040891422) (lf 8523341855) (lf 8523341855)) (node (lf 8523620447) (lf 8855355999663247949896) (lf 8523620447) (lf 8523620447)) (node (lf 1148555360443678910) (lf 107761669537806) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 11006574628) (lf 7158066364012550996100)) (node (lf 7046897701) (lf 13691805772) (lf 7046897701) (lf 7046897701)) (node (lf 57730333810761) (lf 8855301941074556616748) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911047) (lf 1130537656016338952) (lf 16040911047) (lf 16040911047))) (node (node (lf 1207006482449645572) (lf 3277173) (lf 12348751928) (lf 1207006482449645572)) (node (lf 93091568025198314593337364) (lf 6420178589958019465240) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716473473078755400) (lf 9298239972726016966702) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1144046262788341934) (lf 107760730013723) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12147925125) (lf 810734798842003486) (lf 7674737355146901635140) (lf 12147925125)) (node (lf 864792845495992472) (lf 7896107267041817853976) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332287332377) (lf 138550679928886) (lf 53332287332377) (lf 53332287332377)) (node (lf 17114783975) (lf 127552476479496) (lf 17114783975) (lf 17114783975))) (node (node (lf 101165338624136) (lf 900827139937992756) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115624304824) (lf 100066161770526) (lf 106115624304824) (lf 106115624304824)) (node (lf 8657838169) (lf 9298167929425630068808) (lf 8657838169) (lf 8657838169)) (node (lf 3260675) (lf 90169885884436) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074117765) (lf 3391821) (lf 882795692824231972) (lf 11074117765)) (node (lf 59926403915789) (lf 14362001475) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560226109437932765320) (lf 139649520484396) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080992019110461640) (lf 1130538756333289492) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 9961448981879698046982) (lf 3506557) (lf 13288276038) (lf 9961448981879698046982)) (node (lf 9002857884217955877012) (lf 7527046284777389129752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 9298023803242437673012) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107217) (lf 138005219033176) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 100615582834835) (lf 963877533244899358) (lf 1062957272789778500) (lf 100615582834835)) (node (lf 2056383) (lf 139648178307096) (lf 2056383) (lf 2056383)) (node (lf 614427) (lf 9298059838636526469184) (lf 614427) (lf 614427)) (node (lf 16443580601) (lf 9002893888271801679880) (lf 16443580601) (lf 16443580601))) (node (node (lf 122058542669966) (lf 864791188510081078) (lf 122058542669966) (lf 122058542669966)) (node (lf 55531042086981) (lf 9298059819944828796958) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876163) (lf 8265105227498765598796) (lf 1876163) (lf 1876163)) (node (lf 3260687) (lf 936830092259754004) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9597689991) (lf 3490135) (lf 1098968477622763556) (lf 9597689991)) (node (lf 1433647) (lf 963886874261880899) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 100067235512366) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057873069) (lf 1130533259983028262) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14026907785) (lf 810737553325326360) (lf 16375513176) (lf 14026907785)) (node (lf 101717107859607) (lf 6715425574329711493144) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206597) (lf 139650057355316) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 5534689829625983565832) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 918828892922937388) (lf 8781695128555888640080) (lf 7895918115861830975622)) (node (lf 12685058221) (lf 6715389548831227346974) (lf 12685058221) (lf 12685058221)) (node (lf 8389402717) (lf 8265096213702441074752) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792889672658419772) (lf 9003074032256896827400) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3020201989) (lf 918839882200670272) (lf 3020201989) (lf 3020201989)) (node (lf 8412670172895966150788) (lf 8855392005370522796062) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 139652339056726) (lf 7047258181) (lf 7047258181)) (node (lf 3375401) (lf 10067050518) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1044917583902081046) (lf 1204357)) (node (lf 819750800901554310) (lf 13423108168) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933703852103) (lf 9297969755648862617644) (lf 48933703852103) (lf 48933703852103)) (node (lf 7047274535) (lf 9372026976508780085344) (lf 7047274535) (lf 7047274535))) (node (node (lf 13490135177) (lf 3309923) (lf 1044926379995103270) (lf 13490135177)) (node (lf 16308953267) (lf 1144037461594194016) (lf 16308953267) (lf 16308953267)) (node (lf 8707854107422429315212) (lf 123156980039726) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574827) (lf 1130537659237564472) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10268876947) (lf 1008895936929988632) (lf 9002902921859335503928) (lf 10268876947)) (node (lf 3825639449) (lf 9371765728147973521432) (lf 3825639449) (lf 3825639449)) (node (lf 999917328870719638) (lf 8855337975369133785142) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139104664461493) (lf 91268592222216) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5972893705) (lf 900827139535339566) (lf 5972893705) (lf 5972893705)) (node (lf 17114341567) (lf 9371729702649489375262) (lf 17114341567) (lf 17114341567)) (node (lf 8523603999) (lf 123158724870216) (lf 8523603999) (lf 8523603999)) (node (lf 70927023841393) (lf 134149948997646) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 134151425392676) (lf 4630585349)) (node (lf 1333122668064718856) (lf 1008918473160097859) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 114912455614661) (lf 8265042159511796252716) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 137998105247756) (lf 15503777959) (lf 15503777959))) (node (node (lf 11610988683) (lf 3252619) (lf 134152767569976) (lf 11610988683)) (node (lf 134702322573461) (lf 7526983234382605828120) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101206733) (lf 7527091336166825705524) (lf 15101206733) (lf 15101206733)) (node (lf 70926084202605) (lf 1130531063107223622) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 7822230218758660702340) (lf 864777994370547742) (lf 891820486949388356) (lf 7822230218758660702340)) (node (lf 1007677) (lf 9371846792941266337816) (lf 1007677) (lf 1007677)) (node (lf 12691792317210438565912) (lf 8855392018564662329398) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16577781943) (lf 9127854088) (lf 16577781943) (lf 16577781943))) (node (node (lf 14832279693) (lf 12080144436) (lf 14832279693) (lf 14832279693)) (node (lf 12953567416) (lf 8855256897381701435422) (lf 12953567416) (lf 12953567416)) (node (lf 123709958095056) (lf 9372081006510169096264) (lf 123709958095056) (lf 123709958095056)) (node (lf 3449251) (lf 8707601874500905631764) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 3178833) (lf 882795695508586532) (lf 13221798021)) (node (lf 90673421238057828838834188) (lf 15033983072) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7181279307) (lf 8265105209906579554348) (lf 7181279307) (lf 7181279307)) (node (lf 15906726059) (lf 137998776336406) (lf 15906726059) (lf 15906726059))) (node (node (lf 1215997190170861574) (lf 3408255) (lf 134153707094086) (lf 1215997190170861574)) (node (lf 65424767508519) (lf 8264916047727113371672) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327403610181) (lf 7822320306140008218676) (lf 64327403610181) (lf 64327403610181)) (node (lf 132507124990184) (lf 1130537662458789992) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 118208171548823) (lf 1134996726899245086) (lf 8781587036667273412678) (lf 118208171548823)) (node (lf 1126004373065187498) (lf 9371900836136794882072) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1810635) (lf 7896125303430559924288) (lf 1810635) (lf 1810635)) (node (lf 135256306679992) (lf 8560181037701221892104) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 6510092319) (lf 12214362166) (lf 6510092319) (lf 6510092319)) (node (lf 97926681079912863791333380) (lf 8265060166213724373022) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 9371954907919625748556) (lf 1892547) (lf 1892547)) (node (lf 3162391) (lf 7231862349700968775702) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10134610055) (lf 3277145) (lf 114360350015526) (lf 10134610055)) (node (lf 11142328850567594852366) (lf 1008922877850550356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 100344827939109294114947084) (lf 9371765740242601426990) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 16845832248) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13959807116) (lf 878301993096364056) (lf 130857453863016) (lf 13959807116)) (node (lf 135801968320663) (lf 98966247473176) (lf 135801968320663) (lf 135801968320663)) (node (lf 990909030104334484) (lf 8855401024664405458996) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724936101522781667380) (lf 6789068426640514777096) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 7896026205551422750854) (lf 954857684640227372) (lf 1098992666878574672) (lf 7896026205551422750854)) (node (lf 16980091053) (lf 7822194193255813709854) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 8265105220901695832128) (lf 15101305045) (lf 15101305045)) (node (lf 1139548161054703836) (lf 101164465455116) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 99517413499013) (lf 13087801408) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736542807803314182) (lf 8855401012569777553438) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852564517) (lf 138554572243056) (lf 7852564517) (lf 7852564517)) (node (lf 3440941) (lf 134150485868566) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 6789149506826970382372) (lf 1204359)) (node (lf 8486322024707295297670) (lf 954873085252239432) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964745) (lf 9297978762848117375020) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986798663) (lf 16845438984) (lf 7986798663) (lf 7986798663))) (node (node (lf 9597722763) (lf 3309929) (lf 8707908129171172032550) (lf 9597722763)) (node (lf 31339638579237) (lf 1135039060579942512) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843418185) (lf 7896161322331974303790) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 1130512371275055172) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14295408787) (lf 1144003925751349272) (lf 936849886153408568) (lf 14295408787)) (node (lf 12416639157) (lf 7822284261949826400280) (lf 12416639157) (lf 12416639157)) (node (lf 9076798001593970114710) (lf 8265060179407863906358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 65427854778423) (lf 8707610875103090622472) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 101715094462613) (lf 1135002774548742190) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819226783) (lf 7822230222052832739358) (lf 12819226783) (lf 12819226783)) (node (lf 17114587351) (lf 8265096218100487585864) (lf 17114587351) (lf 17114587351)) (node (lf 70927023743041) (lf 8560181040999756775438) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 828752497295687716) (lf 4630683653)) (node (lf 11745468587) (lf 1135019264605519939) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614601) (lf 112161729380396) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282160193960349040712) (lf 882783600545136654) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13758472325) (lf 3449251) (lf 114362363281476) (lf 13758472325)) (node (lf 134702591025317) (lf 8264852997332330070040) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948553) (lf 9297978767246163886132) (lf 16174948553) (lf 16174948553)) (node (lf 70926084186217) (lf 138002668650576) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 47832447000599) (lf 918821190502998046) (lf 936856483223175236) (lf 47832447000599)) (node (lf 417835) (lf 8855355973274968883224) (lf 417835) (lf 417835)) (node (lf 778333) (lf 9298167919530025418806) (lf 778333) (lf 778333)) (node (lf 135805995245751) (lf 8707691939896383438856) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14765490316) (lf 1008905283517022260) (lf 14765490316) (lf 14765490316)) (node (lf 614467) (lf 105563719991326) (lf 614467) (lf 614467)) (node (lf 15101296848) (lf 131955086458956) (lf 15101296848) (lf 15101296848)) (node (lf 3178761) (lf 107762072190996) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3391829) (lf 1062939679261392932) (lf 2617319431)) (node (lf 130304812884133) (lf 16912449571) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772246155) (lf 9371954890327439704108) (lf 15772246155) (lf 15772246155)) (node (lf 1941613) (lf 11141079078) (lf 1941613) (lf 1941613))) (node (node (lf 11745222791) (lf 3539327) (lf 127557308317776) (lf 11745222791)) (node (lf 93694038668630720082395158) (lf 7084333434206809341976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632900) (lf 9371846808334429126708) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132506990739664) (lf 1130537662861443182) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 100615985488019) (lf 783720904101576748) (lf 108860241805382) (lf 100615985488019)) (node (lf 8389140541) (lf 9371909843336049639448) (lf 8389140541) (lf 8389140541)) (node (lf 2056415) (lf 9371864829330008408128) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 936823495189987336) (lf 1040507) (lf 1040507))) (node (node (lf 303139) (lf 1008906378532118582) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 116558836432926) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925283) (lf 117661971955796) (lf 1925283) (lf 1925283)) (node (lf 3440927) (lf 9002749780780306956310) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13355901063) (lf 3391835) (lf 134151559610406) (lf 13355901063)) (node (lf 855780147877691534) (lf 1135023662652096579) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724082829) (lf 7896071250339426730030) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104396091565) (lf 2056280) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1543675923) (lf 900809545872900120) (lf 135255768875116) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 8855247886883911794712) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 9372026952319524274228) (lf 1761367) (lf 1761367)) (node (lf 16443662549) (lf 82472499068936) (lf 16443662549) (lf 16443662549))) (node (node (lf 48929945346069) (lf 1008900880973979692) (lf 134149009473624) (lf 48929945346069)) (node (lf 4362592303) (lf 9297933719155262193694) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 8855446067257749012544) (lf 14832804045) (lf 14832804045)) (node (lf 9335178535360133824700) (lf 127552744914956) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1026919682631049378) (lf 963875879145463872) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 118210990497927) (lf 9371954882630858309662) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638241477) (lf 8855401042256591503444) (lf 15638241477) (lf 15638241477)) (node (lf 3408175) (lf 828744800714293270) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335435) (lf 3522875) (lf 101166076067876) (lf 1335435)) (node (lf 3825524745) (lf 1144024264971190339) (lf 3825524745) (lf 3825524745)) (node (lf 44535120437257) (lf 105564659515436) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 1130517864806744072) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3408241) (lf 1098969577134391334) (lf 13624270987)) (node (lf 64325255864341) (lf 1144052854756982908) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513262256791060552) (lf 8265105211006091182126) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 140203773452463) (lf 1130531062973005892) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295441557) (lf 774706001822973982) (lf 1044936277210497080) (lf 14295441557)) (node (lf 106115288703129) (lf 9298023787849274884120) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332287348809) (lf 116560447045686) (lf 53332287348809) (lf 53332287348809)) (node (lf 13798732086115580952630) (lf 107761266884616) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 84122707067016) (lf 864790095440904244) (lf 84122707067016) (lf 84122707067016)) (node (lf 1581121) (lf 9297969747952281223198) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 8265105225299742343240) (lf 1843297) (lf 1843297)) (node (lf 70926889394241) (lf 8707908115977032499214) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10000343173) (lf 3260743) (lf 9002839860469435924516) (lf 10000343173)) (node (lf 15772016811) (lf 14228414548) (lf 15772016811) (lf 15772016811)) (node (lf 128106595131529) (lf 117659287601196) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 16845537300) (lf 16175145189) (lf 16175145189))) (node (node (lf 11610988677) (lf 3391869) (lf 130855037943876) (lf 11610988677)) (node (lf 6936804533563976614036) (lf 6641602569237720039448) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430150867) (lf 7822284277342989189172) (lf 14430150867) (lf 14430150867)) (node (lf 13577380161132323242088) (lf 129749620555803) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 84022336846697872777953286) (lf 13087522846) (lf 1107993268392230980) (lf 84022336846697872777953286)) (node (lf 1548459) (lf 117657945423896) (lf 1548459) (lf 1548459)) (node (lf 778323) (lf 109964048269376) (lf 778323) (lf 778323)) (node (lf 9372058511608756486326) (lf 7674728314962298044424) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 86441664369572064459407374) (lf 1135006073083625524) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 8855301933377975222302) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 8265096220299510841420) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195149) (lf 129752305074196) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764852231) (lf 3539285) (lf 9003074047650059616292) (lf 4764852231)) (node (lf 1062944631225090188) (lf 17046986878) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388921869) (lf 8264952088618760306734) (lf 44535388921869) (lf 44535388921869)) (node (lf 68726792233005) (lf 1130512369261789222) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206178758790) (lf 878288798956634136) (lf 13959692368) (lf 783713206178758790)) (node (lf 93696104730989123407757334) (lf 7895990173451506008088) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726246480931749908) (lf 117659824472116) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16443662515) (lf 138005084897396) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532423) (lf 864785697394393132) (lf 1062958372301406278) (lf 118208171532423)) (node (lf 12953559221) (lf 9372026936926361485336) (lf 12953559221) (lf 12953559221)) (node (lf 1126021967398977738) (lf 131954281152576) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 2056427) (lf 1098953083654438920) (lf 2056427) (lf 2056427))) (node (node (lf 1400995) (lf 1144014371850010678) (lf 1400995) (lf 1400995)) (node (lf 8412670172896167502018) (lf 138549069316126) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 139652204838996) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 8781397859094644441110) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4899151881) (lf 3318163) (lf 828753596807315494) (lf 4899151881)) (node (lf 1071961176664227982) (lf 1008923977362178134) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912724033677) (lf 8265042160611307880494) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127393965) (lf 16846323828) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 14161191059) (lf 918841536568459288) (lf 16509829238) (lf 14161191059)) (node (lf 35737953558581) (lf 7379517368183718068248) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 105565330604086) (lf 65426780905495) (lf 65426780905495)) (node (lf 134706483601589) (lf 6125057697579801018376) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 48929945346057) (lf 1080971124496269356) (lf 1071986462277091436) (lf 48929945346057)) (node (lf 4228309023) (lf 7379481342685233922078) (lf 4228309023) (lf 4228309023)) (node (lf 1810637) (lf 9372026958916594040896) (lf 1810637) (lf 1810637)) (node (lf 115457138711704186634616894) (lf 82472901722126) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1368103) (lf 1135012670153392192) (lf 1368103) (lf 1368103)) (node (lf 1035937878814244998) (lf 7527055302971760164908) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676901) (lf 9298167936022699835476) (lf 15906676901) (lf 15906676901)) (node (lf 3391797) (lf 882787998927192086) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 936831191771381782) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1144021520621748288) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166964805) (lf 7379508371979579588652) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449944167) (lf 9372026971011221946454) (lf 7449944167) (lf 7449944167))) (node (node (lf 10268778629) (lf 3514795) (lf 8707745999584586399782) (lf 10268778629)) (node (lf 12148170899) (lf 1135030262339436640) (lf 12148170899) (lf 12148170899)) (node (lf 8117504253868195217548) (lf 9298077843139431333934) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298226494919463764140) (lf 101160975794203) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46732801155093) (lf 954870333587488792) (lf 882806690624864312) (lf 46732801155093)) (node (lf 3825655833) (lf 8264961083723387158552) (lf 3825655833) (lf 3825655833)) (node (lf 135804653068487) (lf 9371810780636921724982) (lf 135804653068487) (lf 135804653068487)) (node (lf 16443547829) (lf 8707601867903835865096) (lf 16443547829) (lf 16443547829))) (node (node (lf 48929945329673) (lf 810743601377476654) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575607) (lf 8264925058224903012382) (lf 12953575607) (lf 12953575607)) (node (lf 6510338079) (lf 9298077857433082495048) (lf 6510338079) (lf 6510338079)) (node (lf 1148555360443547838) (lf 108861181181966) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 872488965) (lf 3506497) (lf 127554355527716) (lf 872488965)) (node (lf 7046733833) (lf 954875276826345539) (lf 7046733833) (lf 7046733833)) (node (lf 48933703852041) (lf 9371810775139363586092) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 1130538755527983112) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155211) (lf 3309941) (lf 127555697705016) (lf 1155211)) (node (lf 93091568025198314593222676) (lf 6641539518842936737816) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 123709085556937) (lf 9372026949020989390894) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144045712696983726) (lf 138001863671876) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 14295408773) (lf 819744752982736926) (lf 891820484265033796) (lf 14295408773)) (node (lf 499763) (lf 8265042148516679974936) (lf 499763) (lf 499763)) (node (lf 48933972287513) (lf 139650191573046) (lf 48933972287513) (lf 48933972287513)) (node (lf 17114783959) (lf 129751499767816) (lf 17114783959) (lf 17114783959))) (node (node (lf 253979) (lf 918833285130903604) (lf 253979) (lf 253979)) (node (lf 106115624304824) (lf 7822239229252087496734) (lf 106115624304824) (lf 106115624304824)) (node (lf 8657838161) (lf 9371954905720602493000) (lf 8657838161) (lf 8657838161)) (node (lf 3293443) (lf 6789140490831622602772) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3440973) (lf 8707745998485074772004) (lf 13221601413)) (node (lf 11068532865973856059428) (lf 14362894422) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1044945627757707400) (lf 8265096202707324796972) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449976939) (lf 10066550806) (lf 7449976939) (lf 7449976939))) (node (node (lf 1215988393071165446) (lf 3539325) (lf 127556637229126) (lf 1215988393071165446)) (node (lf 9002857885867424645268) (lf 94568200896536) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309182611) (lf 9371810779537410097204) (lf 16309182611) (lf 16309182611)) (node (lf 132507192074449) (lf 16845373528) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118207768879251) (lf 1008895937332641822) (lf 1098986069808808004) (lf 118207768879251)) (node (lf 1466539) (lf 8265096191712208519192) (lf 1466539) (lf 1466539)) (node (lf 104576584825608356753915930) (lf 9371846814931498893376) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16510779624) (lf 882780302345797640) (lf 16510779624) (lf 16510779624))) (node (node (lf 999903581552427150) (lf 878307492667850806) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 46734412128261) (lf 112160789856286) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876131) (lf 8855401037858544992332) (lf 1876131) (lf 1876131)) (node (lf 3391763) (lf 81372451110932) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10134560903) (lf 3539287) (lf 101166210285606) (lf 10134560903)) (node (lf 61026049777679) (lf 963886881576763476) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 7822239238048180518958) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127639757) (lf 1130534359494672422) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9530605704) (lf 878300893584719896) (lf 16509747288) (lf 9530605704)) (node (lf 135802102669479) (lf 7084360455804573614104) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330671253) (lf 8265096207105371308084) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329415253) (lf 6051198663690790535176) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 7896026205551489900690) (lf 918841537910636588) (lf 1044949471350030416) (lf 7896026205551489900690)) (node (lf 1548469) (lf 7084324430306089467934) (lf 1548469) (lf 1548469)) (node (lf 6241820749) (lf 8855392024062220468288) (lf 6241820749) (lf 6241820749)) (node (lf 114852675792889672658288700) (lf 1062924287440945160) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 3557072901) (lf 918841539252813888) (lf 3557072901) (lf 3557072901)) (node (lf 1630279) (lf 9298113863140357341214) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 131956428636256) (lf 7852630117) (lf 7852630117)) (node (lf 3457321) (lf 127553416003606) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1335429) (lf 3506487) (lf 82471962738710) (lf 1335429)) (node (lf 1035927981531652258) (lf 13422362691) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 57729796874311) (lf 7084369473998944649260) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986864231) (lf 9372081019704308629600) (lf 7986864231) (lf 7986864231))) (node (node (lf 900803497552822404) (lf 3178857) (lf 1062940778773020710) (lf 900803497552822404)) (node (lf 16308920467) (lf 1144037459110920259) (lf 16308920467) (lf 16308920467)) (node (lf 8707854109071898083468) (lf 131953073193006) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574767) (lf 1130538758749208632) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 99516071190675) (lf 1008913529116033048) (lf 891813889879621688) (lf 99516071190675)) (node (lf 4362543129) (lf 7379562404179991855128) (lf 4362543129) (lf 4362543129)) (node (lf 1108007568553951382) (lf 9298059833138968330294) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298262528114529304756) (lf 6789149491433807593480) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 5973155865) (lf 11678277678) (lf 5973155865) (lf 5973155865)) (node (lf 12819292335) (lf 7084360459103108497438) (lf 12819292335) (lf 12819292335)) (node (lf 15101321431) (lf 131954818023496) (lf 15101321431) (lf 15101321431)) (node (lf 70927023841377) (lf 9530507278) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1409392645) (lf 3195205) (lf 135250937036836) (lf 1409392645)) (node (lf 1400875) (lf 1080976071694614604) (lf 1400875) (lf 1400875)) (node (lf 128106595147973) (lf 8855337969871575646252) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076870068535266164902) (lf 1130531059214909452) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13758472331) (lf 3277175) (lf 135252279214136) (lf 13758472331)) (node (lf 103916265447589) (lf 86871619387416) (lf 103916265447589) (lf 103916265447589)) (node (lf 16174948557) (lf 100067638165556) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946257) (lf 1130537660177088582) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1237015) (lf 878307491057238046) (lf 936856480538820676) (lf 1237015)) (node (lf 516147) (lf 112160387203096) (lf 516147) (lf 516147)) (node (lf 12691760790363645214744) (lf 9371900852629469298742) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 16577650871) (lf 7231952413996934955016) (lf 16577650871) (lf 16577650871))) (node (node (lf 12617678988) (lf 954862087988478004) (lf 12617678988) (lf 12617678988)) (node (lf 12953551032) (lf 9297978755151535980574) (lf 12953551032) (lf 12953551032)) (node (lf 15101313244) (lf 116561923440716) (lf 15101313244) (lf 15101313244)) (node (lf 3457285) (lf 9076536755975767752724) (lf 3457285) (lf 3457285)))) (node (node (node (lf 7231862348606289805445) (lf 3244369) (lf 9002902910864219226148) (lf 7231862348606289805445)) (node (lf 11068532865973856010252) (lf 16107462768) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5167996939) (lf 9298122878036193493036) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 1130531059885998102) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671480971) (lf 3441023) (lf 135253218738246) (lf 10671480971)) (node (lf 65424767508503) (lf 8855211858086892765208) (lf 65424767508503) (lf 65424767508503)) (node (lf 48933972254741) (lf 8265042163909842763828) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367919587536) (lf 1071986461069115419) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 100615582834823) (lf 1134993975838007326) (lf 936857582734803014) (lf 100615582834823)) (node (lf 1548349) (lf 8265105198911463276568) (lf 1548349) (lf 1548349)) (node (lf 2056413) (lf 8265060184905422045248) (lf 2056413) (lf 2056413)) (node (lf 16510681272) (lf 8707754990291166740488) (lf 16510681272) (lf 16510681272))) (node (node (lf 6510092313) (lf 13087719478) (lf 6510092313) (lf 6510092313)) (node (lf 97926681115941660810297348) (lf 8855355976573503766558) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 9298239989218691383372) (lf 1892515) (lf 1892515)) (node (lf 3277079) (lf 738672808166719510) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208351879) (lf 3293529) (lf 11140792358) (lf 11208351879)) (node (lf 131403384971431) (lf 1080980469741125716) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939107644646129676) (lf 7527136368864564609070) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507057823949) (lf 16845930564) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13959807112) (lf 864780748853870616) (lf 135255500439656) (lf 13959807112)) (node (lf 7010591510958326464662) (lf 7822230218754297856024) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653364884) (lf 9298122882434240004148) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 13724904574675183108148) (lf 7674512142180183867400) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1253401) (lf 963864889196724268) (lf 1062977062656868440) (lf 1253401)) (node (lf 2072765) (lf 7895981169550786134046) (lf 2072765) (lf 2072765)) (node (lf 15101305037) (lf 8855401031261475225664) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054703804) (lf 107761535320076) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 125906229502117) (lf 954868685058244672) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821732469624815622) (lf 9298122870339612098590) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6778560549) (lf 139654083887216) (lf 6778560549) (lf 6778560549)) (node (lf 3457325) (lf 135249997512726) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 747687704002871332) (lf 1335431)) (node (lf 3825524773) (lf 963880284506996808) (lf 3825524773) (lf 3825524773)) (node (lf 57729259986953) (lf 9371765739143089799212) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 1130504670667014152) (lf 7986798631) (lf 7986798631))) (node (node (lf 11476770955) (lf 3260781) (lf 1044926381605847078) (lf 11476770955)) (node (lf 64324987412517) (lf 1144046257687216240) (lf 64324987412517) (lf 64324987412517)) (node (lf 62128917192781) (lf 8265096203806836424750) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058031) (lf 1130517868833275972) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283283) (lf 1143997876692082712) (lf 1062950674377670712) (lf 117110136283283)) (node (lf 106115288719513) (lf 7896071238244798824472) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287348821) (lf 8855355989767643299894) (lf 53332287348821) (lf 53332287348821)) (node (lf 13798732086116386390102) (lf 9002758780282980319240) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 101715094462601) (lf 1144009973803499566) (lf 101715094462601) (lf 101715094462601)) (node (lf 17114325167) (lf 7896017198347805163550) (lf 17114325167) (lf 17114325167)) (node (lf 14967038111) (lf 8855392028460266979400) (lf 14967038111) (lf 14967038111)) (node (lf 70927023611969) (lf 936826793724870670) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 4630814725) (lf 3162439) (lf 8560118002699601379364) (lf 4630814725)) (node (lf 11611234443) (lf 1135019269370642508) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147913) (lf 8265060173910305767468) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175145191) (lf 1130512367651176462) (lf 16175145191) (lf 16175145191))) (node (node (lf 1417357) (lf 3187075) (lf 13154058308) (lf 1417357)) (node (lf 134702591025301) (lf 8855148807692109463576) (lf 134702591025301) (lf 134702591025301)) (node (lf 16175079633) (lf 9371765743541136310324) (lf 16175079633) (lf 16175079633)) (node (lf 62129722695761) (lf 1130531063778312272) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47832446984211) (lf 918841536971112478) (lf 1044942872669519940) (lf 47832446984211)) (node (lf 94905178124558540946620442) (lf 9298077831044803428376) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 761939) (lf 9371954895824997842998) (lf 761939) (lf 761939)) (node (lf 140204310323415) (lf 9002839845076273135624) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 120958896734348) (lf 1008905279020490804) (lf 120958896734348) (lf 120958896734348)) (node (lf 680003) (lf 7822284265248361283614) (lf 680003) (lf 680003)) (node (lf 843877) (lf 138552156323916) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 108861583835156) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764803079) (lf 3424597) (lf 1098968476817227812) (lf 4764803079)) (node (lf 130303739076749) (lf 16912769148) (lf 130303739076749) (lf 130303739076749)) (node (lf 1053954476615417994) (lf 9372026947921477763116) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68727060930637) (lf 16845684774) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745353871) (lf 1597475) (lf 129756331606096) (lf 11745353871)) (node (lf 93696104730989123407855654) (lf 7379481339386699038744) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762089264516544363790356) (lf 112162266251316) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7986913395) (lf 1130538762373087342) (lf 7986913395) (lf 7986913395))) (node (node (lf 118208171532435) (lf 810742495423397932) (lf 8707908146763358076998) (lf 118208171532435)) (node (lf 4094074925) (lf 8855446045267516456984) (lf 4094074925) (lf 4094074925)) (node (lf 1728715) (lf 116561118134336) (lf 1728715) (lf 1728715)) (node (lf 2072827) (lf 8560226073697495678984) (lf 2072827) (lf 2072827))) (node (node (lf 319523) (lf 1080963977066709046) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 117658348077086) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990851) (lf 123159530176596) (lf 1990851) (lf 1990851)) (node (lf 3178785) (lf 9076536757075279380502) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13356032135) (lf 3440987) (lf 135251071254566) (lf 13356032135)) (node (lf 1071961176664260774) (lf 1135023667417153620) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886871749) (lf 8265006131814288850990) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057627309) (lf 16846225512) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 82814444134824463330082835) (lf 900803493190197272) (lf 15838740588) (lf 82814444134824463330082835)) (node (lf 9076653869361651826838) (lf 9297969744653746339864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 9372080995515052818484) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443662517) (lf 7674521149379438624776) (lf 16443662517) (lf 16443662517))) (node (node (lf 1677910025) (lf 1008913530458210348) (lf 8781713156148537688168) (lf 1677910025)) (node (lf 4362592287) (lf 9371720695450234617886) (lf 4362592287) (lf 4362592287)) (node (lf 16980353237) (lf 9298167925027583557696) (lf 16980353237) (lf 16980353237)) (node (lf 2089087) (lf 134149814779916) (lf 2089087) (lf 2089087))) (node (node (lf 1026915284114751620) (lf 1008911880586788928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127008023044231) (lf 9298239963929923944478) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241445) (lf 9298122900026426048596) (lf 15638241445) (lf 15638241445)) (node (lf 3440943) (lf 8707691947592964833302) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597579) (lf 3350935) (lf 107763145932836) (lf 1597579)) (node (lf 7046897703) (lf 1144024269602144328) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745221) (lf 7822284272944942678060) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 137997836812296) (lf 15638257863) (lf 15638257863))) (node (node (lf 909820592747806859) (lf 3457393) (lf 107764488110136) (lf 909820592747806859)) (node (lf 64324987297813) (lf 1144052852273938499) (lf 64324987297813) (lf 64324987297813)) (node (lf 1513271052884082760) (lf 9371909855430677545006) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 1144046262788374758) (lf 1130533261996294212) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 99516071190661) (lf 878296495940796446) (lf 9003074058645175894072) (lf 99516071190661)) (node (lf 12953526453) (lf 9371810764144247308312) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348761) (lf 117659958689846) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114783987) (lf 108860778528776) (lf 17114783987) (lf 17114783987))) (node (node (lf 101165338640532) (lf 864790088998453300) (lf 101165338640532) (lf 101165338640532)) (node (lf 8657575999) (lf 9371756724247253647390) (lf 8657575999) (lf 8657575999)) (node (lf 6510338137) (lf 8855401035659521736776) (lf 6510338137) (lf 6510338137)) (node (lf 70926084087873) (lf 82473304375316) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 9076626836764408348708) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 14227767363) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107132035209) (lf 123156845821996) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789388489) (lf 1130512368053829652) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13758472325) (lf 3416479) (lf 134153572876356) (lf 13758472325)) (node (lf 9002857885867424759972) (lf 6715389545532692463640) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309199059) (lf 7896071253637961613364) (lf 16309199059) (lf 16309199059)) (node (lf 13577380161132323242064) (lf 138004547862616) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 84023517438318590189256710) (lf 954849988058832926) (lf 107760730177604) (lf 84023517438318590189256710)) (node (lf 2056381) (lf 123155503644696) (lf 2056381) (lf 2056381)) (node (lf 778315) (lf 7822320312737077985344) (lf 778315) (lf 778315)) (node (lf 16577896681) (lf 882780299661443080) (lf 16577896681) (lf 16577896681))) (node (node (lf 104464276177038) (lf 1144013272338382900) (lf 104464276177038) (lf 104464276177038)) (node (lf 1728707) (lf 9298023791147809767454) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 8855392030659290234956) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 135249863294996) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617434119) (lf 3359063) (lf 1062939680603734052) (lf 2617434119)) (node (lf 1062952877763674252) (lf 17046683715) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 59928820162629) (lf 8855247898978539700270) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016382146554406048989228) (lf 1130517866820010022) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9597722761) (lf 774708756306296856) (lf 15570108504) (lf 9597722761)) (node (lf 101717107957927) (lf 8264925054926368129048) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400518164) (lf 123157382692916) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880275) (lf 138005219115126) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782210711) (lf 864785690951942188) (lf 1098987169320435782) (lf 118209782210711)) (node (lf 12953559213) (lf 9372080980121890029592) (lf 12953559213) (lf 12953559213)) (node (lf 1810525) (lf 138551351017536) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 74775381344264) (lf 2072701) (lf 2072701))) (node (node (lf 1466531) (lf 900825489529700416) (lf 1466531) (lf 1466531)) (node (lf 7822338331541218279556) (lf 139648580960286) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 123159664394326) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 101165136543766) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205143286557491204) (lf 3375457) (lf 8560118003799113007142) (lf 9740205143286557491204)) (node (lf 8781505959233624260750) (lf 1080981565829988419) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306155323533) (lf 112161863598126) (lf 130306155323533) (lf 130306155323533)) (node (lf 9298240007368016167116) (lf 16846340214) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12013723795) (lf 10939990040) (lf 7305793459875714990136) (lf 12013723795)) (node (lf 3825655861) (lf 7527091320773662916632) (lf 3825655861) (lf 3825655861)) (node (lf 103367511432038939215151174) (lf 7822284278442500816950) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549861) (lf 90169080578056) (lf 16980549861) (lf 16980549861))) (node (node (lf 48932092846103) (lf 1135001675037114412) (lf 1099008060041363564) (lf 48932092846103)) (node (lf 8523341879) (lf 7527055295275178770462) (lf 8523341879) (lf 8523341879)) (node (lf 2072797) (lf 9372081002112122585152) (lf 2072797) (lf 2072797)) (node (lf 115457138711704186097745982) (lf 90169483231246) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 3691372583) (lf 1135012667535679552) (lf 3691372583) (lf 3691372583)) (node (lf 8486466154191170060422) (lf 95669054717996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 9371954912317672259668) (lf 16443547845) (lf 16443547845)) (node (lf 3424565) (lf 7674737329858134196246) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p33234 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1572960c07123a9084e3158212a57f192c2ae52bd83321f0a94bc507252d14261dd80750a120ffa95dc57509dd4ae630f83fd877601ac1fe52b78bd6134c37747c1916e1f0295ac23b04e94ace2c885b09027232c4098336818b05ec06252b1871a0eaa1f5c3b307d54abe2e886a0a55b0eec30f843707f94aae0ed91c8a5531cbc17a44f38326023a278c4f10a9613ca3e1c03d011d04fe3978510818b01741d984f903760fbc09f883b000a22b43e180c487c70ee41f152a787da0324938883aa54b15e40d852a38b821a82950c5570aa6142a94fc34704e91f3645b87cca5330ee40239298905f20bc26788b910d614ca32fc6470cbd4a7607a8140a53713042ae529989060f8294bc5050ab94a560a981a2a5271c7c2ee48b3885e1912445c81f116520d645c888b0b791ea63d48834a5231924341421385ce084a8fec6490d411c760ca91fc8e3308f41a645bb8e3a16ec38c528f805a48d2946c62124154a2e0ed8212a5130ecc30a84f707dd4a1e1cc92858b32070a941d1cb107149ee41f927b0c694a062a98484a4ff188c39e927d8ba21a9a93dc87d112948d61d885eb099a0f3a289c3bb086248d2288c5110aa2144a8f2c07723c949e625e850e8f9f133c1e746a587721a9209fc3b307de04fc3e7883ca4ef185427e83eea4eb019c04742f78c5201ac1ff42f585ea0d0417b52738f0e1a9a938c8ad0f8549be006800902c549b6004816487f30eec1fc47cf91321f3a163c07107f90b0e163833b0585472603b91c8a4d70474455c57909dd1c5e2de8717111622e44555269a4ce33141ad8c04a4cf0d541a88353181905ae2a7854907261e1a0b3c16b002a059a932c72909c9498e0ec804503e5498625885b2a4bf15b42d64689803602bc8cb46858d121704342525d91861fbe45087eea4b708c413641fb8c0607ea271c4e30ab9496619c92578b26071210ac391072a085292ac38f05dd493607c81648fd749343f5525381f204b286cd0d721b21aac86a524d917e23328d4d1a90ab916d608a924c8b6716d42a485b2903b0cdc415881ca4a30b64467880b916a202a927c3b90bfe0f942bc84e9036549362bc81b2a4970ba428652498b2616b225fc4bf0dc5228e41c88b91145491e0ee8237004949161c483a4a487005c2ee52418c320fb61d983ec914b2264452523f850a0d3291ec1db0c4e177291dd22d109948e626a92379182215e45a8856913b1d4c44e523580820f8a919c5dd0eb61b7c2ae51bd83aa46f40f5523186ea0e8a917c3550ec91d8e2b28762879b0ec41e643e987660fa2916c8b7106d1d963a987648ec71d4c3b152278eb6489a915c3b10bca106c1e652298d4208d41a652278db61572912c59907321e228c8c391232148762ba83d3090d1c2e3ac85950e761e1a37cc70b0df217723b9c35b0cba1da229cc759071a16443c3862306c615c43b98649243111c62c8921c88d711ac29c8470a447158429185a8a4431d5c2bb87010ee9487e2b58657113948763ac838d0f1138367068d791aea1e346bb4e0da43a38343c88e0aa43b1e543cd8e0ea43715ec3b952198eae1dc43b986d90bf217721d7c1d9007e180415a81f8875b0ebc19c83ac8f47012c1ef47a1800e1e8c3d052178c9e115a200c075080148563ac871f0f0e15443714401877614243148400a4270e5c3c552118bea0f72907c5f70c8908460ed8210a417076c905520d83b618b4108520b85ca084a904c31b0e9d13961c9878489c31384272855ca40f076c3108210a40b0a341a652038e121d32900c28505e147fe025812ca3fb03e40b4478b8eb21e2a8fdc1db041947e625e855ca3ef10bc8f651f5846a09623d4c7a9114d47ce301804d07c147c643e8834a3df10cc8f6c61f23d51f2e07d834c8f571eac3e5486d913221b21fdc3bb07f547ae1dd83fca3cb0eec8f251e98c921a7a8f3c759042a189c315878aa3cb18b41fe51e38c56084a8f0c1db0429477e07c8162894f129c2d651dd86d646028edc127022a0092090c111024200928ecc23504f546062bc9180a3af15d427651d5877610028e9c3bb0c5a10028e8c1db0c5a08528e7c36107551efe45687be900b0d8c1d547c991321f223d9c7b3100947363ab8772a39722e441751c98c5a084a8e3c87f10bf232c42f51c5917e1faa432c85f119622ea431c88710c91eb63d68862a3872194443880ea38315f48dfc361036946f641a887d0fbd46ee41788b910d503062be80c0a36f15fc8db47858eb21e128dcc82f117222428dbc36f036946d632486809137226c35f51b38ffe22d446048c9846a09da44fc5bf0b821a7a44dc8c91196226a3d8c7b1113d46c68c488baa35f0c9c16c427f85f20d1c13f51ad83ba077c1a6482d846a097a3f0c7e1116e20b28c9c373232546ae8cd83a298630d541a98c30a35304040e151a790461ff645f87fca34b0ef41df855ca34712ec28151a18776189403a83fca33f0a148cec23506ca0d328cdc8bd104546661b3811b0365465e0da81b106ce04b28cac26d066a0b628c9c28305b146460a581c28d4b17fc1f146a38d461724352518f91aa0e8c414c7b310511fe645087f88fe7232c3f9518d81f200928c5c4bd09dd227635f8769113a22f645f88bc8fa7232c3e95189919623228c3c35d0749461646488cb10410306060918386d606d28c0c11d0365) (ReplayFast.packedGroup 6 0x1c7210ac8bf000a20bc81180c900ba01a420185a3042a188421e8211206609940c7930120960bb49208fcd019a13e424ec7c510da4c2210ad0230b46017481b818f093a4c0482d82ed1fa248ac10a84f917ad1276302862b07da232c82d40c9905e017481183e7000a22fc20186310c1611041f6883b107a48b4427886d111e032481188bf0806182c06384a3000a478c1f388bf0c621104034840320461acc24e86272516226417293091f911276020800500d222fc201902320c2168c27b849d2612377c29584591fa602344578fac819301041dc860b00ba0fb441d884f01921acc251503b8b9219fa064c05d07da20f4436883b24e201a40ed903b0422099406680c90372024401292e7018a3f22973c06920764a2c1768145249a3e9c44c92e6a077189c315903b20c2063c2d184f70a614ba63288097812e08fa02cc05925d120be0028069105d127e8f38461093d474e22d8816a37346e431a482fa3a640823e7c38b075500160028f7e8f931c242754005a026408c002882f117e100c3e7843d0f91128e2d184a2a48306ec7e647c9a48221043f1883b109e49c4812901f0b464c2c251845f0d5240a43e4930d1f911f2630c805d0f920994133902b0c3647f23e7c7cf20491f263e480cc8f9f409c45f8403000a408c920883b109e168c25186bb2061001680988bf000a10dc8104005a04a40843e7902300b600147e447cfa04622fc201882f00ce10c42d183bb011203b43e788af01f2292445c47c983721f2410147cfa03e409c3e78fa4a5d306ec066449fa5d2127a986c4f902f62cf2985d241247612722dbc035099e14cc4358869239648b42db83cea613168c0bd8530a60f22bc59f530587260d32981c86d10794c0694488cb89ee232a97fc5710ed93eb626583e50bf617fc7d684d120b904f619e81b4818f178435b8634800b05ec0dd92ff0f821f3406380cd000a07fc09e52ff8b4605ec3eb81d28f9f168c0c287ce905f023445f47cf905e1f3a97ec62523a93ea61cc859903893e9e97e8fa9031e3e9a97ec183030a40d28f3c03123cd17ae2f583cea5f7409427d902ea5f3010497bc5f507c14bd61b081b2a5930e2c0df4fcf9f9e13dc7eb48cb907a21b429848bfa5ca22fc46590211f924b2481252f3850e040a978cc8b0272319245fd02325ca22fa977c1db0c4e4a2c012828b0205221e443901ca5db15f40d852eb8aa616b2974c84f10614b9e2d185308d4b13a435252e580d60fea43dc06b10f54b7e2cc81c6a4ef114c04f427f871e09fa915c1bb1fa116de2db83eca43f0cf40d951e788c248aa8c9c5fb07c1232e033902307f6232c2d98d8d0b46409244cc8992049232e81188bfa042103481248b9814e009245acb231a7a073c6c648af81f249340b488ad8722495a450c573036116c62b785b0913313dc817488d8aa213ba443d027043e404a442c62704211f261648166800f1f24003487d8c5a0ffa43dc61f07fd0836039820c90f31d4c90f487783b6479a43ac3b925bd1dce1d992768ed71d4c3b945398a7211c20f5c7530ed507560ea81ea87930ec41e443cb87620f2a1e8c3b107a120ae17e9192837b069c0de420383ae080a1f7c3b307dd1e063aa87808efb1d543be477b8eaa1dea3b3c7530ecd0fc61d983f08ed31d4c3b4477f8eaa1dfa3e7c41f0f9d20464158810902b221c40a485b910e2212425c88710b5207e443884a8f77207c3dd47a790fa1e9a437c87d10dd20fe43e883e8073228401c4849914221223f3c8a10fcd1ffe45a87fe8f8f22fc3e347a5917e1e9207bc8bf01ed211645f8844902f232c40b48079196201a439c899115d213e456884e8fb722b43ed47bd91721ef22dec88d0b79151e43b8546903321e42a3481790e6151a40ac87b0a8d1f1e43a8546866f205c19b47af90320cda3d2c815066d03de3e380f680731ebc01c40078f4a001a3d3c7a7000d4b8e31283f8a5c315cc92442f787760bda163c3bb058d07ee0ec81fa897f1d6c25f524180c6490290bc3bd242d486e3ab921a8f470ee43d1521187724842905c0732415483e310920e8dc71d6c371423f83ba08fa3c1c7590f051e1e3ac87868f131d643c4420f83b6083a22bc3bd08ad07e60ec81f883eb07640fa41f783b207da1efc3b907bd0f961dc83e48ca71d7432947718eae1dc23b7c7570edd1db63ab876c87ff0eec1ff429183be0a42264c3bf099107ce0ec81f28eeb1d5c3ba43e187720f821eec3b907b90bb603982ec8a1318a4284528d80e64a32385c3930e1548963ac9224a3a301dc8e851f3877247ca96fc47d07c14b761a3834305e108360ed816701ae083296dc4bd0a154b660a18024a5af15e40964263819e009212ec25d067a098a96ac72f0e994b4e21891eaa5a348d48dd8532a59f01ac8ea481b8a8e0cdc40d887a8f9f00d43e752cd80d64b2e31291eaa533192433f52138bf64a628cfc38f233d206e443881aa3c701a410947e3903e1f8a16fc2df06991f4616987d09117165490947d182821c6c44587d0916f01a404742ed83b60bb48f1421583b608540df483783b60b9c315820e8d1315f434447b5906e22dc3da807e8427076c1094855917e21523e7c3b10bca1f3a273c07723a5138e27384e2a59313e46c543cf87620f3a963c60b07d94b160ed92c4a393076c17391c8a58b0b948e452c38132)) (q (ReplayFast.packedGroup 6 0x4f968e287fd27c94fbe1a9830903c61bac1d1832f05454fb637593bca7d71a6493253e987460cbc15253e7820a135a9f2c24b066a0a929f1c5f925214f8642b84d8a4ab081492a53df8ce219942ee53dd810e03c29edc3790ef94f661ac86eb0ecd1b6636c8bc2a71b4d3428146d9a71a1b6469e53d786d602dc0d7810d0232020492393a4a7ab01d40d145b1895a16c29e7c0b3279d4f4e18483a2a7a31a3c3bf53cf8152009222dc45b09a94df62438b0f8bf60f8a40ac81511891b66587937d268e1b629e6c2a5278f1ecc42e46d981820dac0e68377016e2c9c6c181b5236e06bc8ee85490abe369408d87a31b2a333c37586d906124f0e1aa91ab0ecd1b666ca8da5199e1bac3c883a10f36369c6d190ad213e3db42308465214642a433886c50e1e1b643c14b0fa6fa069c17d8b0f06fa4f1c0e69347016e2c9c1b591dd236e06bc6ca8da5020a046c3a98355199e0a0c37582a50ff64f0c40953cb8cae4f261d1919b0ed14f1e9c68d3ca78b403423353c3845e4e929e0c12309dd4efe2c885aea77b0d649b787668fab202c3ea53bb8bfe0f829dcc627041d4ede34c839704ee01bc13d534786d64d1a587c36b271a4df49a38b0ea76b130408153b3843241c29d8c20501aa09d29d7c85d0f660a9a9d6c4b70b652c3e9d68b0f039a2c9a9d6d3ad0636342a9d6c1cd063633e29d2c0b727494eae16a81bb04d14e960d793a504bd4e369c8938ca7534e8c12c53a786460ea29d2c25902324e8e2fe81f8a7430d7c9b0539f897a14329cec0b7236d4e6e05b81aea73316cc620c4b718814e5e2b89356a5d74bac245539580de00929c9c68f11354e4619183aca71f019406e480d8ff220329c6d37d16454e2e33a91cca703231442d85a8a6fb07240e5937d27014e261599387809207e29c2c6770176097a9bed37d1b194d1e2b99346a7071c4c7f75381a6f615cc6a0537f80ea477a9bec0b72675226e44d877ea6f70dac9a353798b2646429bbd25d048d4dd61c3831907514dce1b19360a6ab0e549aa53718c520fe2620c57318820d7c9a3536fa3660a929b6c34704b54dae25e84eaa6d304a40d94c4198824d9e18f83aca27b1c0c3b84c41a67e348c2568c410ae20d8c3b891cd0bf21a0c2e985d50a7244f46f7536590ae135289ecc4106c612cc256933f0ae21dc48e685f90d0617442e985d50a7236d42e4936507ba4d5c39e8de10e26363c6ec83c30a3244f29b2cc4106c615c49b1c7010ee14d861c483aa988312b46208db4a6bf15cc97a535d8e261df29acc2831025310662084b30922363c6708ded06ae15ac32e93591bb20f0c37581eb11862124235935b81424cea9acd33f1a464d446f7837f188237b432e875319c20d5c141856d06c206d405083ab07120e2c6478bdb0462069c99153578b1e16ba9aac0d724ad4d4e2b685aea6a30e348e7531b913e4c6a9a7c621041d4d3643188d2a69718a41fe500d903e23127cdcf9b037640329a4c4570ab94d1e05b81b4a68b09649a1c2390cfd461e025919286230e1c1889186a68301240f9533f86320eb299ec5f703e94cee2b991bea67307d40f985bf0012084299bc57303694cd603a83fa862f0e1c18b4fcf899e14cc436803510663f3a999c19324994cc62fb932f807e07da43dc43710f506b60d6855ca31b01b48c6532d81fa0092995c0fb05214ca6986834c84e701bc13953278b221e1a2f5c0712595134e26985ea8c0b01bc302532590261fec152532390261fa412552af8b964aba990c6c70c894c7e02281f6a63b18040fa531b8c361912459c5f511654c263019308a55b012495653198b2e071236ec6dd05210aee0248601057607e298bc86109fd4c5602383dea627180c02683e4a623026490b530f847e0d32986c651047d4c2e15a81f8a61301341f153078bea10e443a46a580961a9243ac04710e94b9e236884910314ab62fb82b303f147de03b91f6a4f701d48f647b58c3e1ed2938c4510ca5490614282f28f6b10cc16340278c22015c01387b507d948ae42b8546a3c318040fc5061850a0e3c179505b8a92143a825c5bf23d540fe1b2882c9faf051c0814fd580ce065c0474fd38bee07da7e8c5510b593f3e26783ce9f9b1c242784faf89f210341f74fad8c0607e27d5c35f074a3e9e1a1825e9197180c0fb48bf807e07ca457c06b2559226608d888f86ce20be2be81b2891f202416c44898912153424747c58cee1b3a139c2730c4e4782131c0f904c64932302c273110916de37985dc89d31b5c91a871b10e620ca002c0051efd0c5e18b83a484a70d3404bc2530c9a025a24ec6b32055085614282bc819b18ac10840cb847a1772001c0cd0006032a064c1bb09fa2f5a062d27b07d90016002902480b313a41f24005800a20bc1f388bf01920f0422080c5251a478c03490230c420844132805d0806168c02c8fd71f9e4a2441e886d0a5613343a28fd4818b001403488bf105e0f9c81180c907821104310821104ca100c2d18059018a0bb47e5818f011a16cc59f40c5842a03147eb405989f2127402c40c580ba185498080c5031e3f2a10ac05d042a40fc0c785b71f5e064c983421580ba13dc980816f1f4e22bc6ef40c9a04622fc06485a3000a20bc02e8069080608548f186050c4210f4946821120963f3413286150189181682d930102f606147e88fab05ca) (ReplayFast.packedGroup 6 0x4d762c4935ca93f1c8c3968662a93b16441c98786a9371c242775499816e2c92a4bc0b92851525639482f2a9271a649124e2d9c5a1572017c3672301001e049802f000d524628b91a2a91f0de49c9548d8b320e643c353c18e124f02a45c14b07220bbaa44c7030edd521e1b193a787164e9aa42c1c508e14e5613b827b012a4e529b6c36526da0afa96fc7270e954a4e2be81b48cfb19f490d4819872e1a643c244818e4a4a4a23bc3990b3248943c3869525250cbe1cc92de85bb11dc240855c85b70b7419782da865b0cb419588188217134414f810aa90703ec36e54818bca46e494740598096016295cc43d257151fe03380f9032605a2a3ec06d01b951ee2f89450a48700649215479885a51de23d91f2a8eb0c54190816684af011412b5473914a1bba95bc7a9256d095e2fe825703ed4bc613392f1170151c631186a0a6171804985546f80120372a36c06f01b9483603b920ca8d71fbc412545980ee18b4a2c54698426143a003c0070215519e2f88644a8cb1c9c28554558bf6010421d9454a8b34b14a2c54638de61dc2a30c6f30dc5517e18a82c0a8bb174434352a780ba4a9aa2dc64924795166109850f23a9515e0f68258a8ab11ec1f054538b921a1aa28c6c90c89513e300944e879b46f41e6529d80a605cc94e544f856a07d2a26c69723d5198e331866f0bb9512e2fd85f909d550be1b7857f285e4734379870ca8931d74327855c9f9b15e404e80950aba0cfc0da412b82563f32a23d1b70086362aa22c15702ba0092a21c23b04f51c3633686610bb91bee37d870d0bb951061c8859702be070aa1fc5830b0a35caa1ec44b0886187c8ea543b8722052c0df54398b2e05340e043f38b2e05340e143298722056c0df424f87e61102124c24f06520922948c6c5252123760e688dc9787427c85284211e352c8e2bc8701285d1b661b380a1266d11c65e1847103921b6459154358976146c26c447188e234f236cc47117861b64a1a4d8b8afe362aa1ad4351a7950de08d82c2a86b07346c6543386a64feaa18c57f285f0dbc3b8542d8ba21c3a9fbc57f27ed30ce2bf8c32a8570e5c13ec7270b2a1e1a13cc27d068609e2a14c11d25492c961b38b248ed7158c9c0876aa84f19cc24246d988e21b6469e54258d325062a10c0250baa115a36cc6d90ae64efc6c94a0d818606f23fec11d09d91b6636c87fd141a16caa0fc769118e20a49e94d89a5ba09da506cc29095a15cca0f811d021a04649d69417199628345088d811b12363c3ca94211b2246dc05380e5004a068c8588f2d00e6508e10e9078a8431e549f7c5670ed6230446387ff10524fbaa0fc1a501ca06c2a0ec1510345506e2c89419872e1e223fec3210ff9505e2b99198a30b233c3be4c338236362a3fec47117861b6461987fc9b5302e48db4d8b86de06ca619cd3d199615c417d831b277e4d5c1b791cd0ee219543728d8b1a1204e46198105036530ce1418351054a1fec403882b0e2630cc8db80a10a7136161b791b708fe486a3fec31b0ff930be1d191850ef91ff62388bc30db24eb469e857305f61ff432a9417185e36a432e8d85095a02e49755417985219646c847fda4ce0ddc6658d091852363c6c8828303c61e6c1d18823238a1ff412782a1014204144505415817206c2a09c7912791504640387faa81f15c48e6540d8c56083aa05c4c502054f961b191cca7c30d849d350818ae64efa808c23103fe09aa7fbd3e11181361e3478d83870a16343bf4c7d8ffe0a8a593c38d07512c9608d81ae9137125c44d4ae98bfa07da238d39108e12b5e2b5876891eb1b7c26447f98dc24caa3fbc8130fd2091a247c703057d11c636c8c290ff2363c5e1848f03960d849ba87f90db223d46848361036a1fdc0508307026211c49b08c7a8feb0c7c1d4447186fa08c40ff87f508e11fde32a86590cb6473405c8d8688e309ac345868f1b1a11c46c947f58fea1fdc8e2880b27f60c9c16a48f583960d849ba857d0afe15cc6c186851a16369432d9361060e04c43a9835b18fa08c40ff87af0506333c18f8ff7210201cc8fd448f86c24dd43fc8bc30db22b0c5948afd06fa123c593858711ea15f42bf8b2116561a1432d84970f3212e48b448f586c24d8456b937515fa06d40d9940b014202e40828b21092e14e4574831f07520e345968793272514e61ab8538891f0d849ba8afd06fa15cc99d9357036602840b38b25020a04e45618b2928164d5c592937515fa123c595835b0a722ba418f83a907120e3456b8b2d0d1e1e3435190108a730a0c17f81e305421fb4127448f91f223d429c8771165a1b94381871315d20a0c17f835727ca123aa05c6550cb2473459554098bfa07d2a03c7290f0d1fe61b087f8a75707fc3d7c37d034e1eba3fccbc3034e1b649b09375280e072c5618ad715fa0e0411883ad25620bec18f8b2d15d21d541ab828303fe1ebe19b87af10161fe49d55407a6ea4d845e181a70db24eb46168b2718fa342c098838104620eb495882fb063e369c667875506ae0a0c0ff87a510120b528d9d1b3054550162b69356a80711b429f85a8a80304140d753ff8fde4fea9fec0b92381150e15287fb1006204c425854309b14fee118824aa7f319742b581eaa7ef0dbc8e653f58ad61daa9f9c36f23014fc61a993e510460e8c198832f04960a943f6c7ff0fd9))) (q (q (ReplayFast.packedGroup 6 0x187c2ee548b8e021db2986c2fd1a6d34ce681879b1a6509c6138930c903b0dfc389925126b91d9640e88c70ec93c3ea1d814b1e1e522aae8c5fd2b91573e145834cab9b17dc0fc55cb851a1bd425f55c9807e07e2ae3c72f02a64aa49068510ab8b17dc12e54dd8c425372ae1c04d1f595706ae08cb10612340aae0c2ff06063302adfc7050bb956f612f825b23c301148f055bb877e0ee427546f18aa60712376c3690fe916e637885b90dd956e61a98246a97f1a6ca5f55b786a6092aadac5450edd56ce1b395aeab63566c01f82bcab5f046c98f8b24a01b11ac80693f4aa935524681830716313c6610f8f189b9319746e455ad847602bc93b55ab8f223152ad4c13502622faaad3c4bd23af0f4c8eb55a58bf21a020f8c12503e20b0aad1c07304f156864fb87911519567e0ee81db04ed5676854901d048a3db23eac7d505a9566e15e958f03ed1e063898780ab330a1438386f729611c663ae8718ab2f1724340415b82b605540125595ab2601cc13a54d78eb6535aac9c27b04ea5646313928aa3f315d48fc5581ab0250c2986c09b261948662bf93f72432192491253238e1215e4991531fab1e4c7c15e54078726501aac7c2bd0c020b02ac6c367024a0b0c02281aeab1716246ef5589a4ba07aaa5cc2852971561e0828d8aa64704a48c54545857e17f4542446d84964c8c3f88545103e11b23a8c6430ea109b61c1868f04d954662ba84849e2708948384f0faa320bca77ecf0f1dfa089478955858d2a1e12ac1c5590a9e13b2ab1c61b2ac5560615b8d8aaaf718ac3a453b3aaf6409c9d98f24aaf755ec1108227202555fe0a79254a4331d5ca4692250b32188c90c557d9e5a41e410c9030aaf73bfc10d8f0c83db0f94989804704b100ee1b281ed00750ea61c583a8aaf319d436654ed89861c8437b94ecaaef05342885575850a0bbaab9cfed0ec23fa2ab8cf2b1e5a1d84793556f838601b40e2556d86ca049405e81aeaad722ec8c4935caad3385473682291ced559e7368e57043a3852ab2c34704bd558e30e878aaac307fc1839066aa3318aca8c555f899215727e7c7611e6d0aae155834c8bdf17bc7e7555da10a3c64111901aaab70a1439482f0aab3019c0b442db90160b6a01dc03b04b1555e9dc940d0f09033603480ccaaab01a49455553a1c6437c35590e0a97b0e5ca5e55518e525232aa7c4cd220d553679694c920f1552e2c493d0a347146c8d1426b8fe6201c135877905ad530e2bc94c288c715ac2318768aa7b50348e891fb00e614428cfc2852a2a467c3ad953c82bb05740e0426984d20cd416a5549861e0c0c58355478c0a0bc2a93d5271a6946562cc9225291a070c0e2868b0e2204bc0619194aa8b0d543b355438e0650c2aa0c369227954fe33a93d8aa7b0a148cf838f0eba52c2a9dc70902460b0aa9cc6230e7954de3218448a97b1a7434d94bcaa6b195412555338c361772a98c67704b911de912869108ed48668d29218aa5f419c9a790a6aa5b0d0c130552b818609a2a94c6732435549e0ff8ca0aa4b4aac288552382a20fd42885521878611aaa8fc54b0aae1232a8ec1df29d1546e18189d2aa3301bc10855178eba08e41a6551586ca07bc38382bea5b3052496c55138cb208c4123551182864ed2a87c4bd24d5036e143919c81b3036c06c47c583c20af2254c4a90f89543685490b10ec242b2a85c5992321542608981250049541e40c87250d3249941cb823529c554161ba8377170d540ea2281c2aa030d941a382ab04b14a8e2df92a2a9ff189ca7ec073042153ee1818d20a9f307fc1819066a9ef0d1c19e80caa9eb0d1c19e82be81b3036401254f3821e0092a78c1c3235205a2a77cb071a6204cc5d554ed85121b8a95bd2b700692a1615f82c1009207da4bbc97312ee1772541ca83150a1772a75c659186d485614486f72429222e393888aa9d30a1c01254e78e0e1d22a5ec365233a46b414485dc8e731ce4a5e54e5a59e002402091d50891538e13b94dd04f5032e8d680cb069953861bb83731755537e0228fd2a9b30dd4a6c54dd80de4a2aa6dc6430da553661b98c68a9af0a241a654d587720eec22054d3869a46b411c85dca9a307bc12e54cf808e0f92a66c01b02d11b7e36f85dca99707fc83c52cf88964b3c22054c980d247eaa63d48d28e24892154c2a9069953162cc83990f15530e09481b6a9830acc12e54bf8d3a1772a5ec7330bb9528e2bc94a2a4e308e493854bb8dca13c2a5cc391069952de3f79432a6d30d9c9b44ad78cae2b5aa5ac12309e152ce1e984f0a9631774a57820705e120d63738834a95f1c8c39685dca95b207c3f854ab85020b02a50c3670365524634986970bb94e4e1c19392a7af52649eb548f8f2a523a085c033021552062159480a8430ef4a10468980161a22a2fc70928bd4f461c193d09f5f160ca4847fd897a1ff2013c411004d06a60308fae81ef06a407b54898b1a52829aec37f26b94f661b49488a51f15a49ec48b38c3e22ca269c421251d00d601a84d2a667019c99953f986b64fe29b4c57926d152a62b893be8ee701843b954a78716495aa41c36123010ab6156948280b317fc02c48cb809a232aa07c363281d4be621e92f890fb01dc43e41fb809a07eaa52c5930b5d484e8f9921304b1528e0d981b5012a476aa2fc2850252517aa50c3850ef9) (ReplayFast.packedGroup 6 0x441a8b6d023226a45b4b568037099a46f68de83d0ad5b408c8b6829b222942663a183aca10f447c10b90989e2b440c10b90869e0f01a41084efba242417c10b909a82ff3d9c7b28f431e0e3cd43cc8037042e3c541768efb02fe4b442038f4f2d5721f4b54c72f25554b4626692d0ad4f424c82b82231eb9415e82b876120b1424e88d876122314246849876121215a9682a8223222d5a8e8b884cd228944ee89d913f0ec244e27aecf5b1ebe1d847ae56a18ada4daab4fc56d2d3d4a062b792810b555a7e27585510b5d414682884072099540e1c59502ad3b15b48c552bfa89619fc3ae92beabb30a0caec56718e0659c2b4dc67329155a661b19528ad2f0bf41d15695872e1e12b3cc1e32045587630f83f89fef4a3c3758ff680df01bc90355bfacf2108c20b90b2ab7707cc0fa80090b7e4a2a90cc36f2431556e18a955aab3f0db4b0e558b86fa56faa88c5852b150ea61b083a882230444a88545f86ce517a9d2c56d2949131e1af87ce851f0a3c2635395ab3e4e52996c36b2749098e036826298c70dfc63147c98e1256ec09587c9265a13c208bc70907b2045c277569386f20dd41b98c6c925f072c4975127a24e3ccc79fcf3f08363d62b26c2bf0d4a0af27c4cf892c9a41bab48c35b0ecd23660e788d8ac970734b25568f82a604fab46c33905e55a2e5338a170a2e2852a9dc3212a75299e28e852314cd0a1e0878286ad133c8410c906cad0f3c74834821d213d5a162c285870b062fc2b41c5ff07c95a0602c94f4acff18b42ee567d808e0f82782c4831e0959ee176850aacf342e420590c6acef437c7918229214959d641183a2ace73c9478e84091e3d59c61b48774acdf0d0419c82beacdb046c0d2566583b25992154d3b3055239dc70a966b8442395aa61c36729851bf614486fca25f108c89756698a3a2f82b33d5090365449e893913708164542b32c1dd04b5449e20b8423224d598e2b185611a9559869848488850f1314143565fa3e60f743d185ff058559762f985f7057d534ea6983deacb715942b08d68acb3596458a851f1ac559662928517162d53ce2b185611451534e1b38125008e06baa67d02520de0864791545d8b865172a29c32103494c161b3951d05820afc0ec9508a29315f4242508d816a00927ebc5fd265d0a1e1438fd6a0ff16fca2946fd8dfa12fa08bc1170049414ea6283990a12070a81bc36529a5406619c878aa02b010ca794f33a292458420b8f549e2317ec1ee4f058bf6533a157c03d29e6023a154c2af05513c063ac828526093bf67828f111e02086c1138efc9e233c14114821f1df93c06780822120293c167828f11042e088c77e4f11a0fe08647994f05a06e406410e8f049e07414c781821b044e3c42781cf030442405a829d0531eb208648465657acae419c83882291e19595eb2b8f25043e3c6ab2bc221043a429ab2ac14d0a19594e2b285631aa559461b394e9a35a53a41a6564f80d603bab26c26721c54a4e05c9292ac97072c4775649a1c23dcc1229024923f24dc48f93f512a1591e83782cb1fc937062b285630ac23702b22c58309fd533600994ccac8715e49bd55bf8b1604e40de46f58dea56fa3f5d3fb0fd64f42a45c57729150a561ba858d0f2a1d541a8823127a2233446a91c50f4a20a4adc8295074559061bc837717e958fe19c8786a7c750c49f193f6ac7b17e434153a384be01249d150118d1e4042b1dc8cb2812498c244563983c640c2b1bc5770df21dc2b1ac7a5101158ce9e891b115ad58c68d88768ac5f0a0c3d2562d83c63302b15c14f040a0bd2b14d263268206baad4c5f10bf21d22a77d5a929dd589e1f084f08ffb15e43fe56258af206d2175c2eb06994ca600d828b2651588e2bc84ecac430e643ac836f235a486205ec0bd2bab04640d746e18732554413e816885d70bac37051a5871a575236fd1a50dbe1572b0fc1df0042005c0b282f8ac3b19eca38c6ff0edd036606c94708dc303fc37082908417082c17a561ba6c63722b0cd1fb299201cc0cd56178aee13aab0ac5f90e1d02fe2be8119017d463e8c7935cac270c2466f561186aa0bf4947919ba33648c2b07c1391039540e2cb9502ac1b4a3c6eb560b844241e23b2c35f26e9090e1ab824305360a543b25609a63a50243b75607814246dab02c36326e9580e1b19362ac03099c83c55ff86a20a9205fc0bf036157f61aa8768a6df4dbcaf955fb9e463c942098f1ea46718a491955f9820e50d2aefc5bf2bbd57de1be83851a6d1e9611883570f4957d61b087ceabe70d640f5527d8b9649f2a75c00b003604b2705c59b0ab937266c5944702590a5e8e287a5052e091a628cc511b96314c32d8e0a98a3314432b94ea98a33724628467d86da19f2ad4d5a9167d518e1b69462abe30db41a64d339a6634d2af7c2590c9257b62fe867eabd71c9c93c42d986020b629acc37b26b157a633a95bd0edd579e14682f0a4a30a0c15144c7898e1b8a3c0c37f0f021c4c09a9250abcb13b4277870507c1578e3758569020e4ef23c0c5890f0157861ac8ad6abbf170435355dd8e5e1d3aad0d5a1150d4d8e2bb9362abb737ac646868f1bcd576609a881cabaf0a2c17955d586be0eaa63ec37306f234da19bcc7d066d19e62bd8678a437195437287748cf319e4333c6ff0ed916de2bd921b0ee2199c33c85b6aba7)) (q (ReplayFast.packedGroup 6 0xa6c0958d43061e2ca2095c29b03ce1cfc3a186410bee18f42f885f521324fdcb5d852f22760b5c095830f19da33d428e887d16925a7c5ab487d8e7e17c42fa87430c8217dc31e909927ee5aec297913b03ce0b5c14d812b061e0c0c6768cf50a3a54ec6968dfb10fa1ca41428e012a2a1e44624914499eb37d4a9d8b5099db1464a1b8b50825704ac28c8d6e85af1cfc3a185f70c7a17d484c86410be24fdcb5d81e7053614bc89d8ce929ea0b0c2e385c50e5e0b5c09585230a4e35d458d858f032616bc2d9854b0a9a143403587b501ca027c15742d7860650dc16b4ce99e8a411c1118f428a5f0a6c3a185f70e7e19042f885f527ee5aec2978ce9080e10842668ced1ea23d9478496b5042e1cbc9558f1699db33b4034806b2112085c8274ceda3da4332674c73f0e8617dc84c861d0c7a17c42fa93f72d760a6c2978d5d19d21ca487487911bdd33a618184cb2d7a33a48ba96a320b25a9c10b9555212133a63ce87911a6634e4668c56f277d21f62fa85f1250114be29784070e7e1d0c32085f70c7a17c42fa909927ee5aec0f3829b02560c0c43e8d2d2a760b5a43ec73f0e8619042fb863d0be217d484c93f72d76079c14d812b061e1cbc3948285057e21f486887911c0254ec5ae452f8e7e1d0c2fb81e7286e1cfc3a186410bee18f42f885f521324fdcb5d81e7053604ac18182d70e520c3c2978b5c85af0c3c584412bacde359ca9d812b163601f41838d050e5e35bc2908f5d011e019c034957485370b5c39f87430be217d432085f70c7a42649fb96bb2126079c6a1829b1b2e32cc3c88d9f2126146c594d437165132ceaa7912285af1cfc3a186410bea17c49fb96bb2126187416b91032d810b5e88384070842447a14dc1e70e7e1d0c2fb81290585079e39f863d0bea42640f38cc305ae3344659829a99a313c4187811d15e932ce39f85f505ae5ac431e864103ce33443a185f127ee5aec8499117220610642109121222a3dec79c80e519b615d424642d78c7a079c84c8cc30e7e1d0c32085f10bea4fdcb5d8ce905ae32cc84984cd222d32ce6748cd1060632cc397872919da45fc28c852f8f2243a216bc63d0c82079c668909919861cfc2f893f72d760a6c1818cb30e5e1ca4676911919e90a6e31e864103ce5b0c66841e78e7e1d0c32085f70c7a17c42fa909927ee5aec2ef871106b20a6c6a183092126079c6cb86eb220a40f489184cf0f2236ac6cf87290e4e34341b98283054a1fec403882b05ae13e410c910d10f63cba0f3c30921260d6438884cb09e204142979105207a448c0f3879d0f220f3c6d58d9f10661ca44368d0d0a660a0c09a82a5282220aa297c4cb0612424c7bc8dd10ec241040f39235106621b46d1852b039e14ba6d1c4f11b46147c08e8b289ba30c24890879d1b475a7c6d1429b8e7e1d0c2fb863d0be217d484c93f72d763744b5c8f371ef2546479a82ff0536341482a872f2d893cd68499039083210840f191111e6a3094072825caa331d0c2fb85f10bea1cfc32093f72d763de430e87612a325adc84955198e7e18f42f8909927ee5aec17f829b1a0a1cbc8284f79a22e0a6c8268761208d3cde79b82ff1a0a1cbc3948d6f1afa54648ba878f1ef15b166b795198a3a3de6b4f8d749e6f5ac48498f79220a354421085752a323cdc072848cad731cfc3a185f506125b0439f87430be219042fa93f72d760c24849861d2d72440e39f87430be219042fa93f72d76424c30e87612206101c210910b07fa3cd2b5cd10722425ade20384212d7141462fa85f10bee4164826905120be108443d96b6ad8717d43a1873f2d83441439f87430be24fdcb5d9093080e1084b6051198a321e448ba4dd19ba21cfc3a186410c7a17c42fa909927ee5aec30e91192d86359c37596c505fe341439787291ade35f428c91750f1e4a046ba56c5a126101c210910d07fa3cbab61c73f0e8618f42f885f5213219049fb96bb223218741849093080e1084b6096b92242442c79a879110f61c9c8bf56c18e7e1d0c320861d221a0ff479b56b98ec2447e79c910f87fa443a88cd6c11ace0c24824d1172209374639f87430bee18f42f885f521324fdcb5d90491ace36fc1848f792126374488bd1070ec2440a849d093222d374639f87430be217d47bc863d27ee5aec20c840708423dec890910b1e6a1e4443d87271ba13dee3b084651e7244540728f7a9ef3447c88c91050832108423291131e6e03947bc50498dd64124b6083c31aa20c243c891191ba21464b5c56c18dd644ec882851906120bfc6b7872f1a095afe3cb8cf49ba337441e18e00ad7b34b41e18d1690fb0ce419d850910fa0bba797cf2f099a3cdab5dc63d1bd95ab62b684eaa28f3c742038f1ea13b078c186901ca0af415c10b9090a09345d48329123228e146410b83c3080e371c84e96a922bd3d16b5687611e8a41241119104ad731c9c6e356adad5a3d1a6cfcdab0e4e367ab5ad6b52d6e085c7e7cfcf1e715ade78587611e115ad6b5a87612aba3d1c43e84071ea55ad67a28f17080e21f47a856b386c25892b58c5570a9a13aa624cc490cba36fa8bfccf50dd63802843d6a322fd4176843905cad5f088c81447df806e085cb57909d0fbe13348f883d0ad5f075410b829b2139422e828908b042e443a940c4ad250146f601b84cd053646f2b56d04d0446) (q (ReplayFast.packedGroup 6 0x21d412f4b219642107c73a4b21985a100c5908e2100d6412c6168b211c42100c035803f0776076462581f91cc6313c75b84191d75313e0eb8293011e05bc1d8834b0ab6038c0728e391c5e027c02d8025055e03cc7208007099e3aea616c1d90bee30b2590c4211d75278e25a89e295872cac590865d1585312e3ae875b077659fa624c6b31cf530c62128e1e985f17842f18ed31d7251e47574c2d8eba1d6c1dd95d29857397c72d8e5d28f2399260acebb082e387a606cc0d1c3e3aac2058e9a981b303470c84151d29303620384211c35301e395850a978b2f1420484131d352f16755841f1d292f0e3ae875b03b20ee430185dc8793179c266845f07912d5e305860d1cb92ca635486a2914b0d8c3b8487d8bfe5a723f0c79727b51f7e18f92448fbb0d840d743f189ee185438d406180c213f41f847a98eb252f2309c3690ae244f22efc38d0f0d16e62c9838b038514be15a91e089e7019c01e84f28a0f141c9b84509aaba0874284412b8256453c896841922a91416874850521a1142610b8f0a8a0b101c860412b825644fc202916282570f9c206812a85af02e424441e7aa3627da0f2c21720f107562458557278105fe8848407220104ae89a8407229d00ae01585f50be217dc3a1873f03aa05fc0958ce903ca1084ab841e5ad4e5a947ae412b82fe075409590990be217dc39f861d03ca079c28295550e520b5a282d05720aa085c84742d78f361e346b041e7a1d207962fa81e52182075409581e70cb2195c0f2817f005617d42fb86410bbe1d0c39f861d0832101c8b682d70e5e555484587df2036142403580e50f6a4b2c43e8f6b1f023f6402f906300620b2c133861307a21f8410142d7880e177c43d9051237a457a0f3c1e5005617d42f885f70e8618748a28efb080e01a4945915d0e5e21ea0f2c1d5025642642fa85f10bee1d0c39f861d0f1a1e6c0f281e7208e3c54176806925163fec39787291ae621ec27c912a83cf1d8485f41e583aa00ac39f840703ca1d8486686410c3a0ff20f2c02b080e17c42fb87430e7e07948ad87a920b90796015840703aa04ac3cd878d0f320b5c2f884cd219242642fa863d0e7e21ec39385051c1a5ab46b5417f83aa00ac09585f50be217dc32087430e7e424c824842102fe0794015873f0e8617c484985f52092101c320861d221d079639f87430c8217dc2f885f502560754849802b209210840bf8407083218740f283fd221507963b0911316ae44320bfcfcf02fd075616b81d52132357a0eac2d7005604ac2fa85f10bee1d0c0f281d503ce0c24181830f181a3054568953b0e5e1ca46258c4f18b214643ca90e883cf2f0c84f90a50b72101c5ab90a083ab04ac16b802b0bea17c42fb87430e7e4db412e88a503aa03945e141d58be21cfc2fb874326da079409582d7005617d42ef830906060c3c65a872f0e5233bc0f38795206243ec86090e90446133420381d50a3a3cb429787dc914b16e41848303196a1ca40f38795218243a420c90dc8b7342c485486b92145079e184830319ee079c69d41d5806e0752297c86d114a14b42dc84f510f6457a0f2c12b005617d42f885f70e8614bc594802b025617d42f885f70bbe1d0c39f81e521c242ec85496af080e085c79390c920e61ea6b54887a83cb07940f1865b048a301c5e287a90d72430420c90e88f53436c3d490b4980f2f0c1118f1d1e561ea61e887a90b712f165e280e51edd2f161e88833114a16e40728f7696532ca48189029203e1ae420384212046408477f8b5780d647ba594d059074240d243ed04d20ca133482c452f8bea1cfc29790e921f61334860452f8e7e1d0c2fa83a1214a0f3685684cd213d0b5e2f893f68537148c89f402ba13217c4320829b00564fdc6a2402b8e7e1d0c32085f70c7a17c42fa812b053600ac18482d7079a2ca429781e316ae21f43ca8cb322352d5eacf876d0ae230b2594c73f0e8619042fb863d0be217d4095829b00560f3416b8309165241043ca887d29161db42b88d9496531cfc3a186410bee18f42f885f502560a6c01582d70612078c594887d0f2a0f3a594d48b2b3e30aa43ecd0f0e5236b21e7c74321610f3618483cc85af187439f87430c8217dc31e85f10bea04ac14d802b06120b5c1e6c79f21610b5e18485c305ae522cacf876d0ae2365461681e30a5d0b5e16483091b4a0b5c39e8dad0f2a446c65996a11b310b5e6d293bf0ae6369206cc399038500ae2e085c70b8a0f343ca879f079e1ca416b802b19a64bfc667402b86061c9c39493d9058659bc6d28da10b221e24b4f8d9910fa2cac087811f0a5e00ac09c80d9178914be81e9033099a40d2015c52f165251fc797821900560bb484192d120f52ca67f984cd1ff121f609a851b206a14be7fa82ed28fe41f410c8f30879f36b49ec8cd4879b177c29783cf06060f3416b43cfa236448c8839041196600dc2dc87a9079d0f369ec87110e5e1ca41428da1079a36b4a8a8589061e0de46188c2e8a5f334ca45959f0cf233346038cc90cb6421a1e6d3d9286e2caa16bcd0f27b232aa14dc12b0e7e1d0c32085f70be217d484c829b1a7a332c184950c85370a6c69e40d981b23ea214dc2930bbe1e6ca1b829b06060c3c57e828506ce0afa14dd0492242410432b8659006e0f320f3c2852a2904ae84c863d0bee19043a1873f03ce) (ReplayFast.packedGroup 6 0x18ec1dd805b000e1d743ad81d91c42388c70c86250bba18047128609018e22448e583c91c3d1826710860d0c12384c7138077042655a22f0d1cb0bc118ee02d86af0d16195424881c71cde1b3c22f8db48bc3224406341798b4636f202dc05b018b007c738405b912e39bc739863b0bc205e402d86b5003e3aca02dc631003e016c73880c52ad1016e02d85e1818a385202dc1790bc2007c0038e1b00b6472c44886350c122d5c8f18eb08c7718c47398179003e001c03d865f0d1a18ec757854f0eae1564755844709d613343748d988d1b007c3c0465f8cbe1a34b35465f80f6197a31dc75b0eae18ea3c0c2291d091ba63b08eb2818b001c2aa834501891a362aa855928b1197e318956880b7007c74a8007075e3abc01a805b1c7d05e600f8e71185a39dc0ec8179189617f473c4179800e15541a28e5704423854062c43502f1007e062801f1ce50316003875d0eb61d640ec868d018a17dc30d865f0bb90316737878108be11840628ec904ae38ba062ce6f0f02118406282571c5103163468e6f0f021184374860b08be1f24354800701891f2600f81c7106a3b24374875d06960d143ac869f0d46189c13a46e98c0a38a472b822101be3852346ce7b003e071c73783e70dd21f24003868d106a3b2435984411b1d20d63ae87572bd91f2600f81c71cde1ba43e48e6f04ae1e042308e288f03007c0e383e7000e1e023e4c01f038e39bc37486ce8f0311046c046e9800e1d743ad81d90bee1ba42ee8a11144a117c321875d0eae19fc73c46e98bee1d743ab86370cfe39e4346c45f0d5e36d232fc69f0c8628421f6cebf04ae38b2168c64329a9007e00f8e771cde007c1f6875b0eae55a4168863b8c020aec15a95830e1d0b4600f8e7507da0f9c223860b000e153c2ac84eb1c2a1d5c3ac8e7d099a52046cc82d11b350fb619f854f01ca06d202dd389056617f402d9340855f395c10f8e6c83ef087473140c9801a00241728168818b38ec74f805d0bca031200fc75d0eb61d640ec85f703ee0abc25a84ab0966032431d85dd0d3e007c75f8ec107da3b1476387790d5a2a621f6c7570e7e3b1c76186ad0ec22a5200fc1d90eb61d742fb85dd003e490c2a780112b9a1f243ac869f00ae1d5c3c08a3b14ee0fb454a8a9914e62a0c266878f1d4d0fb630883b3000e1d5c32f868d07da296c52088d710721ba441a4a778eae3a8476884cd145229cc32b8a76947728ec76b873f1da928ee0ec875b0eba17dc2ee87570eb228ec39f8edd1da61ab454a8a990f1e2a0a51dd0f51db23a8c15d8e451dbe133c3568a728f030f9c2aa85590e2213dc2858a468cbf1d5c3ac8a3b154229ec32b8e9f1d7e133c2668e4305763b4a168c78d1d050abe2fb81d71cf6001c3ac82af0d920b44242cd930d1e363a157c2af000e03841a5855b067e153c3ab848d04be36446c08c290cba39e2168c2af000e11c406b8c7a855f001c2aa8345290907de0038555068a385421f817981c6521202dc34b067e016a064c75d0eae1b2433f4007819207dc5e1861d0c42570c2019309000e197c2aa8345069215640bc92ad02460bc428582af05a2389c20a8ec485a30b4470f8e171c2613dc0c782cd16090b4620a8e89043a3982157ce1b1cba087474241f7800e197c60641d78c364c820e3c55b0a9e121c12b848482f3153c2ac949a81930324003865f1c423ab420a8c148193197c00380c91c36104c70f40c9882e10ac755405b81ca097a003c65f00b62c84201865f000e016c4658bc323e60d2c032806900ce0cfc9c28e71019203ce7248555068a0d2c13a87590d46071c1a485591cee38cc72b8e7b0c3a0be428a92f08193103c739405b8cbe0d2c19f80e51ce2016c2048e6f1196515412f405b8cbe001c032806900ce016c0728e710696006419f80c91c9e4cc412f94551c96101c72640c99ce20d142aa81c70eba1d6c2ac81d901e6398c71885f70bba187428a80c91cd503ce719875d0eb607640dd80f304ce39dc73d85f72a6503ce1a2834b04ea15540e38aa51cee05e43ac83450aaa071c5c6875d0eb60d242ac81d90bee177430e82f90a2a2dec5c292f105a21e0202dc081000f00fc32f840306960cfc00383b90b8a17340fb8b2101ca097c5e294511d763ab42038e9c800f0d2c2ad8007185e0394071809e800f00fc201808f02de197c1a5833f068a0d242ac81d9004a03cc61780e501c630ac14982af0206065c0a295b12b26097cb0c94551cea30c472e8e2b1c6e3a5471f81d700b60ec426780069863101c7374c2f880600fc047865f0a9e156459095c327824c22590cb21185e3aac2028eb4985f10642038ea896433a5474b840d1d35197e201865f186200fc035808f07760d2c2ad81d916420394071809f004a30ac14392e498570d2c19f81f303f217f412f4b21912e39cc2128e74912f30b473b465f8cbe30b45908e9d03b2180c6258e6308064c248f995c3112e30ac7664897856a225a615c5590dca4aec1598897843a3a2a32fcb21080610a42158c2f0c6608a4110865f23ca396a32fc3bb07ce1d742ad85550a9e076402688cb0c06570c5e191f32612090462592330526189422c84cb185639647358e672616197c73488970dae51ca617cb2107ce100c74d95c326121c246174c31964238642018c2d1c4230c470e88cb0c060d2c19f9479189f))))) (q (q (q (ReplayFast.packedGroup 6 0xd24487852114f90d2628e8529121505fe0bf855908064e441a4450587164c62245d0c9204209147b8417f82fe27b221cc5cd091505fe2ad83bb077205fc31684390a0a18ec20383a1214118ee1d0909e8c5b18ec31644398806156400c92bd00223f542ad85cd0b8a0eec1dc86450e8a1d0c25b84f10a2210e231dc41f080e0eec863462d87760ee485c84132165188e1dc8623080e104c8a1462387760ee4896841f22b114161dd83b90a0918262c985730b5d181e863841f216505fe2ad817f083e0eec203841922960ee40958609074244220bfc3bb077204ac2ad86070c120e840bf4609802200642ac84030ab60eec1dc8fd5257a1d143a1851109e216cc21c460787760ee43039129084a4492303c413081a44c20bfc3bb077205fc20690fe8c0315240d9455b87760ee42ad85e18c0243122adc0110b8a156c0fc80190ab2100c04785cd07760ee43228321216e431485285e101ca51442578f730a0a0eb487083a108ca35222adc3bb218a0ee42ad8601a1be102485b455b877218042f084030b8a1734322855907720394a2884af04ba3dcc85b855b21c1180620185c50b9a156430080e528a25922300c3b90bc3434c20290b68ab711944b345598ab615641dd83b90baf42dc20590c489d7008c00883b9077e13ac09640618c2a01822adc559084210541dc83bb2165156679183bb0772451a297c40708263d0223ec70108f913ae2bc84ea89df0d7459344a98ba617342e285d709522a0c545878d152112a625487930f1e2a52254ca990f322a82251c47f236d122e2e2864488fb0ee41df96168877294c3cc8a5a8873299c53e851914d90b062ca82c087db0eec1dc8643011a111a1e4c64308810ebe1ca81c486930064008808e85c310642038f4885bf0d743ef42c187760efca3242b587320d741d542af944a125c52942a9a1ce13f47f2421fa3ce106c8dc41f785c20b7a0e3c6490c9a09ea0bcc5bf0b921a0a091c0692579045e1b0936081e756fcb3940c79e0a01640db40c586b619642b2876880cb47cc05d88ca80b7016c03280c5084a400c0dd8f94818b40040dd8f9280cb10342078f9a80b7016c0dd8f991f2e104c7c8405ba0123ffc2099006804f435411290a2803f15c44524007804e39cc02d801f2b86001c23d87092625016e00f95c3000e232c1a5833f0e124c4c23e825e800f007c00386032712153c2ac84ef261212ac9894007803e2f0c0039309087610e402d8e8b1c4255ec0fb405b803e001c984843908762f0c02d8e17043e55ec709405b803e001c9848439178608a402d874c800f007c5e195c30526001c26580c7087610e421680c51c2e3a2c7448e8d1d0a178c02b806500b63a3a062c01f018e10e421d8bc301e618ac08b82290189045e00f8bc30c5607dc71040f3803e031c21c81c6818f007c19f860311960d2ca3b8c4e818b087c709405b8c56088472c402780b6007c5e18027018a18ac15740c5804e031402d8631038e007a013c0c5004e007c301854f0ab20ebc06340c580b6007c30180270a264c4c5e180c50c561d741dc875b247a15542ac850b1892232c984863109520f22062c01f2626180c013930900b618c446580c5189212a472b8e75043e39b46ec83af271239f42688e3c818b39d400f86031786188c02d8631018a045c71e82bb27121d32062c01f0c06009c2898bc30c46016cae18293000e03cc0624117804e016c2688e7d01e70ebc15740c59cfa178c7388e571cfe02a603180658dae4a2445186ee80b7009c00f805b087a39da02dc027112e007c5e195c3119601348f9930900b60d2c19f80a9024613cc047806500d24e1407940a9867e0d2438482c080b7007c98491f3004e180c2ac83af02f1009e013805b112e39c202dc0271ce2076400f8603189618c402d402787ce124400f8bc32b86180c2a78559004e188422493092ad20ad406340278152007c5e180c51c2a39e473b82570c3638a473d80272ace4ab471e81871ce90316318801f00b7016cae140a9818a385400f88cb0caa0d2c19f825f2b860ee42a7855903b202ec05491f30106045c98941c7a406570a062c655018a124400f8bc3038e30b431286ce838f007c5e18637003e232c1a5833f04be01ec2488449017647ca062c07b0caa124400f8bc3018a225c15483ed0892071a1f6c5550ab2187428583c99cea39c473f84f71bc10aa63578e770c3639ea062c07b0caa124431880c5038f007c301855b0a9e15648f99309091655a42978179a7124aea062c63100f6124400f95c30c0607642248c4b0189031e9c484ee818b01ec02dc34b068a0aa4ab4401f80b6124400f807b018a30b4063844b23c9031e00f80c5185a59ac73b401f803e031c6168e70818f03140638e7702f239e41dd875d0eb607642fe85dd0c4a39ea0bcce6f0c0e016c35980070bca18d444891cb23ce05e42ad85550a9e15641f64179800e181c02d86b30bca18d4449884f0945031e1dd805b0922071c3ae875b0a9e15640ec863b018e0f2474e8ecb08be18942ee86011d9a3aec27584cd1d7612442aa854f0b5a05e21e4ce6f079201ac0ec8c4b0c024aac31691d525aa15542ac92c528d10f2602d845f0d6e19541dd8491038e001c3ae875b0a9e15640ec8e7b0c4a177430083c91cd2398427584cd0daa36fa1e4c60d1cfa39d42f083c8818f) (ReplayFast.packedGroup 6 0x1564526843b0ba6171434090f688fb0864113909681b3221c06c82171e2510e632c939285a3065c2884023a7fa008a0bfc58514c1008e2ac8a4d05a213ac16880230b9a17140bf84390da2191221cc5d30b8a1a0c1e4868682ff174c2e2817f08fa1a0a0bfd0d708720b4401186550d9605fc25444398caa008c36882d1087112a64b18a0b0cb62862168c2d10c46156425482d10ba617144b344a98ba617143418a4d0ab645a416084a88c47156452682d1055d11f601186d2877b18b433f43bbad12408a1a4c5690976041c7fb40d9a0ce086c8534023804615645264023928a1a341a486e901b2008c50a83b986de30a21a4c68d07720ef42ce894508fa2c9c374898111ba0e5452d86230b2e0b441a483ba8ef70e2c402447d8d1a11f2311c62312d616143bd85a888fb008c23e88e7aa863722346c5cd0ba6251406c86a711ce035c34688ec91cf17342e9894501b21a9c1dc80ef11ce0234476c17f08e1239e00c839514b650eca1c81bf0a92564ca3f921e8c470ee41de894501b2174c2e686230d4e13ac06b89a50c46240c2e685d3128a03643538395039e473c4f646238c46124c23883b905a22512346c3ed1289188e2d3896b077a2514345893713ce360c0e588cd11fa22f41e48361230228dc514928f063a26a2275ca25092628421dcc94501b2298427583bd128a1b143468a1f0d8e124434585850772360c469885b039a16a431189e28773161427583b9077a2514362868d143e1b1c248868b11ce23b4a2088f30efe234c42d85a90c460efc4f181cf11f123ce1bc837f138d23b624888dd12664fdca4c8623123d239e2c284eb07720ef44a286c50d1a287c248877b0b524da425a968a8ef71a2c43f918912c113ae1dc835d09d51a369fb8b2689d7251406c85d30b9a4d8435343b987721a344a28951077a299c59383b9143e251436384910d1616141bc877f119a234c45e885b0b52188c48784b5125d0ee650f89450d8a0ef406c868b09d6073c47e89190ac616141bc877f07724fdc48944eb943e25141de80d90d16299c593877b122623cc48c858507721dfc1bf933f11d90ee647383590772233445e928f0ece241c37284eb09e11dee50f89450d8e1dec31181cb126657d44f14933896a24ca3bdc77b0dd226823bdc3bd14ce2c9c50f89450d8e124406c868b0dd2280450383590b0a16a443f8881231222f43bd87670e221b943a34a67928a1b149fb48f9896a23e250fc94501b21ba44f68a1b8f2e29824c0c94501b2174c2e686a68dd3251406c8980877b2514257894505a2251406c83bd0dd205fc50d878f143d26062e985cd022e1a9a49ecf4713023d4a1dec945095e43741de83b9092224f48a443af81ae0eba52dc0d7038924f649e894509221ba44b5878f14b525ae4a2895181b2298249ec951128a19dc32a84910dd203645308a5b127a233445e85650ed20d6c4b5493d8d16360c49e4a17ac62360a4a8c94509221ba406c95f512a2285650a8aa10f3a281a50ac7970f1e28024a8c491128a1ba432a86772bea285452d856512a21da250ac9452bea036445d918914c21a2c2c289618efe0de44f6495186aa0d6c4b0494b877a0ee44a5491f92a215942d48881117a279c48f876b039a25824c0c4091ec5156e2ad8a951302196c51b49a5811a03ba4a2c5d30b9a251434f494b8afa299a1d2c361074925162ac8a4d0583008c00c82c1181a1664616494181ae3ea21ddc3bb11f124be4d28a1b251e285246ec92f11ba23ca497c1cf125d0eee28f8a16858305fc5488471058203642e985c507760ee4046844309564e444f389ed121e29cc0e689510cfe252c4a289410f32195c28b9170952303647d485d30b9a035c350922494e7174c2e28a9093cf279c0e6893692a325440e68a008bb70e349f0448d817246dc24640d996ae176c5368a7307da243c1608bc50b324864a4680d90e2204bc615879d14b530ae5088a25148e290424985831f5e471c9114a7394e630aa616c6e101b130ae01180191856501c0b48c2d01b224f2616c1cd16ad30ae2cc8c0c9853550cb0d4c158f3a55124bec39712f930365ab8bc5839a24f25e1c39904f92d5e9a889ec964f15942b18a3693930e4c2cc81c3291a0ba41d6498d8e861b523fac35d071a1fd21e4d4310dca4fdc33a836f1b16045c0828805075a57d49588371070e0becac0817f0792258c4c68a1f13922694499835704621d5414181a726490f261dd83b9096a0f22590c70929692a669498a91a73a259a487c11d121d2a2e33a93f6912719cc9fb43bf87760efc4494a7d86da19d43b74a7b86da4e2a53bc1e320391ba62bd86e894e709f41cc83bb004600641df870b0b2a1c9c0b1851494db0ef41dc857d095e299e05c848694a753047d54a3b8d064f92246c5d30b8a0ef41dc857d017212349bd8680946319d49f2497d8d3209ea4b3c68327ed243e1dc83bf2c4506de1b781b688bf3c8478e845f1e4d242e1cc83f291af15f4a0a48a595ae195c461884908d5228e142839329290c7618e83ac912f0d648d5928e9127165cb2a4891811a069241ac38b0fe91f7e32186d48f930e4caad47818b0a1f82374c3bd0772509a2acc5590b651a369c889ec8cbf5294238455989661562316c0c10d01156e2ad8a310cba25f22adc6570cb2259a154c2a9218915660bf8a108693)) (q (ReplayFast.packedGroup 6 0x22f43a98979070e1e944ac83c927fa272a3d2c8cd034e25e41b882830f4a4e4446fc1cb11bd24e64bc838b127120264bf88ff12f20e241c3838d07160dc44b98a8d128e274c4c889b5150e1bac5348283034e1d543d2880929062434098830103fe0b524bfc6e5286125e6686833f07552596517897f12f2195c4b24a33801e005c25a808e945f28bc549865b146528be32e8659145d343e816907504323caa686c361235933de0ec8fa499eb07648184ce9843a404a52ecf1b0432419a4d5c1d92046076c4c7d06d0436435247fc00f004226ac47f898f025a4d7a527c96f011d28860c2818d1dce3bcc10d8ee88307060c0c2818d031e3bb20c1ca211e62060c7784a21831606047e14171944205c40bb81811f4505c65108ef102e23be2510c185031a05ec772498f802e50142e7935323aa164c2d989ab0b8e003c4b793ad095a11c4047864507c203ca47fc8ff13d207244c749b99186231c3f788292b6e0cc41d1498f8ae611fc9df8a21137a248c9d6835525c2263c4dc4a218ae64efc1a88a4f1442295a527d3ad149d2886674898f89221e6c2568a2114ba24e443c93550d1e263a47fc9ab11fd33562ea85cf0f0e33543c14cd399ea334c52b4cf593fa27ec3c68a0299db078c82f4ce9a5c224e2537c56f25d526ae4d58a6f064627a2537d3ad0b9e171c0ed81d914de023432280d894df4eb42e785c703b6076477e896f0c8926ae4d5847f14ad26ae4d58609127128f61818998935728f418489aa947b33a41bb93ad14de0d541d18823117a2b5c4d58897147929be1aa83a3104622f44dc8897268e29bca4b8cec99d34eb46744a3d947a525c5104cef8ada4efa676c97927ea28ba674d08119a512c62d585cf002e12c48f542d98e260b6266ac3970d41334e3c8879b152d11fe2b8836f27ee16cc0da847f27ee17542e3939d275a1a0a667c2ff0612270a666c1532551332e2ca95ea99931d5c1b791ac85b30a0c16c46538cc233243c485490aa6473419e865299930ce41a191cd0a9a194a65ac73909c925865a08497165d14be13d896104e90b86adf912705c214bc79d4cb38bba28ec30d844099572c848f9953a98b30a1492a4c2d802600246164c4f8ea615a43e3454188d2150426b4c498b2616c2618c39501ae06fa617c7250d3a5a52616c593138e034c0e0445b88b6205a615c0cf002130361b08573266e30340d94c29838a55bc4b54a11898a055c28747378036005450847318e6e1cc42ee4c0d8b7229cca534b57846a2d5a5e2c23523b22d5e13a882d077e0962593c321033d2a862ca8782952b164c92b801103852a462bf93f728622934b1e49b18ae64d5a4b7c4b30b650b3e94692c50881095617294c884a3094412a834c85970b3c1659076859b3fbc1668fda811725bc0f189b0810b022c04280248937103c24d923b258d29ce04a8043002129b60e28a67867206d2530c3690e0656d24a5c5c9062a0a142e585bf1295296e2b8859306de06cc99b944724ae070c04a8010949b0db4a31959f239a19a42ee4a478e525272520c07107f528ee32486250bb9138691384e10e1d28de24481fb204528a63949208944b12ec2c18500943f163c96d488d911a4d4a3bac0471e0a0f942ff87749437192c04c8456802300448c64a198022540a50ac0112ccd284600893049417004481b4a0780225472500c01129d127b6008965093cf0044b1b49e3802240524e7c0112a111bd600886f482b700440ad49c780224b622dbc0110b6d26a60089598934b0044a5f47a980221ea2065c0110195268600894f688ef004423b49818022467a39cc0110e7125ae00894a292cf00449ca4481802212024b1c011293d2586008945a92a300449ef494b802252c24a2c011292124de00894ae92670044a22412180220482497c011285d1c36008870c8cc7004433146fb80221bea48fc01123b5246600893ce922700449eb42638022098a487c01125dd241e00892468df3004437c45dd80221772012c0110049240e2ca87270f0523f603592d291f30c5490048f3897623b62b48ff6917301041ef47e188f6461a374c6212aa918b602b8415260113a603485bf042100de01b84e88c3b3794645868f1bc112162428c7a8b9b03f48d48339036515661a3833d0579013602688cb207e3eb2275c61d00561912246c1e3049102ae00880ab21190fb600880b111710abeb2c82ae877f00442fe945a8583003493642af9aca35b428d8b1882ff0c4c830414b832e1d3a00cc35127a500462ac8a4d00322f14008401980220b0450d862d077e291c157862d058205fc00885cd003229843f0935d0e22273c18d943b0296035c10882f4855f0b04374848d11a6216c275862d02fe53cc1f682af0b52145c52044eb8c5a0b041df817f0dd21234a7984eb2d1616a2246ca6d0919237606b943a910f215c42346e9921e18b2365c0d7072a4762275c491129613aa346c597075d17962c88782843f179410f462d8ab218b45264011802227b2316c0111206073c4f6462387261e222e9c67f04b917162bf93e48ab716149e840239f1e580487c401180460d7c2e28011075a0eac18f834303f2128e05b8258887712d4a6d43c98f1e4fd2011c5d30b8a10ec1e4857f147610ec2bf93e50046128c21dc43b004612d4afa88ec88774ff421d44a9a1525abc793443b8ab6) (q (ReplayFast.packedGroup 6 0x2a4c3be88e312aa017c08592871256128c10c898913861e944ae4219839a248448d87a513a5017e0ec81df0f5500d601981db03b2017c7dc902520de3f9410c82171e4642943778745080610f421b90e5216e431401a874321cd017e01981db001e005c0ec805f1f4a3ec410c82171dd63ecc3a28743058a384c321808f06364eb42d289d280bf00cc0ec84d11f920a7402f82cb8e8a40b202fc17501ea1d0c0ec81db2026017c97d902f0c2e1b5c3e8429d83b23f240ba901d05960b0c816829d114d134601984d10bde0b2c0ba81891fbd17be0ec82c30bde0a7c453c8ff02150b2e0ed873f05ea0b2c47489c313b22a0c3ce89d28bdf076c83a82172159134601981db03b213442f788a70e8a343a453c6e5053e077c0ec88a70f562392453c3211506042a2f7c175030e3bd2162c1df03b22a4c66988ff0b2258fc16244d18066077c0ec86ef087a17bc372829f09a213c44d787ab86ce0b122f7c6ef087a100c3a286431fda42fc4fd81750bdd1bbe2e785c7001e005c00e8645011e1d143a193ad06421df4471948d12560374085829f1f1a06ec7f6410b933a26f43ce89b48067076c007801703b23f0481889dd03ca55f401987450e8643ec87e90e9053e13442f686d70dde22a445387ab23e2385c0478fd502de3fc407a810a9c2f100c21e92352181384e0ed8fb11f7e0b4c7cf49738e4e531246cc8d912e52a3625580f092ab0e4c4aa494d8b661df24a3c1e3054d236646c894d128d079e18181e70f3a27624a6c9732c960724486405b80b611c2495c92b129a1e744a34a8786ce4a4a247ca87091e26d2541d41711fd09b6118826c9013202423f8cd294c30c8453049558e161ca4aa88954901317542e785c70bb220244fb8a8d0f2a2a0a549c5d50b9e171c2ec89fb13ee2a1c3cd8a8293234b5c0d748d9ac9623624b9c92b2c9627da284c509210a410410c8f38924324840e68990923725cc48d49fd86b64fd432e9376913b196444e49fb952627ec3cc89fc95271e743cf8a929c030c0c18788e89bf70dac8d6477d8efa56826e8c56527024a3a501c8c1118e1ffc41493e88efb1df4501878f13f929760ed81d914ba40726d1c6f51b4536ae465804909e1368e2bc891f23153686955967a8f074ee4a0687829b3f1b4c32486d48d4b10bc35246018c02070a6cdc28b281536662e886828aef1c8c14682f2897f15dc380948b0cda19843b88747067618dc25f85dc9b2f19748064d9586de1dba533c1c1037e15245334773801a00240b440358ee64a0c01a48b7807e22da6c9c7970f1e2c726c7d5c30911009e0139022978b0e3c11a8275040a1d5c1b68bc52b9e24625e2c36d0eae0e3c11a9205178935d604681a29a8b499418d87290d221a5437a874a93530c544d44ccda9324cb2512c517144909460038250906b0d7441a4cc986025762247c369091d156e3c9855a94b70c6c6664a118b2e284250dccc914b51cde006873691470c5445149a18686268223cc4791435350e2fb95c89897076c625466b8cd649c269dc435259934ce0038e52818b1e640624d2d86f6465214bc357052d090e122824284d70dfc1354d0daade53c214ac1a7052926a61c789a8942b0d9c50a4cf586f64042667c35b2a25260618a8980985716648294c15a6d2534a4d0c34b13411cc62ca87310f0d2a7614686e2871b0e3413e4a99a50a30ac7d44a97898213b24aac1df03b625524ccc36d133129be05d9530947b1d5caf84a2f872e0d32251c36b094525ce0e6897293af275c4e1879b13b1123e0ef81d9091d277e141960e93bb076c67a9079043643c24e5ccc9067217542e38a98937f0bf414195fe933319d4b3248e383b60774471499793de148c4ef4809932e20244fd49978f3e1e4c5014995999e28f44ce49878d8a09e24c1c31b2b8d25e62b8924891c70e5c47149598f1e4d724aad61f06360bc249cc58f002e00845e181630a1e14442a584b119a9249e2568a6e924712dc95949158506578a488c5651829239e7af900f02e63f1a471c69904ed237e2c2877e90131e5c54b477d8f3a1e5c54e42cd8eb20e648d641b78afe06da165c77d05960b347ef42cb85a60b2c833477da15e0b2c7f742a3a6ce0a8a0f2c1db03b240c40f290b085470a8c4bc8389071a23fc471877d130625544b9878f03fe239a3bec8e312f20e241c6877d101226fa3bec2a306b6238c47f877d12f20e24488898713220a0c0f182ff2366237a488c8e311fe0a8c0ff87a5136a1e3c473c1db20f1238e47f82a312f20e1c1c681d912b227744cc89d303c61e3c81848df8aca1e3cb4842a392f20e241c3838b0546246c49189270f4a2482151c97907120e1c1c682a3137e260c4ee8809932e1e960ed81d903fe078c80942a392f20e24151899527220e2447181cb08fe2642151c021054626f49c896031b910a8e3aa877d12f20e1c1b8802111fe4e443d2880905462444b0188e685470a0c18082a29013237c4b942a384620a8a3d2ca2f13a50a8e1ab81a710261fec0f182a28efb25e41c5897f10121df44a681cb272224423bec80912f20e3449c877d2722072c48a477d927220244bc877d27220e240e588e28efb20243c789390b0e25e41c3838b06e2005c01087a50efa4e440b189cb145f072c47449cb83b641e41698ff08f4b24e440487a52722072c47247a5919a) (ReplayFast.packedGroup 6 0x44747b1821d212d236646c91430816456246cc423082e44b23e3c3b5076e1f1a458d66f2ae904f61f6813d013d22a608683ec914f085c836486f80d610dc95e48098b261f460ad81c28f5711ec78847a586a60e8a2e6c5cd0ab91df632a93f68e73508c79646638ee63f52272c4e50cc51be637c8da70f3236b2398d4c508e11c362b482ff0df70a0c9f646f98f261e346d246f5a73a36a40bc93f68ddf035c13c46df90de22c2331d4c51542059a2f7c5f90c9600ca007c00f1b4512fe00784be8bdb003c5e245dd801e1cc22ecc00f1a8917560078a988b9f003c53945c7801e30b22dbc00f1969021600780848b5b003c51d45ab801e32ca2c8c00f149913f60078a9089a3003c54a44b1801e252a247c00f185112060078c0c87db003c1f640ab801e02aa008c00f002111fe0078a1888ef003c50a43cf801e1b7a1e6c00f13cd0eee00789e2860f003c4e742e3801e1bd20adc00f02b50b3600789c6858b003c2db42b1801e26a2151c00f13490a76007847684c7003c4c04219801e1ce20f3c00f12d50796007848083bf003c4b141dd801e25420edc00f1289076600789368327003c4994121801e04820afc00f125d042e007870c8153003c331408b801e1bea02fc00f123d016e0078918806f003c1314035801e1be2019c00f0bb900960078024804315bc2d68553292e02e49be8926803b06bc0d88339002f15240e1400f803a272c01b801d13320a8c019847f13ee008400b8035001e023c02d899712ba077c530899d03c60764812405b8b8e003c380969b2c4d00de010801d13320a8c019895d006a023401b88ef133a078c67b8107164627ba010c01d006a003c010805b011a00dc591812c80b7007423f8999054600cc4fb895d006a003c00b81df011e4af4530899d03c607640f285a5204900ce00e847f13321d7c2ea85cf0b8e17640ec803303ca0e8480e90a50b4a123c0f189768067007401a80330332362a019c01d006a003c00b808f006e190c4ee8017001e023c3218a3308fe016c019890c80b7169c4d5403388fe2c8c4da800f004204b45348107006500deaa1801c806b007423f81d903b64eccabe801d13320a8ca1893f70e8a1b2452e83bb0b4e0e844fb403383b607647d28fb104363eea00ec01d054607740ec84a2803b007401b803303b6076401a89550e4e022c02d8a9302164ecc0cc8325056e1d1a02dc72712aa23fc1908938806b007401b80330b9e171c0ed800f0042076402f805b19a62774abe80350e8a191421e812d0af24daa02fc01d00660c6c190808b11fe1df202dc01d0066076c00b81d900b64ecc4ee92bd24c21df202dc01d006e016c01981db002e00840ec87430c864af4abe877d11fe163c18a81630a2215cc258401d83b607640f280d9003a1df40af8808803b00dc02d80330b2a1c9c66a895503b6076406c800f002e190c00e805f011e297200ec017003a09f41cb80dd0b9e076c0ec80d90c8647ac48186c70e4e14440c980ee80bf380402f89c2806f290c01085d9006e23fc019805b01520c5401a9475025213242b982b10b9e005c8ea85d50b8e003c0ee81d9003a4a4c25194210d0e079c4b28923096e25320f3c5cf0bb239e47f490c90aba13f42c8873d21e900de05485cf002e475402d803303b6076401b93b30332236201bc0330b9e171c0ed81d90e8a1d0c0858a930c8a40c483c957d0116434487d90fd21d2100c30c843d059213dc01b90c0821700cc0ed801703b2190c95e957d1492295c3ce89e88153173c00b91d500b6076c0ec81e501b202a408582190efa25540f389e88433076c00b802103b2057c6698a4702da275cb23830313e613e47e482171fb5057e321815e8217016c0198a5d26663f7c2e7801723aa02a40ed81d901b20794085815f0c86429427c8cd303b6076406c8a5d02be429421e843f0c86164466a85ab0e7e15b41e68a6282bf173c2e393ad0c89042e00b801d0efa2a4c49588e301ba06ec7c1405b8066076c0ec805b03ca0364304877d1526255432189e903ce297427992868153076c0ec902120d6085c850405f860e23ba02dc03300b6017c045928719a64eb43be408b83b60764abe803503320c9202fc1db03be0c54aa8839111fe0be43be874313b9016e01981db002e00840ec81950dc2016c18a82e305d2057c47f877d1d0640c44ee957d21fa37ec43d808b21d213dc868405b8042005c01981950dc20c9401a86090ef900d615b829305f6076c00b81d9206241e44ee957d079e43ec2f692bd087a10dc87e90e90806430486884cd015100ce0ed801700420764019803500b62a4c3be895500be0ce413e816d02d2523408581970e864eca085c1db03b2036439f82c3132a40742f78fb280bf255447181db002e00840ec82cd02c605b4481805f132a042c06c90a50d8e29242d190a28217005c00e80dd03b607640cb93b30d8e03ba02fc1df03b20c8415e405b806a00cc00b802111fe016c190831502c61b849d6880880b723fc0ef81d906ce0af201ac1d903b600d49d980d90066173c2e380170bb2007402f874102162a4c3be88e312aa523449580dd04321c3c1928ccb23aa50a404680e500b508660ed81d901b20c8446c410b83b6076401a80d92766003c00b810a80bf00d40ec81db27660364007801700be042e47f8321149d017e0ec803303ba)))) (q (q (ReplayFast.packedGroup 6 0x46408683a9129e2a2453a8989132a135c7d489db10a62a7c42f87132c890ea62ef810d023204141d883b7076a1d4c49084d710a6216442e885f10921ecc1d480a1016e218449a89271239218605b80a70142007c4c482cd2592265c2a3886114590ea608d810d0232041400f8981129226dc4ca89290dd627540ca89bf075227e24c0c11b021a046408283b3144a04bc49489810f3a1e3c49685db12a524a64c48a669243007c535893f131226547d489d1125229e438988668bbf007c1db83b30bbe29ac53a893f144e160c49087dd035e00744f8836b025e1e744b6850110ca4fd2490c0b1014e24844cb45df803e177c5448a2d1292266c05880a710c224844fc499b803e0ec41db8b25035e26dc1b586eb12ea264e26a923727f1218600f83b1076a028405880a7016e0b344ba8c310cba264c23794ad2865177e2ef8a590b060edc1d98997164a06bc1b5899b10c21404097801d125a24943ce893893370ec41db8855117a135437589a7133e255c3ce93f4932f028405880a7016e247c1669287144625a44b2c3b1076a1974237884911864fd41e4879d1409247e1d883b5125a247449a879d123d177e1d883b707660ed497a87dd0a92028405880a7016e24844a7891d126a197423788431092217c461964507921c442ef895292430b3400b43178ae224c418b899714b225944cc83b1076e46dc6c585b9020a22a426b892110a5265e4cb89310ae225944cc831702de0ec41da8a7512aa46dc6c585b9014222a449088430efa11ba490c58b034e0edc1d983b510be205c4908500932f24c42b88965132e26662b08563144d265e2b8893112ca0c5c0b7899710a629641d883b71b16041426b81cd11fd265e4b283170b16069c1db83b3076a217c40b8501132e46dc4b54997932e362c4b54997915224842dc8a5892430ec41d9892092cb0c5c2c581a7003e0ec41db83b3076a2a245358a2d236e362c2dc85671152041426b885310be205c28089219d2606ec0388e34862f162c0d3801f07620edc1da8753062e466459294990abe028440b8843063a151c0e68975124e28b22a3c3b1076a257c49389e4862f1d7c3a9858b034e25dc6e0896512420d8409c83170a8e4dd44cd431786c20c5c4e84977803e29ac2a389b6926315c42be949727fa02e48cc81b5236e235c05f833b067204343ba8133020a25dc498892d0f3a26023bac1b5067226240df8a6d02921dd4166498981a626224cad43b06522626067802493030edc49f88ed124924c62c1810507620edc1d9894f14ea27fc2ea856109ae2a7c49888530eaa219c42f87110e2614044ed812f06360bca4bbc58312ca25ae0e689fe92cb069c0e689f10a8e267a49cc5691271151e3a983b1076e0ed42b486eb0a8d24ae1d883b7076a15844954963859a4a1a2b8c571120124ce19483910af206fc0e281550aa60fb409e88468653034c19448678b060edc1d9964510ce1eb4199918492631e743cb8a9e925329d43c78a788ae304cc0e58570924f197423748e98b32123a472c65f1f51211e02f92a48eeb154c09e465f81a6249a247c3610716123a2dcc36f0afe1dd40db804b00b20f942fd8d94802f0e2c00b92f48ae324ecafa8133039e27aa099ca4b003f007c8408a5e80430ec41db83b512c5007e00f93fd0041007e4b2896b0b122394010813312de007c2b885b9141214642b98481125224d447488fa8b7325944b58021026625bc1d883b70cbe069c2dc884710ae15cc24092f51262041428c84d68b73239401083b1076a16e232fc96512d6239401083b1076a24cc42185b9a6b611a22b8c02107620ed451a933b090202844a78469034e24cc421401f92d62394099896f0ae2007c28c865e803f008400f86e5281e19542c4813307620edc1d983b509aa214c42c885f1266212428081a708ce04bc2dc893492cb04cc2b4856714b2288c6c285b29253008409983b1076e0ecc97a8361020a0c5c26b885310be24cc27f81a70e2624a2499c3b7076a1d542c48816826704cc51f8cef14bd219e1db83b3126504ce010848112d625944b783b7076604cc498893f26d20d84a41892526ea236c4948521026a0dfc16c91c30a0104ce0999483147d04ce1c2896b12ca25bc1db83b3120228fc507813306c21484280936926ea219c4d689cd10220b624b5c9b1148925964d885890b1a12044a149638ace2576234888709ad008601089ea92ab289ca4188fa929b0ec41da856b278a4fd2490c3b7076624824a5cfa90bd630aa493c0cf00be235a1edc58f24f10486090802507b613b2010c92712de25344a58a23017e00824a8c6d10de6076a4a6c90112964b840e4893a9297249c2568a22928b0fe41fd85bf00120f8249cc3b1076e4a3c49bc6eb2471249e49393ad14a124ce3e39316925f4a1c68694cd242d24ae91584d6924f249c4918a5927ee1954a1886e5124e0ec41db83b5164628fc2b38467108e215cac384dc92470ec41da8922924f25bc24a8a0e92470d542b586570f364f1456b49218f8e2184280491fa7ea197448dc8c3109211ba48cc571294924366d48a2a91ff23c49f989f091d3162c0d383b7076a146c627886111d115be4f5838d1489129e2b784a691df02340ce473b8e7614422a3d3650a8d23a61db83b302661402472c4910b6514de2cb939e89b7136c29b84de91c7) (ReplayFast.packedGroup 6 0xcb432b8655004211643a983b1076e0ed445d88c3102e212423480a128522c941f98ea504c350a4989826087e729e44e084dd1309098659281a70aca09841f9891d124a13761b5940109b90fce28b839907e626cc53f829d0dd617fc76d4261a85225b449f836b04c24a1c0d7823702320b32490c32105851dd6023924e89bb0ec41db86eb251e48dc26e46f193661c9c3a3456f8d220792042c56f010a242c3788587071a24b2378c90b0b2a15943a983b1076e0ed41c689f113ca24b42be8899034e267c40b87270dd6214c26e81052c7e06ca042c56f1472281453c857d017e470429192f5015e2874086808506465074012456f89c2176c540851714f104ce00e81330add162e5228517147d15be522856f0b16147428b878f0b464e4437881cd0eea246c0108111142625b405b808d123f12d40784111a3ba4604a1481111239246e513893511ef4604a14811186760ce405880a702211dd63c78a230042248c4bd964314e11bc64f889e523ba00844af458b8a3e24022b7ca450a3a145c28f93fd0172162c2b781cd13e250a4478458ba5260ce405c8547120a23dc32f84ab0de248722a3c8d7017215f42a3456f8a6e50a446d4547817e04343ba432d87620edc1da84671092230c19687688a6f250c28b893e89c327d428b89f0826704cc3c785850aca1d4c1db83b509c24604a878339069e1b941f985370ecd1386099801d147e25dc27045379176205c0d3893a8a0b046c1438b2507da0544040819c89c3148c238808d2722138408d8287164a06740a883ec89c31e3c2c285650ea60edc1da8333102e22ec947899f039a2492199c3b1076e0ccc0d38925125a4a3c37588c110ae137408281a505f6225a23fc1cd12ee24fa099c01d120214a42928133147d11be2928a3e8267072c099858b127504ce3af8133068a073c4f043458b2e4da425e8579068a462c0d984ed03621c1419c833f07b213840e1809903250d162cb84bd022a049c18b8fcd032600941fa8536862f165c25e8579038207145368193068a4b0a099c1cf1259008632e894c803b0c5c2b7813300422914237801c863b0dac9cd401d8a0a240446b85650f1e16143aa83b7076a007423f81a7039a205c45d831d069e0dac1b0876912be19744f2431d8f1e007423f8565076a0edc2c28755034e205c45d8843039a235c0d79181014202dc2a3891b144e24e418e89a692370f244b4447f91ae15943c7891b035e028405b847f123d246e46b836106ce249c4928939127d00760a683f3287200741a08339130114163c785850eaa0414282892b0096253c490893912d6069c480811b021a246c492494f8af2045408e894e9257041449589210af21ff408a8127129f23c40e688db1263165c4c481c1126229b2495c3b11d3225aa490c9f1120a073408c810d127e246e4c494388a0b04142b285850eaa0edc1da93fd08fe069c40b896b117625541e4850512364e44482491b8ffa246a282d3fd00b2012c282950f1237590c4704505a7fa0f94989896d0bf602dc12e446f948a11bc0e5847f8aca0ec41da93fd0a0a1f7405080b7016211fa282d3fd0aca0ec41da85050142010c05b847f814e11fc49a891d0cba246c1e44505a37e24ec2bc85490f1e0e2c282956f019e0c1c490446f8f1e072c522877708de24e40e7892d133e165c1b385712526279449581b5035e153409289749257159405080b712ca257a237c46f1037073c4f8446f8eaa15940e5816f148a16141db83b5039e4da4496899f28821a34b218359138a262c4af837f06020a0c118881b064a3a1a010c317148a253c2b78133132e29644a485850eaa362c0828021034e072c4959603120900862c2875527fa24d42b18021236e02846c583b1076e0ed4a1893f700b21954752846e804346dc0508d8b020a169ca1880210e0224fa4cbc94f026627ac0e78900929f15bc0998317148a253c4cb811d020a16143aa81a7125628fa4cbcd8b14b1253e2c28755076225dc4a78d8b27e636a4082893f0b723a644954977829a0fcca1c8341067225dc00e8981836602c42a58103131125de08c810d131125d64c48929038a064c1a1809e92d70edc1da856924560ec41db856909ad25262cb8505071646dc6c585cf038524c60538192924f15e42b296430362028448f456f862e297c2b7801f149607345228727291a24ea491c497124524864d68939147d219e0a6811b164d21868cd93f48b17165c2474571898a055c08992f28a6b1a5448143a98e22523218bc9310ae2007c18b948327e647748c0942906760ce405880a702220ea429a8a350ac62a2229ac01f0aca15ac51643a98142007c1d883b7076a0ea45448a2d129225d43a981a70b161974237c817108611ba1d4c0a1076e0ed42c183a9034e25ac3a981cd102e210c2a344ff828a053c1f643a9932e253a088c11113120b340df43178ae224c418b83a9236e362ca2380a7021a14d427f8861127e58844c48995059a29e496489d10eaa27c4389879710cd21866c5810507620edc1d984d710a6217cb22893b0bbf362c08694472c42265452f8713139913fe6c5810d020a511c00f83b1076e0ecc535894909ae58844ca8853151e275442f85890e2613fa29ac01f133229ac2b38a2c8753007c1d4855f0a6a14ec6e0919912ee2a221d4c01f07620edc1d985df020a)) (q (ReplayFast.packedGroup 6 0x2b401949998f3a1e5c6f8499785c625924bdc97b0f3e1e5c3ce8e1093171e7c4c2c79d1bd926066ae87931ac125ee4bd878f0f2635ea4bdcd7d0f3235fa4baccff19f60f0c67c4971808211224b6c6d30da218dc0ee496b897a142c03a927892cb1c9c3a3864312c925a61bc83731761259625e85950e4e332c4afcaa12342142a4abc50f0a1605449654955a6120972387c70f0e8d052e0a5851092a7459c3559168929f08e412f494d8eb208d4517464f84be09740248906852316fc2e185c1052248a204ec64f013a115a4a1c16102b200922eec3990cca19c42ee493fad1e479452d493b92761ff249ec54b20b524ee9dd950e92730f9422346298c52238a15bc747056e1d3a155c0070555115622a8332926b0de41c18c62925b241c04f492b92562c3417e8af892570c141858cb691b3236449e49278a9a027a2f5d1e50bd62322492c4c30dc5131600d84c5269106de005812d036d24560a8891492470f0c69e49218ac2158c5e4491d8e8250c248dc6eb1791245e2499222922b051c012490d95761e3c55c49098f1e1e4c5fb490587ea110a480c147021a067a195c7270656144247fc25904ba17c49a148fb8a7a23b2478c8f116ba1e645af48f18f1e1e4c5ad48eb871a2d12474c301122923863c78d5e91b70d0cade481b855a4cac6ca85c31b31205e0fb85df03b609da404c4791c15086610c88188f8f0054004812c8f4f37d43c98df88f432d542928df88ccf006c07d930e885b10b413a46538d32194ca12854910321c9438f86f10216199a3a5d59f03c91bc60f296948b231bc46b787931ae50a8eacf859128c60a8c39296948e671e7c6f04717862a4182334c67b0cd200ca378c79f0f2e381a300c143021a180216dc2db119d19ae02c844a8b4315a42b58dba89bb0de426e43d587aa122205ec36b017900762d0801c8c5308a478c460387aa013a2efc75b240916f60818024897f0ddc25f401d803a16f22d0c01d0f4d167e00e87a08b17007438b453b8ad21bacaf94537888218a496744e1a62a1e8c450446f86ce11ba14bc8bd0ea657f4917853b052d13761ba8c9e897f0dcc5d4447f8f1e1e746b94251905a09645ab828d04a111be2b993370366010c1c88809012a495a234d581075910b607f807302d109a640387f306e607fc13443f387da5752197c629065d0ede2618032865f47542008071065d05ae39494070aa20ed40b592650d2a1a44085866700650ed6146946087670c84590953b0e12180c3a5875103ca32ac348866b11950ec625f866d0cc20cce395872100650cb64c481c484c30e4c399878a815b1a44329401fa78e26fa00ec01f003a292a010d1a7137d00760108a59015a0074130846f12010986056801d065a362c8db833309c222a4191808127aa0982199c32d0afe46648db8d8b02de02b400e83b107664e746d488a90b7202040a881a306464d0447f899f12be148c0f189e107ea410a196c0ad003a0ccc2c58d8b236e25dc454832d08fd0cce19985850eaa02b400e83b1076e0ecc1da83f3236e36a405089990b723a443e388170b460734466884308d214dc3c085df12190fce8db80a106de16842d181cd252616143aa83b1076e0ecc1da85b91d221f1c40b88cd10861e0423487112aee24d2199ca5f003a00840568a5904c2162c195c90327ee1894195432d8a460fd4238432b86de240c162815f0c9213f2130d3f707620ecc8db8f050b4a44b2099c3ed236d02b6010801d14b202b49f98900815b580c1b785790a3e073c0e594470b6a27d4498892c810b0f4c25596b1090d008600e8133010a008405682610a4a147c53c838d14c9098648b8905071a145c48440ad804202b448b88f1120a145c4848bc3039a236a088c2fd112d02b6292881a804316943af802106c20ec41d985a3015a245c1c689092bea4dd428e847111b623ac0b381391ffa4014216900a815b14a428f81cb015a250c1c68952815b23a405640218ebe168c01085290a3e073c0e589e113ea0d144964021922e23c40e688db2c862394470802111f502b650e83451501021609985650ea600741db83b50b3e169405682611176205c0d38085073a0cb408888990656148c2a38471011a0cca196c565076a0edc3a9801d0b3e04cc13088bb102e069c05684cb0659021600e8133015a0214a41949713c9098605685a50aca0984a419181023a0d3c3b386e52a1e0fcc4f289f5296614744f043f384c2132c05681cd065b525c48d4261815a169404281cd02222264195928f04c22702195c547127d098628b928f1366242c4924111947224d4513890b0a2e28aa056c5a30b4a167c2b2875307620edc1da845900420cb432a84dd124e02b440b884308d20284a148b2526260fcc4918517251e26cc4ab827d06d654b2056c9270b3e16942d184dd0aca0cb432b8655004211640d38111123a24e40d38111262616941308047015a0f942fa832b12c624fa195c5650b4a0cac3b386e50a2e4a3c378811b124124764b68985123a145c4858970924f167c2d285a30aca1d4c1d883b7076a249c0508469108624ac40b493994f2254c28b928f1502219c4e0492b87623a92493c59f0b4a168c26e8565065a195c01083b128522c941f989230a464a3c4d189bb096a44d2491d42912da0dac8d281af13e204640e6893f0bab0e642ea44dd8aca) (q (ReplayFast.packedGroup 6 0x27bc62d47cf8f9e09ac56d47cf839609ac5c043bd95c2072c5c48597129251042478571146232946358c9911d2317a135c26b168a09ac01183bd0f262d021dec26b0f9e4e741de84970ab61a3c46887b10d7e2b1a3e7c3bd04d6125c2c28b430cae4e4a1dec26b00462d02135c24f06c21f3c13583bc8ceb158c42d881f28050ef60e58bde874f0d8405b96430fba4dd45d88a33063e294ca809515077a1724107956084d7072c1278361004609ac484879327ee50c46c591b70caa1c0c9ba810501424e745cd8d230a722dca135c3a70b0a072c2b1824f273a09ac24b855b0d1e234446987b110b61afc2d485252c062db21d3c5850396158c127826b092e156c34788cf11a2234c40587b110b61afc2d4852502f6063c1d38b7516da2694991835916c50e9e1c1836126f602dcb2193750a921f745f38ba71352269438891ae84d7072c5ed8023849e008c1358adb1292072c5c0426b8046093cafa8adb0396093c0118361135a4d9c1d58b79068618e45b089af2c52078c50a90588047093c135836326ea16ac1d393f7236e19d43f2866d252203842d2953d004528ee0f190248fcb0e9c1b1937527ee46dc33a866d25220384a9e8f888f5f148c6e8426b849e57d412783ad06320bec9b3826b06c2473c1a186392c521f944868a3b15a62d7c5868af904621d4c1ad81ff05061eba51dc7550f1e2b445858af7046207fc14183570f5d1f96563903103c62bb2135c24f075a0c6417d936703960d848e7834306e218e44d7962908e2124c2948a3b00fa08ac5bb8bfb17622e7c118865d06b6078c3a982831ca21fda115c78f175e2e745ba81ff050608c40f1826b0fca08aa51dca3b16ee28745fd8bb1173e08c41ad88bb0ea60a0c7408812947716145ee876b16d528e6113954c946b124c2d44a3397f62fa45cf88e9176128c63c78793194928be8e7834326ce18e246dc3430c7119d69b3960302be0ee4a238d8b0c6e1cac00a92530da619a696585108c730d8405b84a327461f721d3c36314fa19d4a9f87df11b629f43798a310a92152cacf953f06c60e9caf486690472142c31c8625006526be25a89ae945b124c6c84a2b87061d54b174a278caa1f7a4d7c6430fbe41fc4d74a23a4a606ba50ecbfb27ea2dda50ccbf727ea2dca50acaa50a522df2509c67129a126ee32b865b15a125c632b865b16e915161a085448c7328c4abc854b0a9226ec49e45ad8c721b4a2d5d6030c8612d43ef843b0cda49f42d585ad12e20f92507c1cb171927ee3cf879d1b9d26963c696328cd30db43344837920e2692134c30304d102162ba808487e700341f94663832e198a1bfc79b13f50ae641b953c85570ae415543498a360d2216cc37f05b128264bd8e0c92d30ddc4b443b58e460ed2258c38f096126e61cc8d2c84871d4c12148b586a626e22d5c6490b550b6609a82d8911b15b444644fd82be13f2127c8b5049e27de0e781cd155d22d612788b5039e2cba45ac24f1262073c45a856313ee2b6a45ac7970f3a2f0c6f8424f916a093c4cbcd49068b124c69e424f93ca093c1a288b487634fd456043458b4e2c4ca208571068a279a1b4c9971205093e6a488b5092628242488d3d0762190c0af85b9049d022e1b4808b0ee1282645a8a059aba125c6a449ff8f2e2d124cbc5350d22265a4fdc6572bf90f1605b94c2803b0f1c1e2801c93f3161c5da49f58ac6158459846bf8cb61afa1d8c3b129151f7e25a87de9367196ca4748b5916a07340e78aaf116a073c56d88b5039e2cbc45a81cf126227d44d989f78b2e2d0c4fb831701a6033c0f38847067202c40c981c293ef15c4a2089f716020bf457649f790c22c045768b3b158e1bac141836b016e50049de49f58f2e1e745e18b5e93e70d4c91849e98b2e12f418b8fcd01a60384423486186aa218245ac8b513c90c5e2bc8597062e02c453649e79abe355c67e88e9197522d66a489e717862c4c4f48bc31ac216144f99643068a16746af8c1d116a14a43b549f38ae216144f8cd5f1aae32ec4f7c5251ba127a64f388e08ae3165c2b889e90162029c4c48193038127ae3a986eb06020a0c083854293d3165c2b881251252064c4c4892693cf24c44f2cb1313c7072c5da412586ce04940d749318b2e1d5c9fb857f236e511c23c85cd126127860e58bb293bb35443c98d5493b71a3c6ae4927838a0d0c4938a6c93b353b438380328ab345348b28409226500ee01f803d0ab200ea39cc73921611e0e2ca870b0f0520de906883705ca14424ebc2272061263e4c7902293ab01041f249d3a3e6484c12d473ba41a54f40a9873a93a317c4ae246a1a3fa1a8215dc2bb04b9273e59c81cb17a527369899680813f08dc04f494f808200f427646a1929e1a8239ac4c30e69272e0ac8d9a8e6b1cd454e49c795ea072c5cd49c5a04a41bc10d90de8cd31c8433449c38c4a301a4e0d07921e2086c81849bd8a96152460346698e561d0433448e38f1e373a3b7c0412d0518a647186291e72088484246698cd21dba4ddd27b0a1526de2df903a936b4d1412e49b38aca158c59b49af8da6367c35349ad971a1e3c5c549ab965a1e3c59541739f8a3d540b990069353152c49e937f0a15096612f85fd04b1269e102816125512696012805b013d268e8d995f2933f354c3c78d5491c323846b0499d8856107c79e499b8a6a) (ReplayFast.packedGroup 6 0x8c1b08a0f26ea059c9b3822b86c24dd408b851f239e0eb41b8962905f608acb01815f1b1618dc3e391fb1389150e14182310a8508ae0e589ad04562e7c5bb8bb103c604d47e4422b83961d543c7822b175e2e745ba817705b20a0c7239634941f0d849b39629039616945b78a3b172d27c66078c1f0e2604d47d749e7981e0b6460245458a8a4f624e3c6eb2bf10e9e1b580b7074e04940d7937b022615244c48a6692fb11fc6b84907951603dc51788e081ef073c07b4219815a086433691cc8e3b0dac05b871c8d3f1a5401940f781ee241cb1080f7120e3ea406780230d3e57d42cc83992ade4a1c3ac9225013a09c4a0387731a1a27b42bc89e6920f27949a880f68d3f241c34f80f72ada0d940e580b7035e17545da469f920e072c1b580f7004602dcb21939d035e1f1c4be92870d3e175407c803d134e28146ac858313e1269e32780f10ce2199436285b692fb2e3c5dc8bb706922efa483d1a501ed1c769438fa90ee600dc0d746bf8eb20e5c06d823506ca25f49db80d100b6515c500469f816e0dac94396430ee6288a07bc1cf01ed194611d8a508c3b0e5453645c581ae0ebc1948c310a92154c0aa813d08ed0e9e05b836b2ada460c0d783290a9e044c48394b8866b0d440f195b9066a0a8215ec71327190946039920681ef0af412883a71ac1007607b801c874f008c1b083a707164cfc1d28de50a3e171406b83af186249142a492f528fe1c7403986ef04ea194434f861b063e58a478145c58b06147c6f785c5236e0284622865b1926123c1ab954319c9171624b8c450ed637c21d3c56300465a1453984970b8a147c2d48881117a0e9c1c493a10396201450e43a7ad0a158c53984970b8a147c2d48881117a471450781cb074e18745bb91b70cb608c4050824b06ae550c5cf43a7a73a0e9a30ec1cb143917160e58bf084a30af42b180230b0a1714128861d092e356428f85a910fe46244d3461d9a4635bc9ae8713199204d44678cc30f5a4da48d18d6684a317142c282bd0ac6008c4f18329140a35746ac851f0b5221fc4409189117a156c63880d7186209440aa813314c917162c282bd0ac6008c0e5933f0b8a0e2c4e38497074a187428f85a910fe46249ae8c110ed62014692461d80464cfc15e81cb0b8a0e944e383610c3a035c1d78c31248a152497a947f0e3a03bc03986ef113e4a4418f9629299e063461e865b1e4d18761d289c7092e187452e88d10f621afc61e4a5d8ab6322a1d2c38b016e4dec3ee8549074a55bc38e81c2938f348c6f0935d0e26332409a88cf0f5a3ebc6ec936919c117162c285630046271c24b85c50a3e16a443f91890ab64d745bd838927422d943b58805175d171601189c706c229e45c28389248a4e84402831f16de17143428a5d172d29e624b85850ac6156c34788d111a61ec442d86bf0b522dbc292964317c1271e6918bed26ba1c4c6648135119e271c3d693691f5e2f9253ac0d714d529ce0e58bf894e34d7463242bd8c72358401186391ab229c415e80d7075e30c453585490ee64dec38b8a74857b008c31c8d5914e20af4539954319fa332465d4a7394e629d6532956b19f929ce1b580b72c864dec0d7854914ce034c067830713cd299e0e08345a8fe039a15eca7107220af43ab836f02be4e7453342bd94e229ac0678329004618e46ac851f287e29cc5328c71183a357c45d83830ed6462424883450efe190c34586cf20fe475453a8d57069232ec1b38315050a0c1c15e8257035d29d642380df089129ce53580cf06520e441b580b72c864dec0d78549060e070c929803d01e212444f84a6b872207140df854914d529c64f186398396008c1b09367239e57d41a186392c5229c428f90e894e32dbcb1c8b9694db035caca8c308e2f0dbc38b4a6b865224cc0aa83ed232e039c01e81b094d30dbcaa193630963511c2584a678772362c2e4866694cb357c9fa8c1c934f4d7467e4717aa864d8c258d2531b150bce06b933f18624d8419e959485571d3c17982f10c6e53f20f8c72f071e0d9c18a84b1050a53b438b89a70e3200cc0ac82b12b1e07c401282bf04760aaa531c0c518692986530879f0f262c7a530cb5d0f2e2c6a52fcbc31411252632d8d7a921316146b040239212165c1d78022921324244a48aae94bb58a452dc1e3205128ce0e68b12921307344a48909162528560938a3314292966261946094af295c613879f18ad295e3cb87931849294e5b9865d17ed171632a85c512e129461c7923e8b5b1a5c2d64a4f839627ba526c36b016e20b4525867e8413082413c4a4b86d608d405b8258949308d42514949839e2522522c36f0afe057c34b8637040e09e436980e10369290e1b58235016e098c2518259270e06ba4a4c1cb129128fe0938a33822a28c606880d5004909461c7836b046a02dc12891d8942b0e3c13c9443040a017a4f7c9ef0f2e1e7c5fc49ef977a1e4c5e049a98f2e1e7c6f74949976a242608b8022901722f41e447e5847a1a7a3e7c49717b5093e24b876a8047093c1c68022891f125c33a83bd8fe24fea135d5f517a5008e01195f5049d008e1358023165d09ae01181cb178d008e127802304d60ef45718ca703962e344a485710b2e51046548c61091e31b43cc88e919350ef61358023049e0ef43e78adb0b2e1e4c24b8585091e15c44a48c911912)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x333c0508243036a0d9c57640fb967e086414a8b3516222b1456c8b370eae0dbc8db8d8b295202840828b390f2a184c591943127ee1bd45758dc90dca1bfc379865501f64fc406582fd071e2bfa14acb4316822cfc5898ac7135a196c3ca875704320dbc8db8d8b014204143098b2328621bd45768dc90dca1bfc3798adb01f64fc406582fd071e2c0210ccb2f135a273c5ad8b1d15a22ae410c89bb06a6163414a87eb0db22bda4e7caaf139e2d043ca8b12939f273c563865b1681273e5638b411b0e23348e28b132c0e50ca4e4d46b13e526b65a294a91685267e34c88190e4a538a499c1fd04f124be0b38ff0920f2c043898b3c91c7002c11f48cf8c7a19c436a47178e2e0fe2089c3672942044c408c3ed0369201653481be874f15c41d347ad885a28f23d3d13122c210847ab42c7a3d60b1cb274717948218e2370cf252172108486f46398c4a479413c45b78d1e2d122c8c68f15b514969128bc30ae614922adc7270bc9086610c878d0f2a2c7210ccb1b0f222d6a0dbc56b06fd022e9fb866d151615fc056836f0eb20e4c0458219036d14962cc83990eb224ba263c63d00650af64fd8d4884db09b415e80ff01ee008c31c812904e71d641cc85990e3a4a1cab78fa9299a1dcc4f68271244909b607f82732c4209b2139c2bd01fe1d6407b802304da0e642cc8fa9039e57d413985791a1a027491242bd81fe554413642739a9a354c65c83491a95049694383291f5205541f68125131104a60e789e0811702b404585bf025109b607f80f7039e072c9a88bb284571964062925d091904a634a85b681ff03dc6dc80ff01ee008c2c2822b04e60af413681cf1a9a33ec28f8cc904d6362c65c84bb0252352a136c0f701fe09cc15e822b0b0a008c0e781cb1a9a35445d9851f236e511c1c8939d03ce029c5028c1b2cc6056c2d481bf186221fc0618c6f0fe609b2258c0f71a910e960f384b118610af63cb89dc84e708ac3bd80ff01ee008c15e83a504e61e4c0e58bce84e7161407b81cb04e50e960e58bca857b5814115c58501fe03dc011822b039e072c15e8d4d2ca62ecc6a983a519f64d7466481350e26233c65c87ad26d2468c6a543a58a3e35442c281e71a9628141a485a9197221fc2e291890ab631ba15ec0f701fe08ac2c28023057a4cfc2928db11b6e0e94263935d1a2514966e38d1726ba332409a8713119e336c3d69369234636fa263c8cd117a298a15ec1cb01ee03fc115858500462f2c99f827397464d7466481350e26233c5c887ad26d2468c5e4422b8f26238a07fc22b01fe158407b8b231b5d08ae07f8565045509ae9ae8135057908ae07b8db681ff03dc1158591045603fc07b8dd30f3a35540e5826a845703fc07b80230f2e1e3c0e586e10afe0dbc3b8827314f61b94115954116461dec65c8d4b143a57e42638cfa845703dc07f87970f1e072c370857f14f6008c13994470a4a2ecc38b822a8dc3267cafa8bd0898f0b64408885c81ff03dc07f84c70b23073c0e58d550ef62f4a263c0ff2a86131a292c4691765131e01180f7039e072c13984c7151628743bd8cfb199232e2263c1cb039e03dc5d98b91199220141c38ba284e72f2c3bd8d4c81ff073c07b80ff1aaa57d407b89ce81ff03dc07f93671a9103fe07b8023039603fc13984c72bea32e2263ccc9098e57d467d44c7a67e354c1a481e71a9509ce01180f7039603fc5d98b9106c233249ba8ba281ff3534afa8bca81ef073c07b8563004603fc13985250dc258842bf836f27ee50c426385912a824d8c32a86e51b1646dca23810524a602846ae8793198e35ac25d84d9273a30c442c8c2718f21fbc1ab93fa8dc3149407b85df01fe3574292d5f504e703fc2b1802304e614941b793f728621b942fc93510396362c5dc939d020a2d9c34186492a864d8c9328b8f176e2e841ab95f906020a0c9e6452584e603dc9a885250bbf1e646af452581fe09cc9a88d5c86e32ef43cc8bbe856b49943e494ff114509ce07f80f70a4a0ad4527827301ee4fdc32a836f0396362c8db8b77020a0284aa19375173e14e41b842b581ee03fc52780f7004609cc15a85630f2650c4372836f0396550cb018b9b17ca57e4429880726ea0b641b842b583960ad2292c0ff273a09ca263c51f0a4a1644b0187a686e32eb43c98bb0856b2fb43c98bf084e703dc13987930f3237c2139cded0f1e37ba07fc3710bbe58841b885df04e603dca468711244a524c2cc83990eb2158c01185a51f524a1cab7809d025e55443708d0d299a1dcc07f871d0af209c44f6834d069e0ad426388531976357c4e38d56898f217c7d78d56856b31d46108d71197e34046b1837b046227aa139c02301ee523491284c7056a3ea494389c9075a09cc3b9874303e616944e245df86e24d444f143cda6a22ed20dbc5b70d2a4ca41e6810b0bbe4ba40db823e8a870b8c3a3437181ee26b4afa8a0f1266241c4d695f501ee008c470875706de057ca188b231b16511c1dc85c90dca596408287171862199c1b88cbb1ac21d542b18a2313ce0d5c67e8d570a8631c24f3c9e7238627c2511cc211a02358c63a83570a870c042a14933920e26b44998a1d82be17241b78757072229d46c58667077124ce4d695f511c203da0f3c3291266033c0f3884700be0cec05883ed02b64ed2507d54311c126b648389e301ee) (ReplayFast.packedGroup 6 0x57e2333c3571946200469b44e58032224c07d845f00324fdc3308b23286224a41b785450eae13941cd8d8b055a199c1a688e302591396a18815f27ee19842fc81e50a6a1a5427294ef064a57040f18fca88bf117c6604545ac0a151234ec57b0ce612bc33c89510ed9151600c8a451ab600644499431143a362c8db80fb0dca041405081c9170e2dc45cc830f03c60d4c3d482a6803300646f34363a4c622fc073401986c64e4400c43638d3a006418f83630dda1c0c2a2469d80324ff400c93730032581400c869d07160d8c4dc469d939e00641b1869d16e22e645c38bcd17ea0d5c118865b03c6091c3f487f319ea4dd45d5469d939e259c34e8b3f0032362ca23960324a61f1c9f191fb1a4204c44e48fdc939f4d4400c486386364a52407c71305b2203c4319363234635924b3c9671bd527260ff8c8c9377328c0ff8d3693731d5c6c591b71036094c9fb49ada14e4cf480e49678d1e323234ed605003300646ad445f83922e62130c08d095603a2121d2af04c105de201807e803f172434e86f080330dbc9498db31bce30fc0bb801f0cb60d4c1ce84590032259c6f5879504861a3469083a51bbd090e3ca91b701423484646830504850e9618286bc82ef196c1ce8459003205bc3ab836f12ce0e440f39543074a16e46e48d8b236e05543e581bf012e037c070845f02ee3fa24b3c39d08b200640e48bd8803f259c1ce84590032550c1b7962128624f8c9b186e5120607245f58bab17322f8c2b38107003e57e24b3c45927c64992121c3530485251e94f82f892530dbcb0448ed868214be1a382890a5d221e1498a7724c63db2099c3ab003204cc415c57f06de06cc8db815f11521a5c06a82088db30f0c80f413382663232105c57f06de06cc8db815f09fe22a42df85c9041504ce1d586d9187e04cc1a882930afe0dbc0d991b72862041405086e52b8220363d48946900326fc3d4c23110021fbc3be824a826704cc1d546d99866337a105c15f06360764105461d9056203492d42698d4645f212dc35505fa0a5cb3a40199b66356c00c877704b628241d587a904d21b645ec82350c391b663428c5121ed09a66f387a900320de43bb825b14120eac6f483550ad6195c1bf93c91176462413486d929f509a65c382692a96260c5f54879816e26244948149106d1ea600c825b07561ea43358777141231441bc8de906aa15ac9e482fb2c261b74a7d47ed823206c23d4c01904b6379c2c68de906aa2694646425b9ab600641d5939d04b51b668c8858127a2323235ec379231d096e6f3879506f246dc61980a10266570435e87a504b60e8a35ec823238a30fc66f865b091904ce6c5810d0266020430991b686db0a0c17e960e84b70d4460540198032356a0f7c36d046a096c41683970eb2036c0f787a912cd047ea14811d09fe067a00cc3ab023e1b6400c86bd1bcd1d3618488968d7b195c6f44019803237aa30ec8dd0c3900666f380190cd708d466640198cd61fb400c83550ad6221ca6c94fb279109a61818baa803332845f983751f524a1ca8580c3025e34d41348821003119ae3f68377037237a41aa856b279219aca4c95c08cd70bec1aa872915ae230c3d8937b06d6244c05b8549035e188c34588790d7a124424a863108e219ac3a648eb8ad64f2200cc019293233c2443d50b17b1205618193c88db31b646f347ed8f3637a23f5c3a121511d2e04080248dbb0a14ad946d9823e1a1462886d90f3643da36cc11f1bd113f6046966c823f4e7408f42a3872e0a8a1c9c39324024904a7f878a823f379c08f83ab09fa31542bf91b71b16466432d80a1020a22a467980810a7234dc309c31b09fe068a27ec3970afe362c8cc836f021a0ed437a943109fa1b7438c411f823e37aa2c8c4952a41047e1d585910afe46dc6c59199014204149fb9431187e323466f8d210caa1b94a1987ed137d043e087811f0049164637a93f70ab347f493242a385461524a0c87870d361d2a1dad4070e52499418d85510a921a7434d83b500661bfcad4876c89034c3467943ab81f60eac59f86a927310eae07d8b3f273203ec59f8481165e1fac3bb8b3f0ab2163c07d86d906be4e5c4b7935327420eac23886130b221a8c1a18b4b13a60f0c85e46d9822e4e5c34286d88fd7156447580fa8ab32cfc9a385588c271ddc35185910f1a43e22acc61301f62cfc240896f08e22cbc2ac8685168226ec5a1878d21ed1b664dd87770d4616448be878d168515664b7877726e6503cb0186a302f2519c78883f91682164424a8559267603940794613967e42045a24463910e136a22ec46308ba205207dcb3f275a03ea14ac65d052a4fd22dbc84b0fe11496ab593f4853327f414c88ec852b52dc46140fb81f64d1c59f4219a46220843f98807137103ee5a08b13165e2cfc07d82950ebe1a142928ac706aa1e6c56b88c30fde195c9aa85730d462b6c1ba88610b6e3b3c10c4525967e291c292429592322d0a121c9c927f503ee5978b41162603ec59f8243052a2abc563879b0ad60dfc45d918929121c441bc8573118e20a43d282fb15b6184c1818b008c27184c00c8aec8c270e3c089820524010a56121879b06aa0a5424888790d162b6ca0d8b44852b15cc9598b4484872d04589856b06ea0d543cd837f1186231c3f7882924621d7c4dd8573155e069c5638219a7f6)) (q (ReplayFast.packedGroup 6 0x2a12511cabf26ba2b4a314ca23163d082634b82088a1318a47e98508885b0d1c2164ae181ae0e5411a83650d9602eca6b8b56953f08d41b29456948f01d45234a33821e4d9c5194a99860e06ba519ca9914662a6454ec9f715550dfe3ce849706fd2a669b381cf03962a1c07b8bb2952b2c2c3c78b0c8e7b2c243c98b0c8b87170c2df873c95272f940628b6c94ff145c59d4a37946e2c6c3cc8b1c86e329fc3cf837091372c4444d8b1e95232d4c3c78b54951f08c4546d3f506b619741264a8b81de03b404080aa83370a1c08d8b25014e02c41f689150102066a536c0870e951f169b38a6c85031b4436986370151093645d88c310261fbc14087c504992a261368b3288031e746f141a18c860234224874f08020682541c4af0176298c4834a8181da4e3c0784985930a357253fc3710f3a2fda53ec79914f31e7c6af4a6d94da043c5eb81cd1ab129ce24b8bc694db2a1c282802294cf09b458b4a65949e316a26bc3c70052135a527c10f149d298e0468a8c94bb148c24c4a4fa6ce2e040e68c70849f1e64127413389fe04ca51cc6431209276629a92df12061a444ec44998aca031424c9380906b4a1c7d480cf059a021c0a18599073255bc25780ab01e1201657a80f719b5043eafa810e8417079c32f8115037e5564074410f821e082c65d421b900a43c410d8a3884e7036445f9656821f20d40878272948f0cbc97e94c484e720d42b88272948b126469e4835820620d251ec5171aad28ee28b851d1a7d20d6105883514762c4a44dcac10706226c58d4a3b950e03fa511d35d15f5277656080c516350cce67e94411ab1086628f85171699082e1998c5b066628ec10582190f3a588467142198432542c657962110f2338c604830310c108661ce85472a1632b4b10887924d20c0c10c420b94760ccc51e820b13b9123e32d848e93bb277466b8ce506ea21e4604889b19c127763cf96be84170ccc4ee8a3d14760ccc10547f3896a288a105c7f312ee21e41058c0906a629123f9c37519ae338c4bb835510f23024118886127ea27f445d87f3148a085ca95943a90f30c749bd80bd021a153443c4a4599ca33744f88cae947b151c51d489b8b0a1a3c32d889a9017202c4664a3b8666073c5764907817619dcb308a6e8667241c54381031475043e19083990b323ea4943956f019e050c0878333004928ee51d827301fe2b6a51dc8670045288e0469536920f241c2cc839914463ea4943956f019e043c166808728a5288e5438a22946f1e7c3ce8b5a87ab12ac069898901560f52511c02304e755441394a0f8b062cf2337c4af053a18f433786d4920f550c483448f8a2e123a483c3a7039e241c3cb879d02062d7a483c103039e2d140e78b43158e073c543836726d2008c11883530aca16145978b3d16764fd432e886113fa145c25d88bb1182230c17d81e10ed6462442b87ef0f02092c483846127ce0852081d199164a02c4053810293f71c4c9ae934d1f5d27c618186bc93db0f248d8895893d752ac40949e78e46572a4f0c79d19c50dfe9c0837e87270c541c949dd8f2e33921c9c7290725273e25780bb0cee363c5374043808600f407349b98d0a40a23e8c0bf11ae4a4c086833b2afe1f42175c75907324894a468fa905d64a1a4d6c4af017203b24cec6990da5254625a844a9263268413b4905896a1122090c57502410bce1c582f291c70d84b144887895e58ea425c1f52bbe212a2dec087033216f2425d409267a1b32407c9ad203a18c445f93392cad2016818933d117e4ce4401d0f12c163cb2123d589048d1fa68119409146d1f568fe85bf2369122609c87d52b150f4e0a295d6810b0f4c90e84510912569404247d1804a1c0e06895ac8ddb197c18b467987221f4214bc297104519ce00c8de88b5719842d5466d801a00240b64667ab56314a175c27105d51986330899d0f4d198620c8425084e3d022e6cf571e66104c7a445ab9e7e3d522bdc04b07c11516a72968289cb1c9c3a744db96e2078c5cc400b801651ba22fc089010600921ddc5f9285a1a1a152c2a50786149c401884b09b50ee604084b51209053e0a7814500b50cce04381a4855b01cc0d141c3a34e0e8a081c2cd0a9615240e181c10682034c4c483bb020500669ce95430031094e25a80ee826756c40cd40c7855a094a00cc0c711260062056c57b0ce61db43799529067219e405681e52b0a00ca063c0c72722356c063939102de04ca16cc0d1288504d683c940d21f904c61188812818f031cb0180192d3215149a8857f022e4bd44949431075a1f1c3a291fb0b564af49d9410b9e0a03aa07dc6610cda042c1998a58818f151400c889328622c8c07d86e5018e308c6058c13186e311c1a8830b0506041c2b382a51006212cafc8c4d126207245b840c7826a031c06b83951009031e00c889301f6117c2a28019026a057c34b8d8b16461f1c8ef843b28620dbc449857f27ee031c07d82d91a062eec6a78d651a8204c41e18fe085b3006444980fb0a8a0c2c8db80a1064a221a09ac01928621b949fb8655112603ec591857f0a8a1d5c27296211262362c8db83b908f2041405085cd0b0204d46608c5d19b2339c67594330ace16dca1a413586de0b646818d791ada04d440742d986ae199c37689bf0ff61ea440382d919391bb66348d2b1a2a34c4a1985670b6e) (q (ReplayFast.packedGroup 6 0x1bc214cc30914ed094e046825283d300745c941d183c61fa20d5c01d197a33146618a5d180904ee18d962b071e0f4c012413785060bf440e4109823a15e493584ed0e0a59f2051c51d093100e667d94871a31005e47b801707321664ab7928702863ea44c4811907da1f7404380392c42028c6ed8109034a0bec6ab8861187504262a380391b5d028e0a48c890073005cafa8039021e542c48596210146322c3d08d588147005c94381431f522624043890b148e57d401c810f0a8e04bca8596210b06145c0518109026e4a3c45d885f07523eba09bc4911b6e28b424b95371bd904262b085a91ba222246218d251abe20a41ae40a38a2e160c00b928702863ea44c480871216291c1cc85992ade0fb401c810f0a8e58840518bff1922093c6e88c8f0922124ca9b8c7a8147145c2c18c871ba2124407840399282005e4bb80171876375414c80170516151c01c8ddd01461b7445d40a381460f249c88d6881474e446a540398532005ca438d56802f0a6400b93911839005e14c8977002e4e446ac401785320a2c00b803919fa0d849d340398976145c2b08149021e151c0dc816f071618049ae89fb119a234409d813710aa22f451581d1251e06ac3ec8a551b6e167c0f48109078e028c26b80388c034e446b0438b8976145c2b08d8b290e04146b0935d119a21544bf84d8802f0a2c0a48c650532052463883610716180464989fb025e005c964811913110a6614c8c3b05160524087854712ee1c546948c951b760bf43b188611bed1c561458149021e151c38a87a91a3a0d4417e86151c0621846e147a982920a2c0878d8b236e041405086ef1a391c561a88c9b0c2a319a14cc977053230f41458c110292043c1a889f118890a661458149021e25dc14c87150ec61e8668f96111bc51d8e0a4828b021e25dc6c591b7020a02843778d1e8e2b0524373c97719150a661458149021e151c28b84bb0dce08c438a87631a26349414c88608ec70d4430a96111be11c562b08d8b236e0414050943127ee1b9432a84d90b6e50ca377c23106a20bf43d489f3137e208c37291c52a6a3652373c28b0292151c3738c9318fe3194648880b26b91b9e25d85170ac20a2c0a4810f1b1650c408286e509b221743d989bf18c90a2e0a4919106520e4418d85491e1e0cec145881082930ebc61880d70a92154c0a4814307da04f43f680248dbb46249ae8d1c8c2b0bf435e45c59abe11dc6ac45039afe35cc23bc51711e50d7617e89f28257145c6e8401d803a15842b1812b150e09b49b48b30825700742af9198803b140c1ae801d150e09b454e82930a0628cc1d7854901ae30c40958a8700460d9c2e281b3022651fc590807301de1b1c401412b8a062a1c011826d003a04ac5518ab715662ab424b858326d229f43b59543157104ae2818293146617141498503146630c45438023299a1dcc1d7854904da25844a0859d26d211dc03980750c2a04ac03a807300ce2c843f2889f127104ae3428c15097204ac56191688c2b0a4c51983af0a922504b38817923d21bba05ac0b50956022407445298a52147458b45919ae203146b74503964a02c405385028a0b2fdc32d90f68a07046c1b383210dba59b2280c493178d13f65fb849717a11136962928d088d0b6e16d935c84671c0c50041bd84da1e8202ec35b113900760e581cd04662c4c11981cd0b0e06e454393690a06007460f8d4b27ea141422788c51ac611c442d851d146900761908503164a46642a4811b037208cc5438367037a07342c3801d062602c4053844f08e2148c52e805d089a3542227c32109f911362c38a050ed50c9e6b7824f1a9900761908503164a02848cc854902364da41198a8706ce06f40e6829312b6306c18980b1014e14146078c2116b60074612805da84a586430a95ae803b04e425d87530b0e069c24b86570b5219d4973887f11022314227844d0fa6217c4228ad70ec6562c7d785010b2211ac19386e7256e1c5402e801c8a0708ccaa185028c2b281c04085088a0707346af42338fea06f60e681cb06ba2c4c9b4835d150e550c0e681bd062614141198c1f1a9635a467f89ed1ac508ceaa1835d037a141418981cd1ab22d9467e41bd964a0284190811b26d22a1c1b381cd0b0e069c6bf8c271aaa35ac3a983130a0a4fd46838d73117623141be81390a2e12ec3e9885f10b62a3c54681bd144a140c48b82330c2a4a9a545c7031516035405593dd00490d761ae8293063e4e449228a3296cb04e44fd4b63975e2fec9ae8bee96c328645e746dd8102281cad8431386261b725adcc1f0a2e30825abc6990da12d361cb93eb133d068625a81a09697145c5ea4b41808e4eea59ad2ab251618842244b2ba0fe1b32590c06d2b4525367f890e909f643f2297c759072e036c1b2894d06ca08d405d8703153e097c12c852f00492c363ce8b4294a32d543cb8b1687630ec458847a194a22aecab58aa8843308643d04a7d9562145c559498594fa2612528caad15724fd455146038e06117c25580eb01aa180c0124a018956117c07780f101aa02aa4ccc4ab243914be06a852e84e309c450042bf81fe2982003c28514a2001c15f48e193322382584cd9316892bee27396568907120c07644118822454257ac44908964aac46594ce8fcb035c1ca86ef04ea186c3f249d7a1e2275c7964a85acba) (ReplayFast.packedGroup 6 0x7e00f8d8b236e22a401080810c2633f200fcd8b236e22a404080a1020a06ac9f985b9003a0cc40108017003e4fdc0af86550c6e254423881d10a7232f200fc335236e02840d593f3003a0cc4010838b1ac2007c6ac8d5d19760d5c6ab848f18e10e2e6ac8b6526ba32f46b388cd0cb64714246433580420f1a0f4c35703c607a2198c02103563522010c1cd0041031608e87fd018a4a941ec80a712290086010838a83874aac9d94021839a0082062c11d097a4604952819f033a0cec05380810b79008601083a9002e00745c98331011a03140ce81a3020a0bec18d81c327ea197446088c30ffe1fbc19a41c386a62ebc28283730506070c15040c5803a005c06283a900422e4c0a3815107da50a425f8be727ea231c41484fc897f007400b83a917264fbc01086f08663007400b81ab018a0ea40108b930ac60d4c2388331001202040a8893b07be06740d1810505f60c6c0f984df17ce2e9c32e84be89bf158c1e18523208a137c28243318752124c062801d066202c405388a9122a067407288bf2cf10cc601083a90ac60d4c00b94290a022f9c32e830903c64f2419889fc89fb0d4c0a984fc8a0350a406280210752158c0d58017003a0f0c29185010a7a50a44408889117a20a4360830913e62e2c36e87270cd2222a280c52307520f0c06280210ac606ac00b81530a0214f648b853d17ba14fe49b93f48a030d4c00b801d1102222445e88290d82167c5d744bf86e64f2223ec11d097a042495244678926158c1e189170a7e119a010c1cd1b1646dc4548081018a029c9f983a90356005c00e802083a3158c24983c30a46074444085a90a7e14f44ae41d1908a21542a04021a88e24548db80a11b1604142dc836f0afe0cac0d1845b063625a417d835303a211c414d8ba70a72486c010429b87860a6a22dc91d2a4507461a98b9f172a16141d18821104e462442d8781122e07421dac11d0ffa4a9402380a71276245447743a9839a0ea2124d3e312050086010859e818b07341da8b230356005c00e80c517962e5c5f7811f27ea12fc5d488c705fa20a43d240c5818a0ed408e92a50142005c1d48b2317ba0a545c040c5876a047495280a123020cf419c801d002e09241d48b931646047c4cf80c517ee2864691865d05fa22d2062c3b5023e047495280a1003a005c2c183a917262c8c0d583530cb6125c38a851d08e2224417d88b5018a2ebc246946b0b3d0ed60e6845a803f15fc1b787710dfe1bcc3ac8653076a0e5c00f80cb1036362a22dc45b002e2f5a22dc249075206ac00b8353003a140422d847d0a2e14745ca8be708e21b0432188c7145220a427ec59f174d11f600b801d09fa12442498471011a54dc3218f5f12a228a40fd9059255611f227ec5830e29116e1248017169614040d586850752160c00b8921003a1c5424b84fd17ca28645cd87530dd6197425d88bb1182215c75e845a8e2b1dac5ee459f86e65a5a280c3a90356005c2dc8d8b236e22a49fb80a10102195438a882b02be18dc4a884710a0214742cf4715a7ee19542bf836f0ee21bfc37281050eb200743e793e30d064994326881b069a0e5c2cf8517172a2e9c17e93f08b3f19d43f8943317010ea60d583a888f3132470542498356005c00e81cd04924fcc08f84790b3e4fd445d918917ae2f7c4ac8ba48b3f0d4c5c88bcb17a618545d1447996c6235441486dc823f0c6c08f4249849211e40d58017003a167a36ec35317f62e741bc93d28b3f0734b4286dd0b3e11c404684b50c8624144a8891f01620f942df92c101dd1b7644088bd17ba1b069fa891112362e422cfc9210a02488cb3485a88a0b078c5ce4479802e1674130cd8b021a46dc2bf875727ee057c2cd84790b96557a124c1cd002e06ac124811d27e64a9434280b1014e098406288bb231202840e682d7179e2fe45f682950f0225645c4871102762eb216bc65921ed03160628b6084c314145e84249839a005c0d5824912420b5c462885b04c10b5e49083530b3d09260e681ab002e2484124826197b62f54b428a730b52145c5eb424997aa2f6c444882911061ec44408855238a362c8db80a1020a24841a98a7317ae12ec28b84d90dca365432a824b0d82092419882250f4907a617f925083a31c44a918470835707a460e8da9292e07a4b2d88d7020a00740d584af04c232ec0e885a305ae0f046ab84df8dd64a3c91b84de85af02e405f88d7021a12bc2be848708a6009404080f083a302e400e81d084c307a46d48d5e835736a4a4b81e92cb6005c4fc88d7021a041405f80b90afa00741308d5f1aae06ac65d86eb251e230442b86dd0b46137c1e082d7090e114c22880250d02020403885f1088a1c165228d5c8dbb525c0f48d57002e27e43d786dd08e106ae24884ab08e21ebc0d5426183d2005c4fc9293067a235c08680bf1b5202e4a4b82610c0211c424881ab1abe1ebc6ab41e9a5260d3c46b81051b52525c00b870503d2073400b8bd483d307a4375928f0612280a0f4c1cd03d11c160e686f1802e2f7236ec0b914c51b360e68bdc8c0349dc3a580e88b3f00745ee80c50ece2a4c3758b9a8ac30a0c17f93aa89db190cb3b831b15e90a06257869910321c7c14044d78d3250942a885490de218f4a2586cc87931a2c16c43c7802e2ed21d4c017178d0e2e00b8b6a86bb1a644ce8b570be2)))) (q (q (ReplayFast.packedGroup 6 0x2aecb2193690ac60de45518aa706ae2c8c55c865d283d00d60de8017004609b41d7839501ae30c42a48553025e590c9b481e7002610b401a846715ee2bac57c8af1157a14945724467802e09b4011844d08ce2ccc59c8b11026e2bfa233c01704da008c10493f511764624247862908cd123e00b826d0046082424b8b3d27ea22ec8c481e9091d125e25a80ef117e0c9414c448f95fa4d74596444d96162d7c58e813716a508265698acb158204dc55f403586de362c38c805f041200d43b843b1846a17b43d641bd837a4d440de801704da0fd4011964316460d4c5558aad15462a9455c830910c10d4e2bc8759250e079c7d48599073253340698d0d108e4c4491241bd86a6590c00b826d00460d84afa8ab32c064dd40de4353ac86005c13683f5155e005c136832b03ce2c8c1a98b3915a62b8c58f8b5f125621821a9c017089a09b41a9848f0c5246c41d8448f86b2005c30a8b0086a72b445858b1d06a61852226c02304da2b7458b8acb16a6113426e8b050462197412d43f58656043c55340eb87ea023405d86770c8628e407586cf00e24bf427a8327139d07562ba80bb0cee07544e742cd8b4645ca14dca3d1ab106863a8808d003e01640d041fb926a31e41bd8d06829b05340ce4111859a51f200bc29b0b0e07ec00b91dd016e044448980f1096a12449ce949910f211c4517848e89271c9c4ab8902891f357c6ab87af19750a6e0fd801710f228bc5da41fb802e044448980b701e207341b5929323ba06bc25a87a3293221e423881fb17220a6c5ca41fb802e21e49ce80b706d606bc8ee92930222244c07884b50f4612440e68105091e07ec00b81cd10f247745ea448f97a20a6c5f3448983fe0a0c17f848886ff19dc53783d9017640fa088d391002e123c2498913273a02dca4c836b035e47740828111197612fc24b8d671af611dc6b7870d06fd125e00b939d016e5264335937b06d606bc0868cbb020a35246388381092e161c2af854d0a92152c00b91dd017a357c1ac95e1134a22ec46287d310b616a46ab8d610a46171423887270a1e548c0978a0d106d12fe2498bb50223005c05b836b035e04148ee9499273a244c249848f039a12fc0888bf717ca4a3c375847711822fb43ff89bf06ff218c6914111802e4e7405b94990cd647741b581af020a244c0e684bf0222137a0fdc52303f504460e684ed06fe04444318bd682230dd40e68bdd174a04445ea437f839a160c5a5837f17b913b65c18b8b251e1bac23b88c1170a1ffc43189bf16f5137e5e88b7f179211dcb088bcb10c62e8a25fc1cd172512661aa93ca83df1d641cb83a901b607bc518867b11da4672249c879002d123e060801683d3160c0f442db8e260b6a1bfc56b06fd12261be8488891b1e6424c44678046299a22ec38f1b1109ae2c4826a88b715a437d413d90f21c72009c01302790ed6a4b83b4889b008c54443f5895e241a1ecc9cf110d0f1e2b489c6877325841d54313a9320c4a1d4c0b3153d0e2e4fa83aa870b1c8452c433194ca3172195c29314650c9e14987c485430a4c52740ff82de03fa136c16f04d903de22c80f684a30e3c40b413d803604f2051c5830145093e12881a2848f03cc23841fb91f6374204ac08d096a094c0788095016224540ce88a907720fd41f2863f089100860f18246802f4e4400b8021183907a624983268357023400fc64312a1005e0d581e9076a00846ab81e9003e0cc40108017003a093c9fa865d11862314424885b08ce11c404684b50c862414431895103f64aac78185a32046078c65d41e9803e0cc40108017003a093c9fa865d1186212415081e9011a12d43218951078207ec19585a3204611ac050942903c632f2195c08d096a13b20f4c33527ea23043ff847109260cac3b5851d1ac6047408f92a51a0202846cb81e9078252ea19ac5830b0e2ee2195c493171e32fc2c383278a3a1daa150c331049e4fd4462885b1186212432e801f0042005c00e846708e2023425a864312a20f040fd82a1064e168cb3c43278ac614fc25d8d588543023425a8cbf0a2e13b2115c2310ac1007e0d5822b076a0084198801f03a2005c00e82a11986359c6bd86eb27ea230446188c50ffe212442d846708e2023443181e91a090a860d5822b076a00841988017003a093c6ab89f914ba11c4046886327ea23043ff8cbb0dd607a467e424f803e00846af422b803e06ac34283310042005c00e82a1023a4604952834f0142498c1278d71197e08ac6b7424f83a2093c6768cc2849f160c0508497049e1474238808d1122067419388a5078213c4226874521363d9c1109178864f296c662424f849e41540f18cc48543007c19880210356005c00e833505422ee46b18d71197e35bc2c3835b064e125c45284cf0b890a860108d570b060084198801f0ac6005c00e851709760a840d3832b198635ec29f875327ea1dac8e988ba866b00846ac80211aae160c0108331003e158c00b801d0a2e12ec15081a70656330c6bd83570ea611743b5432b80420cc400f824f1abd0a865de824f177d074632e8948803f46dc0508d8b020a511c9f9801d12520cc40108017014e22a40408335034e007c43189150656068c17d845b08e2124c0e88cbd1ad633fc1ab82830eaa0e140f19023054203843fd91891026237ca4482310d161c44639952504f1) (ReplayFast.packedGroup 6 0x235c3b99252849b030c010824d01fe23c2126c02101864d4415e80f7146d030e01080c3272225ea0f4c6eb0cba268a061c5db0042262c10c80218042030c9fe88e0818703a4061802101fe2c2451789af004203fc0618b092bea24341b09375152a04e427a8167135614747f240c3a722008447040258dd6264a010c0c30f3a0084012866f17ba072c5a140c3804a0084337935113c90096010866f095e15f405c935101d202fc44c937b2526235c1ec833b06720cf408686010186009408481e883d71c94ac241e9976a31c467e84891975009618d92650e52551a010d351004200940948b0d00424d4409a402581d20084195935109ea043c1a992252aa24a1ca468fa903d21a2c0978711018604d43ce8024826b12c458941098f3a169c0e690230a0a2dd2010c0210f3a1b34010879d01d2043c9129551250e523443c8fa90d1604bc38880c3004b0e7c6488c430c3a3492010d35101d2594c012810f11ee21e408182eb069e357c6388d491aae307437582310cba0082012c3cd034e4d44b2980e90b4e0094592936929320d9c08d844f05420c8405084710702357c6a48d57183a1d4c1e1823106b6197412681eb08d61b944f58842804b169427a8025011a28e4321801f09ce570c78140258b4a1d640748471026a47742bc9181023e50a40848339014e02c493185510aae13043c487872aae009434a8691079e0826040863d1e0504d62d293512ca6357c65d8d491aae1bac1e184bb09aa214c42b87d311824fe460e891326f602dc2a480e7280e030cac58cfc81d304d40748da90ca64fdca1885f906de0e5c3ac9543185e0a8c37980cb27c65a5493287f91b1503a6104879d01d21b32104c117041208662ef8d5c841304d4074811704120a04589812981ee04a2104c135284a154c2a4855110321c4434c80e9022e19ac8cc82091abe32ec5da8d49183a19749f5843b19fa042409c8d571f5e219429d4209817212bca4b80bf14c6121c58786d082130424a14413581d2045c1048135039a27ba09ac21904121e5c09a882b16890ec646b810d151508261048219822e2382104c1350412045c4158b1284134fdca18836f0afe1d5c09a80e9022e13d42ce8a6123021bcc37a8d8b0bde043423c41bd9ace1e4c6b54135839e045c0de81350f1e35820decda901fd04d60748117092d03a608b859d0292250461880e901fe29a458440e99282045c16b8da91411017600b805d021e2bb401a8ae10039017601a8017026a017447288d7020a06f202ec135006a235c0828477002e017459d801709ea00d49fe88d718621c0c06080b90526079c423812728fe01cc192850880bb04d401a88d7020a11dc949833901824ff413684f5002e03a410c8491095606fc09783b100ba2b240f3820880bb1594051848500b90ec65a481e7091d04d601a8017026909b61368467076200d40e581cf27fa2a1c5c743b1806a0ec4233c46704da0d2401a84f50396073c9fe8bb5006a4ff425780171aae082e949833911ae02e410544978396073c5df446784da00d40e793fd1126357a226cda900690ee600b8b1284db00d413693fd006a005c1dc8a87154e073457343b9806a0ec608782d781ae26b2136c293006a0f644e780172c722b1a10dc01713ed056e55881cd162903a601a9293067a0ce446b8105017213d400b813508ee086493b81bf01d251fc01e815a8433197c59d41359b522d0a095cb1d039a2ae204bcaa3039a2b0201ac03526a2025a01ac097002e008c1368035145e4d9c4718acb2c722bc201ac035012e09b400b83ad26ce0c6451788e3022e04ac57c8a6515ca07fc389813482570bec09589df2c722afa095d63915a5025e00b8035039a09b45894035806a005cafa8096806b00d400b809784da2aba01ac035002e008c04b8941075e035c6188549025e29ac9bd8773003a494c6c5812b08ce0b5a095c02304da2bbc5788af913f62b9204bc035002e008c13683f5012e3ea4943962101a6086c1d88b3d04da0ee40118a0f02562d0c53f82188763588418e813d01f20ec41c5412b84da2cc40958b3687630fb418e836b0d4226dc327438b8b32188a10dc01700460cac0f49551053a18f400b832b043507a67d480d3250e0c7405b836b027a494c07c803d134d025e00b826d00462cf400b826d07ea025c0f4801704da2cbc00b802304da283c1c58b430762086456d8ac716762c4c14a84bb08c214fa1d8c01704da29fa10ccdd10ed62b220f4c01704da0c740828b43037b11dc59d4097802e0cac011826d1b9246dc6c5939d014204145078219077207a404b83b1037a2b745a88b5513662b2a0dec26d07620ee43be81bc812f0dbc3ab83910f96025c9fb4219802e287422641bd84da08640de444d84da2b6c5638b130dde2c021d8cad916222bfc3778ac48433008c136859d055e145c10c83510c2a2c0a0dec67511a61fc4511862928662b6a01ac1bd022e06f401a801704da2abc1368017128230c409783b12c864da40f38aed05af1a14011826d089a082416b848f96a22c6c5ae81371a450ec61d785530a9230c406b83951282005c01183b1003a079c009836f1b16206c02f87191642227c341922083d309b444d8ad4806b06f408b81bd002e008c13680350d3225045568ab32c862c8c5518ab903d210ec2384035802e09b401a8aab155a)) (q (ReplayFast.packedGroup 6 0x12c59e872712e61f541ea951f1296142a095c0f7003e086a042c01f002e04ac01a84770146056c042847081ef03dc5e1814a801f1c9c2ca8759097a47e4285845108a625ac007805f0c4a4064417414b815a03ee4f1810881ef007c01a857d0172005c14980ad0eb2167407b85990732588447283af250e3ea4ab780c10cde0abc46b8a4701f2494c0b491ff007a0124394838b04861f5426483d5289249ccb24956301e6306207bc01f006a02e400b80ad066a03ec591814b01ee030404284710e0a14a42b2801f0b52220445e89dd03962ef42468b66810b12ac042414b803e02b42338d588213007c1dc40fb803e00d400b80ad01d2235c08280f701f6072c5dc8477176d03ee00f815b08ee2c5a07bc497163903a600f844c815b007c9fe80348047019c0b2402192061a4429a85950c8618f41db8492803f007c010939127fa008a04ec35703c60c341534021803e4ff407480ad004203fc04e8b550f262d42074c0ad003e0084074969901fe4e4459e40e9804202b400f939115224ff407f40ada6a2007a04ed391003f02b400f89a9013a36a407440ad803e260407b80ad004250ac1938cba81ef007c4c080ad04fa0ce407b9293004503de056827d06721c9c04e8903052603a433e82c50c4e189430d814b2c124eca074c0ad013a007c2bf937b049102b6010801f0e66042204ec985003f007c056869d013a20ac011409d813a007c056869d01fe00844158a50818f0d5c0f4401f813a007c063802311262382063c01f13060274056875712ee0dbca1893f7236e362c1cd80c681870d5c11540ad813a238200fc021003e027444980ac803f008404e81090f2e007c0e68bf0803f008404e810901fe294400f80ad88fe25f43cb8e08813b0274010942b0ca6093204ec021013a03a405680c301ee073c0e69621156503de58b80f71a9903a604e80e9004609f419c929281d30084126409d80420c9c04e80e900420c9c04e89e1197503a666e80c38a6a09f41a08339070a03eca38899a813b027401080e928624fdc9ce816b02be46dc6c586e50caa14d405081050186073461085391a0104260108d5881d3027401080e90e1635643ce81cd17dd03a604e8021064e065425780e9252658ec19c810904fa06d20cac09d032a06820dac28b1a0106562d28021064e1e740e68b8b175e2fbc393853504fa065449e820f06724dec0ff962904962dd20d0c5a5013a00841938cfd0342244c9bd80b70a96152407884b5092635620d0c759051616543938535120609f434883392c52065449e850f0f0613140da84c3006608241f6419584fa0ce42ca814702a20fb40da81af0a9606540d0849285172ee463a8d711842069c130c359043102760108759178620d42cc948d244a3ea447b9287013a050c47a855d0afe09362008d588497078c80b421983c608c43a9837b05060bfc3fb8761066d075619d968c837b07cc0058362835b07fc80941358d22131a094c3fb266a01c40df40eb865e5232074c281095e0754075408ba5ca0fec01cc07101cd008607480210afe4fdc32a803901164ff49a8939d237e4bd407f80a1020a04a419596050e7a04d43c98af90a722b4a09ac32b100a14e4567412980424fdca1885f90072022c9fe939d0d0617442bf92f5237e4d443ab84f50b3a4fcca43810d09922022045c039004204a40458da9057d022e0108da900422c8c0748129065600e49ce86f5011504a601c8021273a03a46d493f318661bd40458a5728624fdc37985ef1b1604348db875709ea13240d6810501421954372859d0b36043c14581350f3e1e5c69c8129194d04d60878357037a598c28b84bb1aba13643c9885927fe31e2045cd8b020a4fdc8db80a10caa50c437296210ab2022c3cf8d23039a2e245b9824d1735022eb318c7109ea0a6c65d8d57183a12ec118835709b216dc125403980424fdc2bf875709ea167401c93510ef611a48df92f50432580c6e480fd101100e60108893011603fc01c89ff026908669f98260826b008444981350073022c01080e909ea16749f9803904c2007e3cb8d8b021a511c087899519261e5ca18836f236e224c3ba857f14f64fdc32a86e5236e362c4548081020a028461993f3003e086461c85391a35086649481291a22305c69781e30db104a61268c44807300849f9808b09ea167413080211b160434a23899501d2043c44993f3236e22a40408105014215fc53d943106de1dd49fb86550dca1d7c00f8a3b132e04a401c897519fe118c2354129932e598c0948539183504a651d8d570976136442c8849124611aa045c0211646008444982190116073409a408b8042224cb108219025203a4195808b0afe29eca1886e5154e2aac5518aa5155209361a891b71b16028408288008433008444985b92c424fdc2bf8a7b0caa03a461991b71b16028445480810432007c0e68c711976265c6a48c1d06ae0ef440f846b08e20f0c6ab4219804203a49fb96210afe29ec32a94310dca030e6c58105236e0284619816b01862e4c6c58105236e02845b582190a722dea10cc30906a2362c08291b701422032061cb8f16ce14e45d040218b3a0084061824d27fa282451b82a111ca0dc41518021049a4ff43ce82188543030c010824d27fa28dc2ce8a0901d20cac27a82a103960dc2151ca79039235ea150d2872aa2) (q (ReplayFast.packedGroup 6 0x19641ad8373060a4f22135c6332bea34f40908c4906ea4de448c8d911a1236043cd83550cae15ac40a41959e222552090d5f5274a17bc09089b126aa322a090c12126aa12ec1358adb0a3625bc2c983992ade4d540dc8c7b19a206542b383c30ae64d1cb10811317fe32440128c5a84d70a2c2f6879b097604849aa8adb1926146c1a4826b18b611bc63245eda6aa06e42f68195192212b44bc45ed85164d54649812108b20eac28d84bb0f2a09ac9aa8c9118ca0e4450d428ba6aa31c2090c28b26aa324c62485ed26aa1b9c9aa95f518e21e549bc8121119a22f40db8919192117be9aa8c8885170a2c9aa896f18f517b60dc819485170a2c0dc8c4903290a2e14593550b264d4c644428b88b2100c3548919250e050c7d480cf14da242c523935509960f0c6488657244a531c2e0864907ba44ac14591388bbf196405a436380320d8a2edc4b718490ab6aaa82ad2515174e0f180f68b8b16fcacb45bd8b7a300c32e8c848b7b196432b8bfc8b7325c45b4865917a116de5298bce8b574eb400c45a986020a0c375936e8b4f140426488e90661158e2b180ac8b4b023451c864315f5031e2b480c682670a14592811b29320d9c099429b872e08d406080b706d60a6ca7145a38bea17ec36a459f865e07fc25f459d83f2174a2c8c1970b7916261aa93c885ff0bfc1e184848b0f020410845858e3e1bdc90a82890e920ce45424583887a01041f1457f95420fe200bc0172a09120600b84808aeb005caed4565802e259a2b1c0171391156600b89ba8033005c00c43ab802e0eaa24dc0170935155e00b862c8a83005ca77453f802e570229ec0172c8114e600b95f68a67005c6284531802e31f2296c0172a9114ae00b94e08a53005ca934523802e536228fc0171a61147600b8ab48a2f005c5664509802e3002282c017170d140e00b8ade8a03005c65044fd802e372a276c0171b65137e00b852c89bb005c29844a5802e129226dc0170a55136600b853289ab005c6f944c9802e31a2263c0171961131600b8d148983005c68544bf802e340a258c0171a69129e00b8d368943005c6de4497802e2f8a249c017168d123e00b8d2a891b005c6b24489802e325a242c0171bf911fe00b8dfe88f3005c6264477802e377a235c0171b3911a600b8bea88cf005c6e24463802e35b2229c0171c09074e00b81d288a3005c5e6444d802e2eaa21cc0171731100600b8bba87f7005c58c43f5802e35da1ecc0171a9d0f5600b8c0a879f005c66c43cd802e2bca1dec01719cd0ee600b8cea876f005c660439f802e33c21cec01719e50e1600b8b4e86f7005c5834371802e2d621b7c01718250d8e00b8c5286c3005c5b84357802e30da1a9c01718450d4600b8c46866f005c2504335802e320a199c01719390cbe00b8c768657005c59f4327802e2fca17fc0171b490b5e00b8d78859b005c6e642c5802e383a15fc01719450af600b8c54855f005c6d342a780120054151c99123050a8603a806708890a6e11a95ef10590a2e20a8f4284db163c253424d83b6268413d424b8eb61d74019413983fe04e47ed4249872e4c9a121c3391f4d086e00b8c130e263132105c0170d52259c104c6a321f107a600b8de6839f1d0c81741cd802e19ca0cacc7f26aa2f1a090d54b14e102be1e98a8a80e301c497e40ab823a543c25e91812852569c0ca833b015e02ac0cb940b02421d0403585108397005c33341b5802e37a4b068cde83430474a8794290ffa2d040cac0bf033a4bb40578914815715e408e84bd2852253c49d8901033e0544055416b802e302c6298897188d057e2d5866102be1e9c20e913682bf10a4897415b802e58b4611412b802e136a087c0171b1904263c886bc81ff1e449ae40fb8ad619749e440f7802e337a074c0171bad02d600b8c3e815b005c69040a3802e2f6201ac0170069025e32c86571835021600b8de880bb005c646403583c6304a00fc0171bd500766ad801780ba007c01a8017003a073c0e68a87010a0fd40d08aa6810b017400b801d039e07340ad801f006a025c042805d002e00740e78adb167a1bb4a208b3b2c222c0204bc01713ee0072042c0e9002e00740e78b4280bb007c01a8017003a073c0e6839d04da017455b8a8701d202e446b80c1154e04140428096803b02b408780f701f6042407f82d7021e03ec3468d59003e03dc08480ff0182007465d81b501ee042407f80c1017203ec087868d075e154c46b8105025630c407c80d7003e0d2466480a303ce26640ca40a3803e007400b81b51ace307c09680a3016a34fa095c01f003a1d7c07b8d7d02be309c05189991a8d043e0568017036a007c07d810f006a0424095826d095e052c6ab88e9066504ae084812b01f606d463880f7003e1a8c4ed82cd021e007c1c1803513b6237c46688bd251e234c42d80f70d461d7c48480c10aca45ac2d481cb13d2147c0b541cb983e359c21c8c72802f007c00b41b5815a03a46af41a18d1a2bc20caccf91a0a028c607416b8b2230820b4c36b1059057e07b801f1ad6140c663415b955e1a3459e414b8dda082a095cd6101ef03dc00f8a87006903de07b812b1282043a095c01f002e03dc09581cd039e2a9a095c01f002e03dc0568b8f03962b9a07bc01f01ee005c01a80b9039e235c07480c1025616641d792870cde01747d485d501f2) (ReplayFast.packedGroup 6 0xabca4d888f07c90abe00c85c90b7e0abc2d681e90cfe0a5e14b90d90d761ae487542af803216fc2e591d70e1d058e1728073041a09540cb81010d1a058a106c4e7251a0b940fe812f05f60e64106844907520f9c2d9846b09820abc16d80190df10f9e946820d08920e6417280732b220bb439843a9a51a0b9403985b32b221b4c0f4420da51a0b9403981972aaa09540b395910cc6083436593550882000c00c81e90d9e120c83f4399a51a0b942018663081d0dbe1f385e1080e104c85c43058ad215ac2449497066909c69d4824283df03dc0f180b481b71afc29781ef072e0ea43ac80db1462476434d8a4c80530d9c1d3857100521d649438fa90732171c9128773299a09c2014c3a702122a1c01484bf098a0dbc25385310ad619743c8852d279100a61d381090a5a00a2084c35506b60d4a014c571150e0e9c9b48601060a00a41ec8109059900a62b88a87074e4da43008305005200742e6c791003d00a62d0802906a516862b5853127921af432e82bc860b118c23384790b42114c1aa83050a621974a0945c7a50e01b47d44035806a131a2d3c24304e9057613291fb29f1034e2cb80d302b9164646d91ce8a4714cc4dc42d1811a0ff4168450391ba29d208dc11b02a62c9a214c63907f910460408590881f17342148411081e3d2a24ad649031e5672240c49d204d032e12580ca880b0f549fa83ce877b07cc931803f01e10ebe492828f02c90e2e8549029044a43aa1c1c38f27610d5e1c78946862f0cc4184832e854b192483f86a6852f188c4a986af0d6645e2148cff121d205d47e0428b860a0c2c2634269876e0fd424688e9097d096e12d832f07060b5a12dc37906ea0afa0e9c5030b4e12220abc7550ea60b120a1c1cb06a501fe1ac86eb020e0a92014c52505ad000e0db8029039a2a1c9b480030ad215ac25040038052040c30081cd0d52055c3cd814306ea000c2e3835500320dbc0818a870c0214cc1ab830511d5000e0e6879b0052055c00180190d522a1c09285330d0a01fa0a1c1cd0f3600a40ab800300321aa4284865902062a1c2818685066a15ac14584c9024a01fe2ba8268805357d4001815700321aa40148a5f0286074c28b850906a60f541ba830b02d60c5c37680cf01a614cc342805f00fe3ef20e9d5f5003a074c0e68659028657d435480190052297c00194410522131c14585690ad60ef412d83ce85235104291835b061606e49e488970ad6122419a825b93d2052a0e9c1cd0cb2050cafa86a9003200a452f800307f6140c1e6944106ea08c412d837a828700a400195f50032242c0a141b986ea08c414b89f2805307340e9865900520a44001815700321aa42a388d7250e17543b9838b0faa06e419541d380520a44afa800302ae073400c850906a60f541ba879b0a8e239428b830b02d500a6afa815700321aa429986850052282487b40298d52055c00c85330d0a00a40dcc07f1f7a175401e8f27031a438203fc18521c100a600c81570d521a1429995f5000606e41d58121011a100c79381d30fb61edc0a183990b32542c2029287148e55bc43b8fbd219241cc014806300fd055e0ab8291800657d400c81438d5215d40a1415781820064354875907325544943813d06d602dc13581570ae226d4148897284d709ac18e41438d46050a001c0030a3602d20dfc309079906deafa801c800757d400e83af0aa625040df81cd0cb20d6c12095f500321aa450480d7000606dc3b488c710521254a1d81030a6212041d14495abea006435489411412073453a8494836f15a42b5847f059a02e44cc4003875e154c4a081bf039a19641ad95f500321aa4504837900060cac0db88c710520c3c1d141b7836e1da42768569017226640744003abea006435489411412035c13281b902de074c3eb87c100063e3a333c2ed0c0a1e2a207c429081e3d62214c5cd082210942068f4c882310a421384108b9b1734799842b082a452a330d2930cbf0eac32dc01d0caf072405146538a963f4231fca211e0516362c689a48c5b07f40ff87c9089918a62c7850b0a964d5a1c0c52b065e0e042004623a2fa45ec35b916a8c3b020404380e501c624b45364615a82e180654383aa80b7016c4e8434581c63ea2135c0490ba9082e183831c837f00640df801f0f1a0212104c3d5057a145c23c8cc906dd06fe10582f300321aa4504820900321aa450480d7072a006409085ed0d1a146c53581bf04d6235c05c834484d71aa413545c7851602b224ac371057a0b5c14584a68287282487c41218bda04844a5928702863ea40678a6d080a0694a4687430c2510167d480cf0232258a090d3910d5217b40908019141221e42a3826b8a661a1425c826b22d108262b2820884d712542764121989223dc135808707be4d549bc94c90d5217b409086010d46185420292e5269650e45088988880b171c8628f89080a038c8694615a17a41a434781ff1a4d171e20c8407218641ac86580e304ce3e1a135cc4911ee171c2f6826b23da48442ebc5d7228e3c8a2ebc5d708421054859426b8bda09ac62485c726f24d5437091fb23e64eca300ccd10c01184eafd8613218a10ac8634613882a105c86f46019f52033c943814314da4d544a583990b264d4c3c494c70b6617041ee81d701e517be66883aa8bdb1824087451b875e11be2a4937a8517))))) (q (q (q (ReplayFast.packedGroup 6 0xe7c1d18823117a235c2024139832e023407a8321027222fc0d680b4837704e445f8019038e07343c881bb073a072c0d6c1e3035906eea12827d0a92487a0d6d0251f9206ec7bf80e320460e4c1f981ed204e408495c901e8273035c05140f5810202340cb819902de0c84a64801905f601ec45f842b084e04e425880350992131c8128fa51f92404c07a8201035a13d40078141094e1f343c88869112e137a0d6d0250a3e13e497d82f7204104e609c83d50a1207fc7ed906f1f62404c14f90750e8241e483b81cb09f6003c23c4139835a078c1cf833103fe04e41ce87912a9904e6943800f087204e41dc41ad835a40947e490130a020b4c81787432062409c3c884070ab24084007872507fd10ae25f832f02b606b2213c52b250e14c2201c4030c69109620184dc8847100c25243cb88060f2a210c40309b5107e20184d887df100c1f743e988060fa21f5c40307d50976210825c883b18cc12e441b8846097220cc41f04b9105e20e825c882b109c12e44138a420972206c51904b9102e20b825c8813105412e4407882609721f9c40d04b90f96205825c876b102412e4397880e09721cac42b04b90e4e212825c804b159c01241bf850a06fa1c6d5f501450e060cb82ce86f7176c1a940ab815611f2153c36b054d0da69ce8a4c86af106c24f4195a62a0652182c3671531052ea4b814a85a350ec5354169816e05a20fdd69303f50a2e00483f2818b17d42c14095818a025213ec397133d09ae1258a0a84d315cc450803d232d08662fa857a841f09742eb92110c25003e1ca800e83db106412e400fa856003a07dc28b01f506e61e682990a2d066e13483fa80ff058406a820506ad008651892b4801f006404281b90b2a1c9c007807f0042066c3c5836b016e4dec350854b1385066e0dc800f06863332010c19b0e4e14d44e78021120609f4272874706720d0c16895bd0ce21b140f6815e80ff0ed4007c70b041e2f0c226837b0a3a066c21c830b06aa06e400c859504fa01fc0e388e9092e02dc2bc84bd001e4afc121407f9786066c21c828306d2273c24b84510ad2041c03f85a9144e0972107c1b9041e0dea0dac823117a06d2107c1c901820eaa0dccbc30032066c1c6820f13061cec29f83810432499c0dc8501060a142419881e3101e09ac9e193c9112e1b9432c848912ca07a2135c727038e14d4010826a8373083c39d87270372071c29a80210e9e09ae3a382d1289e4eca0dcc19b00320864933820f13061cec05a81b92996131a0dcc231071a2f0c4c18381033614fc1d188210e7600640dc83270a5212c40d38e5526b106e644b83e510c206e40f4865506d2008436a84af094108661c68bc3041e260c39d801903360fd425f8401065e0d4c1db859f0212069c10c9078841f1c2c0cd838d064a14fc00c826b03d2203c0f0803502b60174a7c81ff2772083ca64952f2156171435584a884d7066c2ca8535041e240c34882730c8618f401984c304d5066e1c6839503360c845e1827d067219820cdc727072616543c5833908920e544ec819b03d2000c2224393872a50ac0cd8595071a0e4c9dc852d0ac6419a224c39506f51116051842da52607241d5440facba539a1cac55b0e4e4d5c314896f234224f21bdc38d00390dc6293825c838f071c0f442a9855213e427b8fee869b3f8c15484fb219d0b562dc85b6855f12f4950855c834b0abc12e418380ce5564456816481fb06940c183aa816703f4080817080870124059804282e306740b84015801a00540474187946203b20b9c17305aa05d40c38ef685e7006c00a80dc816702cc8fa800a85ab3f147d0817d1ddd057e0af844b04b909360b385411fcd071e0e6879b003a4d443548019075a0c7c9fe81170b221a1429986a30aca43ca0e2c8cb2c9906fe18a964c8293097446c91f313ad04de38386f7049901f603e825c825f0dbc0df83fa81f70dec17e83cc81e71124207825c81af0bcc06b810301f5035e281839501ae4d5400181e918621a3407d842d01e607142aa8549150e0d9ca50936902260d34a3f89cd00ea2c8407786c7096a0f9a07dc503029230c4097868d01ae3ea49aa81cd01f60f341fd837106f60e143c8813681f74d5400e868d26aa000c0e680f301ae3ea40f48019072a03ec3c889ad0a360b340e582410cba1fac0e386870b8656a207dd3550516000c0e6835501ae1a347d481e9135a146c07d8453094e168416640fb81ae3ea49aa868d02de146c104800303d226b414581cd06aa14c41ca81c50b0230c409782d501f6131216ac44508ce0ee49fa828311764624403877f05aa1a2c4994445999214941e740f38a064d540a4839501ae07142a4868d1862000c0f48325150e5284089947f00ea2c8407786c7096a097460a80f2885b0a1421642e1888a0b8412e43e781e609721e1c3c304b90f9632c81b8813b230408387ff01390ea633286910da109ae393895f0a1d09762f68470827b02dc09e85dd04d609720b1c3dd1e22058a0b8c17107550e662a985ae86df0c3c18683b685b7151496742cf858249d2157c36f0c0e1782106c70129162234b4f87e10b65058e37f92fe821f08340b1928d05ca01cc9628b35081e043c2c786531b4109561f0887d07bd058e106928d05ca01cc0cb91e304aa564490585bf02c636842a4858f0b2e49bc8ef8fd5059e) (ReplayFast.packedGroup 6 0x16477f9025043a404c02a84092d56408202ac643206225bc0e3400180b23bfc8128001072a409c3a180511f924bec81780591dfe40940008395204e097480f85f500aa408430f84152046075ca3d8745116640ac814902d206215fc2d5860f0c8e179c3b086d70ef22a6c2c5400180a23f2402c8eff00aa4084812817d00ae016402a902100a23f24000846b25f5000602c8eff00023e9402a902100a23f24812817d084a21a43e680772539000602c806300aa408423580591dfe40940319027072a015481080511f9205f497d842510d221c43e687bb000101de16481c28003016477f9025204e0e54029817d02ee4ecc00080772556084c16492fb0281018e02a9021204a016477f80511f9205f46998063082a097410c9023203e17d4352804b08e640b48fb83e32026132c2718507205e4bec36b861705a6137c36f871a80c7015481080591dfe01447e4902502fa015e217901f08d20b2a02ac0591dfe01447e48053204a05f420484f90aae10948178869245a0fbc305847c80a3016477f902500a2064402a901c80a3016477f8051204201ec812809f203e097422184ab0755015602c8eff00a2408402b9025013e407c12e8091204e4a34809861900aa0fbc41e806306ad015602890210122409c81284f7039d014681280591dfe063481280591dfe027c80f825d0122409c21980f1204a016477f809f203e09740489027005a037c087841f10d6472c1e5845900b23bfc016902504ba05dc02880551efe404c2e7928d01f9043e02c8eff005a409412e84cf1f4a173c7bf805102ed037e81280591dfe027c80f825d0122409c21980750f7221b421284f52879027e048902700b23bfc812809f081249ec810409f8122409c02c8eff085e408404f9013043a40740e780591dfe40940c68556813f0244813842f2042016477f902500c60bb4229409180b23bfc8128631276608a41768063203a40bc96285572041018e02c83eb1dfd01668128255013e00dc048843d0862409c810860b043e064c164820300b23f2408782e9202640bc03183ef107a21b4439842107e2132c36b876f2059016610180df04aa02442189021087a409c3058037013e408c81281a902ea20f441f8fa510da225402c8421205a132c2f189d5080617ec35b9028840711641e381930592087c12a80910862408421e90270c1600dc04f9023021e0ba4809902f00c60fbc228883b107a210442788730fc616ec10184230eee0994594419381be409424180df02de02440208255086234cc13683c700ce51fc8ef92530b2e064c2bc83d709c6115415743c781be125c812426d81be409424b80df02de019ca3f857123bd087e06f9025031e407206fc255012210c4810843d204e182c01b9025084a21a491683e88123027c12a902501223da4041808d01be001410f817b030a3f247d280f907d9087e1d5826d065502468128255203e00c404f902308c2126c7d280a1006e03b410f902108820f1c0488fc9035205ec238435790da1092048c255078e00f404f902308c200c401b80f9002228c4048806f2026018c1f788390f7a029210fc0a1013e03b412a808d0106409480f80312046118424d8fa5007a00dc21b902723ce0d5c41986a909021adc43680710c4a40a421291e923fa05ec2ea8a311f9205648ef4037813e408c12a902509ea0014044808d01be3da421a901f0062118424d8fa5006e3f2427c9021086e139c038902720261204306821e8937133c0c2841f23760f2a21ac09f09ea001412a808d01124094218902109f23f2401b8fa5030a235c1d5409f813e407412a9025011a12ac0c783aa813f09542598255033210d48128083003212ac25a80e301ca0eac0f4800302f606147e48fa501f2008c8ef845f05d24a8404f8522892f05ec7e44483830a3e9212ad02504aa408420383f3072e409c811901f25f212bc24181c72061120e81282552042101c8138397203e4be41f984ad20450f6e020849684ab120c035902525ca47b49a583fd204e16fc20c8255203e0f6c289448387fa120c8118d3b205640942df861f204e106480f804128aa0f8481486ab095e07a212ac483204634ec81590250832407ca2a90290d56010412a81e911fa16fc25783e0892f0f842df83fc84ab120c81184ad09e6409424b90270832407c12a9334892f120c811806723dd120e81281ed0726407c95c902688d747249d943eb831a409203dd025081201ec812846b07d613e47e482ed20264ecc10e8743203911f63a1902688e34c0c21243eb80ae05bc812842510d248b41f5446b82de114c8124469899a134c8dd841e88a7155c8174451893a126a1e3c6110c3240ac302901284330e5412e90270432407a186c3ab03921142083c35b03c60c3408386eb275e0f1a225cfdb1fd6099c7be44498f221e546f6442b92d647aa213cee1044a3b8a208d5731fe1101632e84ec87ff007418180ac8733072428242f78b9a073214fd0d507e6431a12ac04104a909c62b695e4840315341cc41ffa16e101c859419981ea06642b981b30676228407280a70ca610420ddc343067209c207ac31b01e906b61f692a481eb0c8c07a40c38a3e11e41dc846901860cca0cbc9c5131e0e4c0f690b881eb244c07a4139a0de41ac1cb906881eb007419080f5003202340cb819905f6109c93381bb0272)) (q (ReplayFast.packedGroup 6 0x12e25b804a80ab06e407180e500a906e60dc9657016e0dac5248a4b271206ba0dcc6c90d8e232413c80e1048506de11a85eb04e905260a491e5100506d629c853d0801066e0d4818f0f22066a0d5c39d0f220eda0cdc2ff09f9063e23f83c30599062e1e184850cba0d420b5c0e5035d052e19a83c3091104d67db83971f69037624683b706920fd2063c3e307cd00960e6875f001e037401280e9095e12d406384ef2cbe04d400e813d84da0e84165413587f24b8cb0e8b2a825b0dc420984d481d3009406e80e9018e161436886d50d2a04d2074c0c7004a0374074812d068256ca096c02501d2031c592919904ae1524a1b87890f0e1c1c2b740e9804a1fd409440c7804a01c6190831f025100de13e864d06b900969a8801d0006028c074800f025a03740e68003004a4fac0de8076804b01c49a881090ea6031c01284790a3e0ee41158332804b12ec2068037004a02d201bc4af017258ec07881ef006d031e14080b5027a147c1dc82fd018d04f625d840d004b13b407b83c30049031e28f83b908ce0a0c0f180c6825b4d440944107891a118c1db810706a504a6001865b065503760078003025204f42a081672a0e46941b580b7035e010c296814b054e53ac09680dd1502039c25a801482970dac05b81af1fbe0acc2518343242a052a0aec69f12d9052e509836503d609ac0ee9564827b003c1b580b729324dec489828b1506152407880e7096a29040ca80f1096a0f9c0dd86c70f1104a62379406824b42dc4a290c48207076417c40eb879a078c28b40d385520d32067c2010316063c79140038c1204a4afa81b70032000c06b81e902060d3c1b380cf01d604940e6853f064a203c0e980f70f2205ac06984af0295034e06b853f064a203c01a81d303c2073409e829901a60574284412581ae000c0f480192bea079c092416b84b603dc18481e302d5049612d884b0002074c09281cb0f22078c1cf4125824a0bec0da83a2824b06e41b790b081d757d447b854712ee000c0f481fb0002232c93188bf0356022c10740cf800607a43378fa9019e049447b897712c603ac04380b101e212d410741258b32040c1b395f5024a501c19241258206000c0f48fa906721664943866702520d9c14e863d04e5040e09495f503360bac0818125005207320cdc129036e066c94980d7003208241d581d1058a0af415f82cd061e218432e823f2c52074c000423f81ae57d408980290a9e0b44a5c8315019e08fc32687ea83a34a4c09481b704120eac187820925260eacafa801901ae066c12481d1016a044c2af825b010a1e44202858883a3096cb14836f000207440e5816a849315e42da881083a3078c1e7833103a20e7a104d5f511ee040cb14800103f7035c12d80190ba60f541a8836303961d320cdd29301ae0064afa85c70652034c12d81cd0212066c47b81032c5214fc000803503a61e4435e816b03c60ee20e9c2bd03c60e720cdd5f502120eac0149629064a04f415e909d073904f6000803507561e441d28209213a0ee2094c609009703041b59643063a4dec05b88790a92157c1d583a70f8e53ac09e800303d20e44a208679001a00f4025864f01e21b2425a812907cd04f600181e9074e035c43c80b700320c74b2195f5039a04f43e391fb064a0dbc08281fb0336074c124848d076e167c37583590b52420c32a82ba84931e440ae82be83a712fc3c884a683370c940cd81d302ba4f0c26386eb091d080678d818d214903e669d80f9087e0aba0c9c61b0c8a4c6c015824881f30804143808d09560eac25984b503d2000c0338d3b01c64384144818521523ef407c91df249a117c17481932542004a143cd3b02e9080669d8175011a12ac1d58fe902f6438201fc3fd0b7e4b94035803f265e07e40478287040218720ffc6cf052e07a20bac2d302ea07fc203912a85a744e48b783b522a50b2e86090d1072e43a2157d0bb21920e5c8704289831e438213fd0cb217a0e5c871426da13e42841cb90a484ab071c2ba90f881bf037c86242498bca09249514253a66e0ce42b981b10b26262449384d0843f46dc342421d8392357a10cd37125c64cd413f420d84320834203840b1eb508367a7839522a5058e106816284333d848b7840922ad084e1098f5b1e8610647b04213842644e41ca91408427106c12e916e8407043445041ff82ea45020e8c79110c1025e6af8097184a19640e88db483af4c5445c80f080a3014485b90d3082e3c8a0e7c72f11f1064e2a4854b0325070e05b8a1304d5046e2be811b0756070c0e485730ae2028a0e1c573062200720d4c48d07860f620c9d24b0a150646342853321ed01c621d825300e21fca0bbc7430e8a18f449281da82eb10641cb9156828317449959516821f430486883e51e5903ee5a285ef0655037e79183e5216d027e20483971e3902660ff83b508324312048c32b0b6612b41d5407b83c6000203bc1ef0001018e1bc801e80b303ec25f8301076d015e14486f7150901564c382350b4d014e04c847508ad0146028841503da3c72028cf2104ba42d2016cf2d082a4372000c0591dfe000480e802d0452409a016c0591dfe01447e48053204a05f402a902f25f6155c8108057084a10bc438901f0f7600b40bb4057a04a016477f80511f9205f402a902f0aae4084000901d23ca33a202ac001203a) (q (ReplayFast.packedGroup 6 0xe3c13b833d11920064949907e827304e4396869708b904e61c781430272051e31e86c3126104e61c78143027204a20a1c7232bcd04e60ed85fd01b104a601286d281ff0d9c21640dd80320fec06e846281eb24fc0a98d74816b000c18640b182560002056c1cd003a17341ff8111005a02d40e6801d025204e405880ad004a0d5433583a3076220844119189117a052ca4480ff04364fd423340b1828604a407a802d016a009407780f101aa034405888a9122a06720a1c02d016a0094094814302a2051c1f680ed01e2021c5184143825200b405a80250346067c4808087010222a40c341118006028a016c01d039a173405a80250252043405a8025025200b407a94c902220364055d32f1fae16fc2e080aa822304a405a8025266222bc000808d01ea050c08d9497018900b605a80250222062c321802c8317057c46593b2821b02dc48980f0816b011c0e68129038e07a400c866b016a196487b86850b8a02fc94988d723d20ce419e810d146209ea096c003039204b41b0416b8006150449741698ad607a40e3849882970af49fa82cc8293428c8528393214d050e00080d925f2050c0a481ed214a085c8374149914e428a0a1d09f042e41a204ac095127d04e600181b4826f58543a34131a7220caa093c4050169046e1368217027104469a78110805301040144111a3a2532407940ab8d4e07fa050c3bd00ed026e1ca90c680c7018c1bb837506e604c4a4993eb089901e618580030871012e3ee96b324a5001e3ae834b067e0c541588006808f1a8c12a4043a1d2430412e8f2c805f071c0c84013802629b2016c02d21d100a602380f0804b026c25b801d096e0094014804b00b900a603c802f0f2212dc00f402580f200bc3c8809b096e12bc25a804326d23054012818f0c760c8418a83ab0052196a021c02f00f21e4425b801f096e010c05a84b7008612bc1ba8079013604242488231004a1d4c27680f70ad6197405580ad050611b405092a52852049c1d585d50cad02ae00185d90221026e0a180ab023601e401784b7071a069c1649367013502ae25b80aa8263000c28240ab822e017204dc0ad04c203da03cc4b7039900be25b8019010a046c25b8131003a00bc25b805d0006026c25b84af026e0a540509429022100be25b813100f2012c06b809b095e12d405180ab07b20b3426281c9075650a401780e5079e06841b68466815712dc03c80ad096e1aa402184af013604c406b80a3009612d49b4814906f60af41ea81c906da0eac0558478829312bc25b809b0262035c0e6804b096a007c32d8525075602ac23b4131826212dc1c64131826e12dc0a181cd0ea6026c02181a706fa4da408b80b506b64fd445d80f7050604c402e4143896e4cfc0564137896e12bc276409b896e12bc276809b022e026cafa84b7026e073402180ad013600640128157016a0d6c9fa88bb0146069c02e823126b24d9c07b4137a67e026e25b8025003212bc021809b075604dc03c825b010a13b400e80b50ad619742c48309062603da09bc4b7003a010c25784b7039a02b408480250a620c0c05a812d8746208c45e93f509d9046e25b80430169026e25b80030cb501e603c933f009612dc00c84af096a026c0cd809b096a12bc99f807902360c6c0969211096e18ec00e412d813612dc25a84af00864cfc03c811b063602d400e863b0f560524096409b896a12bc03c809b026e050a0a4c8b923e64c541c58001044609142134143a18222e40a44137896a4844860409b826e12dc25a84af0032010c99f8079023624fc18d8717071e0f040d4830902861b2487b810f0316026c1e74143896a046c49f871721a20ed4878413782360c6c858412d8f5647cc98a959c823712dc25780d7267e197a088c657075503860a1800103c606ac1cf409b8c6e1b1c02180e3266209ec09b94f480f315e403c80e1147e06c203cc079096a0e3c1c1827504f61a4c063809b097a039c05880a71286017c48740c78af20394a1481b1024e023a04dc0d7096e012c2cd85790492039c19f805325360fb203cc5790096035c25784b5096e0cf41a5823b047a115c04d80e501c202c40d98249142a081436380790432166c27183e681370cf4b12407980fe250c94b807880972d3425b823d09ae0092021c043046a000c25a804b23ca12bc1b58169149219ac4e986c9116e091a021c04b096a010c072806906d6244c3e181ae8087012c021806f0221010e25a804b0006479405b836b2c8606bc073804328da026c12c80c6822302dc0734105a1a20ed486040558472076496e404b809603940718055096e12bc25a836b02d6000c489964326f600f427983ab011e00942a5854900d60a9ca808a2f022204b40824111a6f615242a594ed023614541cd872b03850416a808a13004a143402e8f890d8a1b1c93e8243056e09ac396927e809728bc25b84b5095e012c1d58003020a0dac05b807d0222530c0ca8f1d088a06a2088c4b701ed041600180b70096015414980e706d602dc00582f30545012e02a84b7095e12d40259391065e006428080b706d652640d7964306620c5c0828025032a052c24482bf2d0e1e4418d845b0991012e25b9391003a012c25b8055014606e405b836b199a0a2c0738347068608dc088831b05dd06e625b8019010a0d543a980ad199a5264117856101ed) (ReplayFast.packedGroup 6 0x15417a872d0e4600a60ee80b704bd009e0108315007600144c18027011e49d403492a8804f0c5432195dc8043001c0028025004200a40168027006600d4906803701e63c1c03489bd022500de012863700de3c1c0774035862a0a1495480d9039e190c19c8215038a13cc02840338e5e0c541428033006a073cb2b8339081e4cba013c021000e0014014802d062a00940138033006a02acb2b40359196190c99880508067232c906803305c23f4c0049206806713a499740278042001c0028029005a0c5401286a9000600640008033044a088c01b920d006a3c9401390c71e0e033431390ef03fe41fc22c8337109a2144916886d00c23f9c9998fbb21be062414f84f7084900d60028037004a00d403780ee806f001c00280010066085c1118021005200b418a80d91e1a00d6003800500020084014802d062a0a1400186430c6e21ec78380350e7e0aac01b8339037d00de0108007000a00a40168315023500d61619333116100ce003800500020084014802d062a00cc01a8f1b006e190c43d80c504d900de0108007000a00a40168315004a05240108007000a00a40168315000200d478d8033004a0064046808301b20d9c7838885042a16fc2e481ff060e1a2434340358042001c0028029005a0c5401a8227214d00d60108007000a00a40168315004a428c3218415214900ce0108007000a00a4a2f802c805300840038005004a000c3bb80e9001e0ad41d98709039a15040b380fb082200a400080331dea53247ed859f073207243164033800601f41138643049900a66d58ae8804300940504007a6a24d9c5178025000e1b4c31e81f500ed007e23c807b0771001e5178007267e0eb418f93fd000a000c9c881670a8200640ab8025003e1b54a04945d2a723f2406180352706074a00fd33f075a000c9c8800702ce15040e686c30e8a1042003c005000e0e1c9ba83190e5e0cec0ea82f102c22212003d3fd000e001400c8a2f0549001e9b380250daa18dc3ef9391000a000c1d6898d058e1444937804b1faa029ca3e80ee800b001c09881cd000e000c014868b003e0dfc084800501f614741fd83790f22360c46a8829150e04bc1d14005803e00940028b57015a0c6c3e8401f804a00145ab80ad039a001c1d5831b00da00a4345801d14860d54001801f0146049c3c88a16800f00940028b57000e008416f81f1015900a601280050da10086012800516ae008401980ac8043001c00280250daa1b441d69361067605da003c021005200dc1318007050a0c54012958d06ce1cdcacd8a310ca20c1c077806718b100de99f80250067290c1de803302b60002019c003006500a6002800300521a4c34b82e300424cfc15881cd14864c740838033839202c2010c025000a2d5c0104029804a1b42002c025000a00dc010c1170159001601993eb039a17340028029009e047c010404f871e00940ef80ae80434fac0e68655000a00a403f88bb2312018c0108205004a0c4c086809528121694788801f071e54443bf93db0d161c4416c83d3027629b41f68119009d01feafe806d8ad615a408f87d1094100a60108207039a1954036802900c60d5404489e7015201fcafe856b016902260e6802906aa018c03686550112027403f95fc813b07342b48a4306a102260e6802906aa018c036800500420814103838f0caa000c03f95fd245e4fd42b486e50942077c054828d075e15da03fd33f0006231c41483a3025e03fc187851c805301b40028021040a4cfc9f581cd071e1954001840105ae01fc2468569148604241a98a17079209040148285060a0c1c1b3931e80ff4cfc9f582d70006100403680050042081410381cd071e19544f381dd015204241a983d90ad64fd450b88bb0d16462416c8a1529121c4412481ad108e15e40ea833f0202272c404406da7d60bdc019d33f0039001699f93eb062a0014521801928120382002c0050d861d14321863100420b9418a831b05f6081c0fe933f039a19540128a430066279c50a91e5015213c41d592f902e6239c20a83f31ea500ce084802900c60e8c4118825117a1f9cafe8569092601f4116402987f60d4c1db848d0a761bac04e4005862a0c6c0108207267e009400186d31b3e181401484e700da279c0ee80a900660efc1d585a305c2001409581c902b501b601080250da600a4302831506360bec99f93eb039a00645218109281226b41d5810700c60384096402980420094369826f0c0a367c172831505ce081c00c8747027e17e41718c4b04a20dac4d683ba804304e409486490d86050c036807f0042513418a8025027e03ccae88fd50082065a010c06d027204a432486c302861a5c18a838f004a00642a18747026e0a3417c81590052057c044802108bd00a618a831b004a47fc78295c30c0600a4b41406da67e4fac09c81290c921b0c0a18697062a0c6c1c780250006166c0818543028e00cc125828d05f2008c36d82db05ba4b3a011c003051e0ebc011806d02160a820a3c0250032233c2fe80e11381040e09c81290c921b0c0a18697071e009400187170e8e03cc2fc838100660a340814143804a1cbc0ec85a30bfa14dc0cb41298272009409487430da504a60a1838f04ee0d1c09c831b004a0be409486d3071e1d1439a8146825309e406a8277068e000c0b2810102521d1437181468287)))) (q (q (ReplayFast.packedGroup 6 0x7246b34019803242e486f825d1e4901de160817080db011c10f406185aa072404b40578e8a22aa026d0951f3a099c8bb400180720002022c013007200048f28045276501262de8ca4808b004c01c800123e6057c01291e523d616fc00b81f903ea011402480e7048605340db800a807f19b40b683df016601b2009c00301e6001402e9429023a21d42ff80568007007c00085530a9203940718003002500a613f82af0d5a0b2a000c199011a0204000801f23de479401f80d880231064008401d9f1610647c240018002007c07294288003023403088b9034a023403088b9003e0394012800100e642dc00d90e921c643847b986ad08ca36d2000c01f000201840cc808d004a013445c83ad027a023445c8397034a01cc00d82cb04fe42ec3568d5c8003007400f802900c202340d290c723e6089400040038406000a039c193000500fe01f800280e3094c001406f82c6000a036c271000501ae134800280d3060c001406599de000a031c615000501862d8800280bb1384001405ba94a000a02cca1f0005015e446800280ab5a7c0014051a66e000a027d405000501369a98002809731040014047a68e000a021c8a1000500ee92c80028073163c00140378ada000a01ac593000500ce2598002805f12b4001402d8b5e000a015c573000500a600180e5010e023425b85b125ee064c00d82af21963dc485984651b6a1ab4868401f8b66000a00ec1992142000c2d88199011a0fcc1cb801d01ca09b4a1488b8803b000c0cc808d24be075c880401b802e519a00cc019216e106c7914019872a106478e401782f24e744db4011800612b469d83db21761aac85e400fa77e000a003d0810005001622383e68007001400d801d00220d7c0018389267e02dc9fe800f0fb9000e02e8019010a000c9fe801080070044001801b000e00140e381e902224cfcb21801706b2007c2c684a711d211fa00fc007000a071c26288e90941005e00e80f6801f05041b44003803a006c003816f000a071c001801f0eca003c1b580292526590c52180dd002e10b405a807902d100a600d801f0eca001c0018019043a0c9a013c625004300848f5401f80364694007800702de007402c800302ce15041928fde803b001c0b7800326ce01c400e801f0a5a009c00785411fbd007e00e801f114601cc3e4401d800a0074023401f803602dc00f8304804f4d9c003816f000602b40078166804301ac01c401f803608dc1b2801d000e05bc00281c7008e3c04016401d85be007c00d40118022007200dc011003a006400280208023000c05181c9000f0cac00380c1017e22640f98076800f001400c802f000e19aca4c80b726f602f42a4800503761e240234007800a0064003866b29320dac05b86a1017a4a8c2e4859c800f001c00281e9003214cc34290eb083a02342278f270452089c11090a9000241cc18d95ba800f004499f8011000e045c9a740118022009c097801b000a071c8584027800e18840028027269e53f44518046804f001400f801b0022001c31081c721620d9c2968057050a0e3cb2e80ca803f098c06d80ac803700440038621000a071c905801b062a1d0c955851102d5006e00386212416004400281c7064a0b9c00f801b1e0e483415c8f2d01a63fc4874817d0709007e0088007064a0b9c310920b000a071c99e80011fe243a44a680eb02fa007c1488f2d10de04fa00dc01b000e00149078a48803700441928007046a1884320824b06d607da008c01b0636009c01580d10052023444881a302320042014c01b063603d400380270056139c0688621000a00a432281450bea29b4011402b804e01bc003402381be008c04f90b2804f001c00d831b004e18842c3824e804f006c18d80271aea00a6003801b063608141c78621000a1914907802b02fe0f4c02d8076804f006c18d8027028a001400c808d0466039c0a7802e804f006c00284ff0fa212e4076401b800e188400d83230559006e00d80070dd2537400281c70032039c05c8190803702b40038621000a006414d934e800f006c003802726ce350a00dc01b000e009c6a18005005200cc3e48263008d00ce00281c7015a00b6007816a8053001c489801a804f006c002801906d602dc06088fe80434ff4017401b800e006c013800503d200842ef81cc804f15f405c8005003217c42e286810c8a192c21f843d090d006e00281c700320642003c005038e1ce400380290036232c98983c52b85006e0138005038e1d1487d8029000a071c79690e92182006c2344027800e00a400281c723e6010a003c0290bee00140e38007004e13ac322861b0c3e043c00288cb00ca01341218785008d00a600281c72af9009e2f88005038e001c12b864501e2187c23d810e8047037c04f825d1e3d008600281c721ed006e067818d03024ab47dc4007895603c405d94de800b00940108005016e03c2002c021004a04340108005139e0eac0018657006500160108007004a001405680e90752233c0f286fd02b900160108365000a009414282b5062a5454013802d0c860234041803500aa006c014927d0dee279c39181ff00460bd200dc00300420c5439682f502ca006c10540298052008201ac02d0106001401080251e0e22142e5896c8067001c00e402d804e008418a803b050a54541b281330042000c167808f00d2) (ReplayFast.packedGroup 5 0xbc01580e7002647cc30293b2804300940134013806600940018021007a035c0398012807b0084001802500661a8c01e8345004500f60108013006b00940018027806601ca010c003002b00ac01980268007012c0128d5d004a000c0058021005e00cc00a806f006a00ee45c820e806b01942248dee805b00b4204809a805b3c7c2038f24802b00bc019802123e6000c00a800b005a00ec06b803504224eca01ac02f006600ac0208035117100ee01280150006002c03d8091005e00cc8f9804b0056011c021806d236e014402e805f00c20ce416c820d01c600ec1bd81c916e500ee106848b2c9212542038123009a323a01ac043022a01c2016c033005e00241ef803707c217fc8c9807b012200b403e917922ba101c8b840218006002c00a802b000a038c01d8013804a00bc015806d0069002e01580330041000e001862b00664794012802f002e16fc00a8013001600d41ee857b07c201640208076806b00cc01780130122012c015805702e9002e019800323ca0054017862b0b7e00ac00583dd000a038c01d400b80664794017801300b2002c002857b07c205c406480fc801700dc01a802f0066038c0e0803d00d200341f08a968007005401580330092099400180910016038c7c4837102f6112c022803b80760142022c067004a02440258033018e01e2005c02f002a012413280030b7e00cc005862f000a0f742bd83e1009e05c407e82e90ee5002e017802b002a16fc019808b009e0f7400c4003805e16fc01580330026000c04583f701ce0114433800b07c20062024c02f002a00ac019804902de004c04583f700c60112024c025005e005c2df8015005600cc048805301c6012406b80d501a201ac42383dc80d7012c01580330426015e8db80608093038c012802f002e16fc015803300ae084c02391b70091015e071802f006601562bd91f30c7d014e0128279191d0056012802f002a188430f803300a6038c97c8279000602446478f89030a05ec22584f30269014e00a802f0c3e16fc019802307ba15ec01b80fd005a154402b4015805600cc01286450bea005407387b50045005601980250c8a17cc2fa80330056000c00a805500d500ae01980e500a600ac01c80752c3a008a015c02b005901d6019805301ca0062030c02f004a0182029d307006600bc98a88750b82014c2df80e500e901f6025802f004a00d43b68061808e018203ac03700fa39dc79290df081201d4863407d806e0f0403e8e151e46101c78f8075a3d6251403a8039252e49e203ec037072a102c73a8125218a00e494b842a80f700bc0198012807b4ccca3f803d07220554196407997aa)) (q (ReplayFast.packedGroup 4 0x292004c0210caa000c0198028800b00cc0028023000e00ac019804f011500160028003006600242df85f50bf6002c006400f803a004c01e400d805a554a004c033005e0f84004857b000e000c02780fd02e20034090831b007d003601780330af6001c1f08009001a013c0b8803700b60592002c02b01ce00bc0128033002a01cc302807b0122001402a8007006e0094007889e800b009400a803300e60012003c025006600640398007004a00bc019801b0031001e019802f000e0f740018029003200ac45787b501cd007600990ea803300cc02191e50076009c017800707ba00ac8758f752172002c00c907121be119431280e325ca000400e90ed0852024413383711901010e019802f000e0f740d2403b806600bc00383dd004a005c00581a4804f00cc017800707ba000c01280110caa005c021803b004d010e017802525324e749484011802200cc00a80988023000c01980110d5642f420c95528023000c019817504260044aa9403da1ee1ac4879403b8d6243cc3d590bd08360ed479483fd2195009e00581048027004c01386ab21f1009e87880138d5a1ad48764007804e00cc0128007113e000c015802f00da004a013c5bf0015004e01d80288007004c001802f004a00cc013804111720f8401ac065113d009e01a80030066) (q (ReplayFast.packedGroup 2 0x14001808b2696000401c84bd24f2253c93a4003800a001c001802f004a00cc00492f9008251541f08035001d00260018033001200a401780250066006c01981a4801300240038005005e009407c801700ca47a2004c00501c6001c265802b0caa002400890b91eea3e2c2f4809308ca00c41e888310f7e) (ReplayFast.packedGroup 0 0x3e001c01b802b0066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33234 : (runProg 6 (evenMask 217) (s33234,get4 s33234 0) p33234).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6505 := (m.poolC false [27, 43] [12] 0 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [12] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 63] [12] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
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
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h24 h39 h72 h78 h80 h84 h88 h103 h108 h124 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s33234 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3568,(R Z7363 u108 108),(R u1 Z5 1)⟩,⟨(R u20 Z942 20),Z4548,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R Z1817 u103 103),Z5426,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2557 113),Z5849,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3759,Z7583,(R u72 Z172 72)⟩,⟨Z1254,Z4691,Z1254,Z1254⟩,⟨Z1967,Z5552,Z1967,Z1967⟩,⟨Z2782,(R (R (R Z6489 u24 24) u88 88) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4091 u39 39) u103 103),Z7689,(R u65 Z447 65)⟩,⟨Z1416,(R (R Z4994 u39 39) u103 103),Z1416,Z1416⟩,⟨Z2211,Z5657,Z2211,Z2211⟩,⟨(R u124 Z2984 124),Z6795,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u16 Z576 16),Z4364,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u29 Z1567 29),(R (R Z5227 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2382,(R (R Z5753 u39 39) u103 103),Z2382,Z2382⟩,⟨Z3237,(R Z7094 u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R (R Z7503 u24 24) u88 88),(R u65 Z31 65)⟩,⟨(R u20 Z999 20),(R (R Z4590 u39 39) u103 103),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1833,Z5458,Z1833,Z1833⟩,⟨(R u113 Z2605 113),Z6008,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z3830,(R (R Z7634 u24 24) u88 88),Z247⟩,⟨Z1328,Z4732,Z1328,Z1328⟩,⟨(R (R Z2054 u8 8) u39 39),Z5579,(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨(R Z2836 u103 103),Z6556,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z500,Z4198,(R Z7726 u128 128),Z500⟩,⟨(R u124 Z1455 124),Z5012,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2251,(R (R Z5682 u39 39) u103 103),Z2251,Z2251⟩,⟨(R u124 Z3028 124),(R (R Z6821 u24 24) u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z615 u108 108),Z4428,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u16 Z1625 16),Z5247,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u16 Z2448 16),Z5777,(R u16 Z2448 16),(R u16 Z2448 16)⟩,⟨Z3319,Z7180,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R Z7521 u128 128),(R u65 Z65 65)⟩,⟨Z1095,(R (R Z4624 u39 39) u103 103),Z1095,Z1095⟩,⟨(R Z1865 u108 108),(R (R Z5484 u39 39) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2668 124),Z6212,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u78 Z293 78),Z3876,(R (R (R Z7651 u24 24) u88 88) u128 128),(R u78 Z293 78)⟩,⟨Z1356,Z4955,Z1356,Z1356⟩,⟨(R u109 Z2116 109),Z5603,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R Z2866 u24 24),(R Z6640 u108 108),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨Z536,Z4228,Z7754,Z536⟩,⟨(R u93 Z1489 93),(R (R Z5032 u39 39) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2306 45),Z5712,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3082 124),Z6842,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4467,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨Z1712,Z5267,Z1712,Z1712⟩,⟨(R u113 Z2507 113),Z5800,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3382,(R (R (R Z7237 u24 24) u88 88) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,Z7562,(R u1 Z103 1)⟩,⟨Z1146,(R (R Z4648 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1937,Z5520,Z1937,Z1937⟩,⟨Z2762,(R Z6424 u108 108),Z2762,Z2762⟩⟩,⟨⟨(R u72 Z383 72),Z4063,(R (R (R Z7668 u24 24) u88 88) u108 108),(R u72 Z383 72)⟩,⟨Z1391,Z4975,Z1391,Z1391⟩,⟨Z2170,(R (R Z5628 u39 39) u103 103),Z2170,Z2170⟩,⟨(R u113 Z2934 113),Z6720,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z558,Z4328,(R Z7797 u108 108),Z558⟩,⟨(R u93 (R u78 Z1529 78) 93),Z5208,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,⟨(R u45 Z2330 45),(R (R Z5731 u39 39) u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3169,Z6869,Z3169,Z3169⟩⟩,⟨⟨Z883,Z4515,Z883,Z883⟩,⟨Z1761,Z5292,Z1761,Z1761⟩,⟨(R u49 Z2523 49),(R (R Z5824 u39 39) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3498,(R (R Z7333 u24 24) u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3574,Z7371,(R u65 Z19 65)⟩,⟨Z981,Z4555,Z981,Z981⟩,⟨Z1821,(R (R Z5435 u39 39) u103 103),Z1821,Z1821⟩,⟨(R u49 Z2577 49),Z5862,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u72 Z180 72),Z3764,Z7602,(R u72 Z180 72)⟩,⟨(R u93 Z1287 93),Z4703,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1973,(R (R Z5559 u39 39) u103 103),Z1973,Z1973⟩,⟨Z2786,(R Z6508 u108 108),Z2786,Z2786⟩⟩,⟨⟨Z479,Z4099,Z7697,Z479⟩,⟨(R u20 Z1424 20),Z4998,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2235,(R (R Z5664 u39 39) u103 103),Z2235,Z2235⟩,⟨(R u124 Z2988 124),Z6803,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z581,Z4378,Z581,Z581⟩,⟨(R u93 Z1581 93),Z5231,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2394 45),(R (R Z5761 u39 39) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3261 u128 128),(R (R (R Z7111 u24 24) u88 88) u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3619,(R (R Z7507 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u20 Z1009 20),Z4596,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1837,(R (R Z5465 u39 39) u103 103),Z1837,Z1837⟩,⟨(R u113 Z2615 113),(R (R Z6056 u24 24) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3849,(R (R Z7638 u24 24) u88 88),(R u72 Z276 72)⟩,⟨Z1335,Z4925,Z1335,Z1335⟩,⟨Z2068,Z5586,Z2068,Z2068⟩,⟨Z2840,Z6572,Z2840,Z2840⟩⟩,⟨⟨(R u78 Z504 78),Z4207,Z7735,(R u78 Z504 78)⟩,⟨(R u29 Z1470 29),Z5017,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2260,Z5687,Z2260,Z2260⟩,⟨(R u124 Z3032 124),(R (R Z6825 u24 24) u88 88),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4436,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5252,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2456,Z5784,Z2456,Z2456⟩,⟨Z3326,(R Z7208 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3675,Z7528,(R u65 Z69 65)⟩,⟨(R Z1118 u24 24),(R (R Z4630 u39 39) u103 103),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R Z1869 u108 108),Z5490,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2708 113),(R (R Z6248 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3880,(R (R Z7655 u24 24) u88 88),(R (R Z323 u8 8) u39 39)⟩,⟨Z1360,Z4959,Z1360,Z1360⟩,⟨Z2133,Z5608,Z2133,Z2133⟩,⟨Z2878,Z6656,Z2878,Z2878⟩⟩,⟨⟨Z543,Z4235,(R Z7769 u108 108),Z543⟩,⟨(R u93 Z1495 93),Z5038,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),(R (R Z5717 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 Z3100 124) u128 128),Z6848,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R u16 Z783 16),Z4476,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1733,Z5278,Z1733,Z1733⟩,⟨(R u113 Z2511 113),Z5807,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3417,(R (R Z7308 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3725,(R (R Z7568 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R Z1169 u24 24),Z4654,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1946,Z5527,Z1946,Z1946⟩,⟨Z2769,Z6440,Z2769,Z2769⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4074,(R (R (R (R Z7672 u24 24) u88 88) u108 108) u128 128),(R (R u72 Z401 72) u80 80)⟩,⟨Z1396,Z4981,Z1396,Z1396⟩,⟨Z2182,Z5634,Z2182,Z2182⟩,⟨Z2963,Z6751,Z2963,Z2963⟩⟩,⟨⟨Z562,(R (R Z4339 u39 39) u103 103),(R Z7811 u128 128),Z562⟩,⟨(R u93 Z1533 93),Z5213,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),Z5736,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3182,(R (R Z6947 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨Z900,(R (R Z4522 u39 39) u103 103),Z900,Z900⟩,⟨(R Z1786 u39 39),Z5297,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2528 49),(R (R Z5830 u39 39) u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3527,(R (R Z7338 u24 24) u88 88),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R Z7394 u128 128),(R u65 Z23 65)⟩,⟨(R Z985 u84 84),(R (R Z4560 u39 39) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1825,(R (R Z5446 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u49 Z2587 49),Z5871,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z194,Z3794,(R Z7615 u108 108),Z194⟩,⟨Z1304,Z4708,Z1304,Z1304⟩,⟨Z2030,(R (R Z5564 u39 39) u103 103),Z2030,Z2030⟩,⟨Z2815,Z6533,Z2815,Z2815⟩⟩,⟨⟨Z489,Z4114,Z7707,Z489⟩,⟨Z1440,Z5003,Z1440,Z1440⟩,⟨(R Z2239 u108 108),Z5671,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z2999,(R Z6811 u108 108),Z2999,Z2999⟩⟩,⟨⟨Z585,Z4402,Z585,Z585⟩,⟨(R u93 Z1591 93),Z5238,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2411 109),(R (R Z5766 u39 39) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3268,Z7137,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R (R (R Z7511 u24 24) u88 88) u128 128),(R u1 Z42 1)⟩,⟨(R u29 Z1044 29),Z4608,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1848,Z5471,Z1848,Z1848⟩,⟨Z2628,Z6120,Z2628,Z2628⟩⟩,⟨⟨(R u78 (R u72 Z284 72) 78),Z3856,(R (R (R Z7642 u24 24) u88 88) u128 128),(R u78 (R u72 Z284 72) 78)⟩,⟨Z1345,Z4930,Z1345,Z1345⟩,⟨Z2073,Z5593,Z2073,Z2073⟩,⟨Z2845,Z6596,Z2845,Z2845⟩⟩,⟨⟨Z518,Z4215,Z7742,Z518⟩,⟨(R u29 Z1474 29),Z5022,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R Z2267 u60 60),Z5693,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3037,(R Z6832 u108 108),Z3037,Z3037⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),Z4446,(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5257,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2485 u80 80) u128 128),(R (R Z5790 u39 39) u103 103),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3335,(R (R Z7215 u24 24) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3692,(R Z7538 u128 128),(R u1 Z89 1)⟩,⟨Z1128,(R (R Z4635 u39 39) u103 103),Z1128,Z1128⟩,⟨(R u109 Z1905 109),Z5499,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2720 113),(R (R Z6353 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z329 72),Z3884,(R (R (R Z7659 u24 24) u88 88) u128 128),(R u72 Z329 72)⟩,⟨Z1374,Z4964,Z1374,Z1374⟩,⟨Z2152,Z5613,Z2152,Z2152⟩,⟨(R (R Z2890 u88 88) u128 128),Z6676,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z547,Z4248,(R Z7776 u108 108),Z547⟩,⟨(R u29 Z1501 29),Z5043,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2318 109),Z5721,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u124 (R Z3104 u108 108) 124) u128 128),Z6853,(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R u124 (R Z3104 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u14 14) 16),Z4487,(R u16 (R (R Z798 u8 8) u14 14) 16),(R u16 (R (R Z798 u8 8) u14 14) 16)⟩,⟨Z1737,Z5283,Z1737,Z1737⟩,⟨(R u113 Z2515 113),Z5813,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3430,Z7314,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3732,(R (R Z7572 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1190,Z4659,Z1190,Z1190⟩,⟨Z1950,(R (R Z5534 u39 39) u103 103),Z1950,Z1950⟩,⟨Z2773,(R (R Z6460 u24 24) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4079,(R (R (R Z7677 u24 24) u88 88) u128 128),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1408,Z4985,Z1408,Z1408⟩,⟨(R Z2186 u108 108),Z5645,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2972 u60 60),(R Z6757 u108 108),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u16 Z566 16),Z4347,(R (R Z7826 u108 108) u128 128),(R u16 Z566 16)⟩,⟨Z1553,Z5217,Z1553,Z1553⟩,⟨(R u109 Z2358 109),Z5741,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3207 u128 128),(R (R Z6973 u24 24) u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z929,Z4527,Z929,Z929⟩,⟨(R Z1791 u39 39),Z5302,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2549 113),(R (R Z5837 u39 39) u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3533,(R (R (R Z7342 u24 24) u88 88) u128 128),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3594,Z7495,(R u65 Z27 65)⟩,⟨(R u20 Z992 20),Z4576,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1829,Z5454,Z1829,Z1829⟩,⟨(R u49 Z2591 49),Z5992,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3823,Z7624,(R u65 Z227 65)⟩,⟨Z1321,Z4720,Z1321,Z1321⟩,⟨Z2047,Z5568,Z2047,Z2047⟩,⟨Z2822,(R Z6541 u108 108),Z2822,Z2822⟩⟩,⟨⟨(R u78 Z496 78),Z4120,(R Z7715 u108 108),(R u78 Z496 78)⟩,⟨(R u124 Z1446 124),Z5007,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2244,Z5678,Z2244,Z2244⟩,⟨(R Z3022 u60 60),(R Z6817 u128 128),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z605,Z4422,Z605,Z605⟩,⟨(R u93 Z1595 93),Z5242,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2424 109),Z5772,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3278,Z7146,Z3278,Z3278⟩⟩⟩,⟨⟨⟨Z61,Z3644,Z7517,Z61⟩,⟨(R u93 Z1077 93),Z4619,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1856,Z5480,Z1856,Z1856⟩,⟨Z2660,Z6148,Z2660,Z2660⟩⟩,⟨⟨(R u78 (R u72 Z288 72) 78),Z3868,(R (R Z7646 u24 24) u88 88),(R u78 (R u72 Z288 72) 78)⟩,⟨Z1350,Z4935,Z1350,Z1350⟩,⟨(R Z2077 u103 103),Z5599,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2854,Z6620,Z2854,Z2854⟩⟩,⟨⟨Z531,(R (R Z4222 u39 39) u103 103),(R Z7749 u108 108),Z531⟩,⟨(R u93 Z1484 93),Z5028,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2299 45),Z5704,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3043,(R Z6838 u128 128),Z3043,Z3043⟩⟩,⟨⟨Z724,Z4454,Z724,Z724⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5262,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2492 49),(R (R Z5795 u39 39) u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3355,(R (R (R Z7231 u24 24) u88 88) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3712,(R (R Z7551 u108 108) u128 128),(R u1 Z99 1)⟩,⟨(R Z1142 u88 88),(R (R Z4643 u39 39) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1924,Z5508,Z1924,Z1924⟩,⟨Z2749,Z6408,Z2749,Z2749⟩⟩,⟨⟨Z340,Z4054,(R (R Z7663 u24 24) u88 88),Z340⟩,⟨Z1383,Z4970,Z1383,Z1383⟩,⟨Z2159,Z5620,Z2159,Z2159⟩,⟨(R u113 Z2921 113),Z6704,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z554,Z4322,(R Z7786 u128 128),Z554⟩,⟨(R u29 Z1507 29),Z5050,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2323 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6863 u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4506,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1753,(R (R Z5287 u39 39) u103 103),Z1753,Z1753⟩,⟨(R u113 Z2519 113),(R (R Z5819 u39 39) u103 103),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3470,(R Z7319 u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z139,Z3738,(R (R (R Z7577 u24 24) u88 88) u128 128),Z139⟩,⟨(R Z1197 u88 88),Z4671,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1960,Z5541,Z1960,Z1960⟩,⟨Z2777,(R (R Z6476 u24 24) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z434 65),Z4084,(R (R (R Z7684 u24 24) u88 88) u128 128),(R u65 Z434 65)⟩,⟨Z1412,Z4990,Z1412,Z1412⟩,⟨Z2198,Z5653,Z2198,Z2198⟩,⟨Z2978,(R Z6772 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u16 Z571 16),Z4354,(R Z7836 u128 128),(R u16 Z571 16)⟩,⟨(R u29 Z1557 29),Z5222,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5746,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3216,Z6989,Z3216,Z3216⟩⟩,⟨⟨(R Z933 u84 84),Z4535,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1812 u103 103),Z5309,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2553 113),Z5842,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3540,Z7350,Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3569,Z7364,(R u1 Z8 1)⟩,⟨Z962,Z4550,Z962,Z962⟩,⟨Z1818,Z5427,Z1818,Z1818⟩,⟨(R u113 Z2558 113),Z5852,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3761,Z7585,(R u72 Z174 72)⟩,⟨(R u29 Z1255 29),Z4694,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1969,Z5554,Z1969,Z1969⟩,⟨Z2783,(R (R (R Z6492 u24 24) u88 88) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R Z455 u77 77),(R (R Z4092 u39 39) u103 103),Z7692,(R Z455 u77 77)⟩,⟨(R u20 Z1418 20),Z4995,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2212,Z5658,Z2212,Z2212⟩,⟨(R u124 Z2985 124),(R Z6799 u108 108),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u16 Z577 16),Z4366,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u29 Z1568 29),Z5228,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u45 Z2383 45),Z5756,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3258 u128 128),(R (R Z7107 u24 24) u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R (R Z7504 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u20 Z1003 20),(R (R Z4591 u39 39) u103 103),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1834,Z5459,Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z6016,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z266,Z3843,(R (R Z7635 u24 24) u88 88),Z266⟩,⟨Z1329,Z4922,Z1329,Z1329⟩,⟨(R (R Z2055 u8 8) u39 39),Z5580,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨(R Z2837 u103 103),Z6564,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨Z501,Z4202,(R Z7731 u128 128),Z501⟩,⟨(R u124 Z1458 124),(R (R Z5013 u39 39) u103 103),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2253,(R (R Z5683 u39 39) u103 103),Z2253,Z2253⟩,⟨(R u124 Z3029 124),(R (R (R Z6822 u24 24) u88 88) u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4431,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R Z1628 u24 24),Z5249,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u16 Z2453 16),Z5779,(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3320,(R Z7181 u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3671,Z7522,(R u65 Z66 65)⟩,⟨Z1101,(R (R Z4626 u39 39) u103 103),Z1101,Z1101⟩,⟨(R Z1866 u108 108),(R (R Z5486 u39 39) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u124 Z2671 124),Z6216,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z300,Z3877,(R (R Z7652 u24 24) u88 88),Z300⟩,⟨Z1357,Z4956,Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z5604,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2867,(R Z6644 u108 108),Z2867,Z2867⟩⟩,⟨⟨Z539,Z4231,(R Z7758 u128 128),Z539⟩,⟨(R u93 Z1490 93),(R (R Z5034 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2308 45),Z5713,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3087 124),Z6843,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z4470,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1723,(R (R Z5269 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u113 Z2508 113),Z5801,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3385,(R Z7241 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R Z7563 u128 128),(R u1 Z104 1)⟩,⟨(R Z1147 u88 88),Z4650,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1940,Z5521,Z1940,Z1940⟩,⟨Z2763,Z6428,Z2763,Z2763⟩⟩,⟨⟨(R u72 Z386 72),Z4066,(R (R (R Z7669 u24 24) u88 88) u108 108),(R u72 Z386 72)⟩,⟨Z1392,Z4978,Z1392,Z1392⟩,⟨Z2171,(R (R Z5630 u39 39) u103 103),Z2171,Z2171⟩,⟨Z2942,Z6725,Z2942,Z2942⟩⟩,⟨⟨Z559,Z4332,(R (R Z7802 u108 108) u128 128),Z559⟩,⟨(R u93 Z1530 93),Z5209,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2331 45),Z5732,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3179,(R Z6873 u128 128),Z3179,Z3179⟩⟩,⟨⟨(R u20 Z894 20),Z4516,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1762,Z5293,Z1762,Z1762⟩,⟨(R u49 Z2524 49),(R (R Z5826 u39 39) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3506,(R (R Z7334 u24 24) u88 88),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3575,(R Z7376 u128 128),(R u65 Z20 65)⟩,⟨Z982,Z4556,Z982,Z982⟩,⟨Z1822,Z5438,Z1822,Z1822⟩,⟨(R u49 Z2578 49),Z5864,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z182,Z3767,(R Z7604 u128 128),Z182⟩,⟨(R u93 Z1292 93),Z4704,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1974,(R (R Z5560 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2787,Z6512,Z2787,Z2787⟩⟩,⟨⟨Z483,Z4100,Z7700,Z483⟩,⟨Z1425,Z5000,Z1425,Z1425⟩,⟨(R Z2236 u108 108),Z5667,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z2989,(R Z6805 u128 128),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z582 16),Z4379,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1582 93),Z5233,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2395 45),(R (R Z5762 u39 39) u103 103),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3263,(R (R Z7112 u24 24) u88 88),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R (R Z7508 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R (R u20 Z1010 20) u24 24),Z4599,(R (R u20 Z1010 20) u24 24),(R (R u20 Z1010 20) u24 24)⟩,⟨Z1838,Z5466,Z1838,Z1838⟩,⟨(R u113 Z2616 113),Z6068,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3852,(R (R Z7639 u24 24) u88 88),(R u72 Z277 72)⟩,⟨Z1341,Z4926,Z1341,Z1341⟩,⟨(R u72 Z2069 72),Z5588,(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2841,(R Z6576 u108 108),Z2841,Z2841⟩⟩,⟨⟨Z505,Z4210,Z7736,Z505⟩,⟨(R u29 Z1471 29),Z5019,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2263 u60 60),Z5688,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u124 Z3033 124),(R (R Z6826 u24 24) u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4438 u39 39) u103 103),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5253,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5785,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3328,Z7209,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3677,Z7529,(R u65 Z70 65)⟩,⟨(R Z1119 u24 24),(R (R Z4631 u39 39) u103 103),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1870 u108 108),Z5492,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2713 113),Z6256,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),Z3881,(R (R Z7656 u24 24) u88 88),(R (R Z324 u8 8) u39 39)⟩,⟨Z1368,Z4960,Z1368,Z1368⟩,⟨Z2136,(R (R Z5609 u39 39) u103 103),Z2136,Z2136⟩,⟨(R Z2887 u128 128),Z6660,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z544,Z4240,Z7770,Z544⟩,⟨(R u93 Z1497 93),Z5040,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2314 109),Z5718,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u124 (R Z3101 u108 108) 124) u128 128),(R Z6849 u108 108),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R u124 (R Z3101 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u16 Z784 16),Z4478,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1734,Z5279,Z1734,Z1734⟩,⟨(R u113 Z2512 113),Z5809,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3420,Z7309,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3726,(R (R Z7569 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R Z1170 u24 24),Z4655,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1947,Z5528,Z1947,Z1947⟩,⟨Z2770,Z6444,Z2770,Z2770⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4075,(R (R Z7673 u24 24) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1402,Z4982,Z1402,Z1402⟩,⟨(R Z2183 u108 108),Z5638,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2965,(R (R Z6752 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨Z563,(R (R Z4340 u39 39) u103 103),(R Z7814 u128 128),Z563⟩,⟨(R u93 (R u78 Z1534 78) 93),(R (R Z5214 u39 39) u103 103),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R u45 Z2337 45),Z5737,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3183,(R Z6958 u128 128),Z3183,Z3183⟩⟩,⟨⟨Z908,(R (R Z4523 u39 39) u103 103),Z908,Z908⟩,⟨(R Z1787 u39 39),Z5298,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2530 49),(R (R Z5831 u39 39) u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3528,(R (R Z7339 u24 24) u88 88),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R (R Z7489 u24 24) u88 88),(R u65 Z24 65)⟩,⟨(R Z986 u84 84),Z4563,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1826,Z5449,Z1826,Z1826⟩,⟨(R u49 Z2588 49),Z5980,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3795,(R (R Z7617 u108 108) u128 128),(R u1 Z195 1)⟩,⟨Z1307,Z4714,Z1307,Z1307⟩,⟨Z2041,(R (R Z5565 u39 39) u103 103),Z2041,Z2041⟩,⟨Z2817,Z6535,Z2817,Z2817⟩⟩,⟨⟨(R u78 Z491 78),Z4116,Z7709,(R u78 Z491 78)⟩,⟨Z1442,(R (R Z5004 u39 39) u103 103),Z1442,Z1442⟩,⟨(R Z2240 u108 108),(R (R Z5672 u39 39) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3018,Z6812,Z3018,Z3018⟩⟩,⟨⟨Z593,Z4403,Z593,Z593⟩,⟨(R u93 Z1592 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u109 Z2412 109),(R (R Z5767 u39 39) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3272,(R Z7138 u108 108),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,Z7512,(R u1 Z43 1)⟩,⟨(R u29 Z1050 29),Z4614,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1850,Z5472,Z1850,Z1850⟩,⟨(R u20 Z2647 20),(R (R Z6124 u24 24) u88 88),(R u20 Z2647 20),(R u20 Z2647 20)⟩⟩,⟨⟨(R u72 Z285 72),Z3857,(R (R Z7643 u24 24) u88 88),(R u72 Z285 72)⟩,⟨Z1347,Z4931,Z1347,Z1347⟩,⟨(R u72 Z2074 72),Z5594,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2846,(R Z6600 u128 128),Z2846,Z2846⟩⟩,⟨⟨Z519,Z4216,Z7744,Z519⟩,⟨(R u29 Z1475 29),Z5023,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2268 u60 60),Z5698,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3038,Z6833,Z3038,Z3038⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4447,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5259,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R Z5791 u39 39) u103 103),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R (R Z2486 u80 80) u108 108) u128 128)⟩,⟨Z3339,(R (R Z7227 u24 24) u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3707,(R Z7546 u108 108),(R u1 Z90 1)⟩,⟨Z1131,(R (R Z4636 u39 39) u103 103),Z1131,Z1131⟩,⟨(R u109 Z1906 109),Z5501,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2731,(R (R Z6356 u24 24) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z331 72),Z3885,(R (R (R Z7660 u24 24) u88 88) u108 108),(R u72 Z331 72)⟩,⟨Z1380,Z4965,Z1380,Z1380⟩,⟨Z2156,Z5615,Z2156,Z2156⟩,⟨(R (R Z2891 u88 88) u128 128),Z6680,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z548,Z4251,(R Z7777 u108 108),Z548⟩,⟨(R u29 Z1502 29),Z5045,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2319 109),Z5723,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6855 u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u14 14) 16),Z4494,(R u16 (R (R Z799 u8 8) u14 14) 16),(R u16 (R (R Z799 u8 8) u14 14) 16)⟩,⟨Z1749,Z5284,Z1749,Z1749⟩,⟨(R u113 Z2516 113),Z5816,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3460,Z7316,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3733,(R (R Z7573 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1193,Z4660,Z1193,Z1193⟩,⟨Z1951,Z5535,Z1951,Z1951⟩,⟨Z2774,(R (R Z6464 u24 24) u88 88),Z2774,Z2774⟩⟩,⟨⟨Z406,Z4080,(R (R Z7678 u24 24) u88 88),Z406⟩,⟨Z1409,Z4986,Z1409,Z1409⟩,⟨(R Z2188 u108 108),Z5646,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2973 124),Z6758,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z567,Z4350,(R (R Z7829 u108 108) u128 128),Z567⟩,⟨(R u29 Z1554 29),Z5218,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5742,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3208 u128 128),(R (R (R Z6975 u24 24) u88 88) u108 108),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z930 u84 84),Z4530,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1799,Z5305,Z1799,Z1799⟩,⟨(R u113 Z2550 113),Z5838,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3536,Z7343,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,(R Z7500 u128 128),(R u65 Z28 65)⟩,⟨(R u20 Z993 20),Z4584,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1830,Z5455,Z1830,Z1830⟩,⟨(R u113 Z2602 113),Z5996,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3826,(R Z7626 u128 128),(R u65 Z232 65)⟩,⟨Z1322,Z4729,Z1322,Z1322⟩,⟨(R Z2051 u39 39),Z5571,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2828,(R Z6544 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u78 Z497 78),Z4194,(R (R Z7717 u108 108) u128 128),(R u78 Z497 78)⟩,⟨(R u124 Z1449 124),Z5008,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2246,Z5679,Z2246,Z2246⟩,⟨(R Z3023 u60 60),(R (R Z6818 u24 24) u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z612 u80 80),Z4423,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1604,Z5243,Z1604,Z1604⟩,⟨(R Z2433 u103 103),Z5773,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3279,(R Z7152 u108 108),Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,Z7518,(R u65 Z62 65)⟩,⟨(R u93 Z1082 93),Z4620,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1857,(R (R Z5481 u39 39) u103 103),Z1857,Z1857⟩,⟨(R u124 Z2662 124),Z6152,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u72 Z289 72),Z3873,(R (R Z7647 u24 24) u88 88),(R u72 Z289 72)⟩,⟨Z1353,Z4936,Z1353,Z1353⟩,⟨(R u45 Z2084 45),(R (R Z5600 u39 39) u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2857,(R Z6632 u108 108),Z2857,Z2857⟩⟩,⟨⟨Z532,(R (R Z4223 u39 39) u103 103),(R Z7751 u108 108),Z532⟩,⟨(R u93 Z1485 93),(R (R Z5029 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2301 45),Z5707,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3044,Z6839,Z3044,Z3044⟩⟩,⟨⟨(R u16 Z729 16),Z4455,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5263,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2496 49),Z5796,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3359,(R (R Z7232 u24 24) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3713,Z7555,(R u1 Z100 1)⟩,⟨(R Z1143 u88 88),(R (R Z4644 u39 39) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1925,(R (R Z5513 u39 39) u103 103),Z1925,Z1925⟩,⟨Z2750,Z6412,Z2750,Z2750⟩⟩,⟨⟨Z343,Z4055,(R (R Z7664 u24 24) u88 88),Z343⟩,⟨Z1384,(R (R Z4971 u39 39) u103 103),Z1384,Z1384⟩,⟨Z2160,Z5621,Z2160,Z2160⟩,⟨(R u113 Z2927 113),(R Z6705 u128 128),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z555,Z4325,Z7788,Z555⟩,⟨(R u29 Z1509 29),Z5052,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2325 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6864 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4507,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,(R (R Z5288 u39 39) u103 103),Z1756,Z1756⟩,⟨(R u113 Z2520 113),(R (R Z5821 u39 39) u103 103),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3471,(R (R Z7320 u24 24) u88 88),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z141,Z3739,Z7578,Z141⟩,⟨(R Z1198 u88 88),Z4672,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1962,(R (R Z5543 u39 39) u103 103),Z1962,Z1962⟩,⟨Z2778,(R (R Z6480 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z440 65),Z4087,(R (R (R Z7686 u24 24) u88 88) u128 128),(R u65 Z440 65)⟩,⟨Z1413,Z4991,Z1413,Z1413⟩,⟨Z2199,Z5654,Z2199,Z2199⟩,⟨Z2979,Z6774,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z572 16),Z4355,(R Z7839 u128 128),(R u16 Z572 16)⟩,⟨(R u29 Z1564 29),Z5223,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2363 109),Z5748,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3232,(R Z6991 u128 128),Z3232,Z3232⟩⟩,⟨⟨Z934,Z4538,Z934,Z934⟩,⟨(R Z1813 u103 103),Z5312,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2554 113),Z5843,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3563,Z7357,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3570,(R Z7369 u128 128),(R u1 Z12 1)⟩,⟨Z979,Z4551,Z979,Z979⟩,⟨Z1819,Z5432,Z1819,Z1819⟩,⟨Z2575,Z5856,Z2575,Z2575⟩⟩,⟨⟨Z176,Z3762,(R Z7587 u128 128),Z176⟩,⟨(R u93 Z1281 93),Z4696,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1971,Z5555,Z1971,Z1971⟩,⟨Z2784,Z6500,Z2784,Z2784⟩⟩,⟨⟨Z459,Z4095,Z7694,Z459⟩,⟨Z1419,Z4996,Z1419,Z1419⟩,⟨Z2229,Z5659,Z2229,Z2229⟩,⟨(R u124 Z2986 124),Z6800,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z578 16),Z4367,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u29 Z1569 29),Z5229,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2385 45),Z5757,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R Z3259 u128 128),(R (R Z7108 u24 24) u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,(R (R (R Z7505 u24 24) u88 88) u108 108),(R u65 Z34 65)⟩,⟨(R u20 Z1004 20),(R (R Z4592 u39 39) u103 103),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1835,Z5460,Z1835,Z1835⟩,⟨(R u113 Z2613 113),Z6020,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3847,(R (R (R Z7636 u24 24) u88 88) u108 108),(R (R Z269 u8 8) u14 14)⟩,⟨Z1330,Z4923,Z1330,Z1330⟩,⟨(R Z2056 u8 8),Z5582,(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R Z2838 u103 103),(R Z6565 u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u78 Z502 78),Z4203,Z7733,(R u78 Z502 78)⟩,⟨(R Z1460 u84 84),Z5015,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2255,(R (R Z5685 u39 39) u103 103),Z2255,Z2255⟩,⟨(R u124 Z3030 124),(R (R Z6823 u24 24) u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4432,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R (R Z1653 u80 80) u88 88),(R (R Z5250 u39 39) u103 103),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u16 Z2454 16),Z5781,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3323,(R (R Z7203 u24 24) u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3672,(R Z7524 u108 108),(R u65 Z67 65)⟩,⟨Z1114,(R (R Z4627 u39 39) u103 103),Z1114,Z1114⟩,⟨Z1867,(R (R Z5487 u39 39) u103 103),Z1867,Z1867⟩,⟨(R Z2677 u84 84),Z6228,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z321 u8 8),Z3878,(R (R (R Z7653 u24 24) u88 88) u108 108),(R Z321 u8 8)⟩,⟨Z1358,Z4957,Z1358,Z1358⟩,⟨(R u109 Z2122 109),Z5606,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2869,(R Z6648 u108 108),Z2869,Z2869⟩⟩,⟨⟨Z541,Z4232,(R Z7762 u128 128),Z541⟩,⟨(R u93 Z1492 93),(R (R Z5035 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2310 45),Z5715,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 Z3093 124),Z6845,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4471,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1729,Z5275,Z1729,Z1729⟩,⟨(R u113 Z2509 113),Z5802,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3386,(R Z7265 u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3722,(R Z7565 u128 128),(R u65 Z115 65)⟩,⟨Z1148,Z4651,Z1148,Z1148⟩,⟨Z1943,(R (R Z5524 u39 39) u103 103),Z1943,Z1943⟩,⟨Z2764,Z6432,Z2764,Z2764⟩⟩,⟨⟨(R u72 Z392 72),Z4070,(R (R (R Z7670 u24 24) u88 88) u108 108),(R u72 Z392 72)⟩,⟨Z1394,Z4979,Z1394,Z1394⟩,⟨Z2179,(R (R Z5631 u39 39) u103 103),Z2179,Z2179⟩,⟨Z2946,Z6748,Z2946,Z2946⟩⟩,⟨⟨Z560,Z4334,Z7804,Z560⟩,⟨(R u93 Z1531 93),Z5210,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2332 45),Z5733,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3180,Z6875,Z3180,Z3180⟩⟩,⟨⟨(R u20 Z895 20),Z4519,(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1763,Z5294,Z1763,Z1763⟩,⟨(R u49 Z2525 49),(R (R Z5827 u39 39) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3508,(R (R (R Z7336 u24 24) u88 88) u108 108),Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R Z7377 u108 108),(R u65 Z21 65)⟩,⟨(R Z983 u84 84),(R (R Z4558 u39 39) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1823,Z5441,Z1823,Z1823⟩,⟨(R u49 Z2579 49),Z5865,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z185 72),Z3773,(R Z7612 u108 108),(R u72 Z185 72)⟩,⟨(R u93 Z1293 93),Z4706,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1975,(R (R Z5561 u39 39) u103 103),Z1975,Z1975⟩,⟨Z2789,Z6524,Z2789,Z2789⟩⟩,⟨⟨(R u78 Z486 78),Z4102,Z7702,(R u78 Z486 78)⟩,⟨(R u20 Z1427 20),Z5001,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R Z2237 u108 108),Z5668,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z2990,(R (R Z6806 u24 24) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z583 16),Z4384,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u93 Z1583 93),Z5234,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2398 45),(R (R Z5763 u39 39) u103 103),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3266,(R (R Z7115 u24 24) u88 88),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R (R Z7509 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R (R u20 Z1014 20) u24 24),Z4603,(R (R u20 Z1014 20) u24 24),(R (R u20 Z1014 20) u24 24)⟩,⟨Z1845,Z5468,Z1845,Z1845⟩,⟨(R u113 Z2617 113),(R Z6076 u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u78 Z281 78),Z3854,(R (R Z7640 u24 24) u88 88),(R u78 Z281 78)⟩,⟨Z1343,Z4928,Z1343,Z1343⟩,⟨(R u72 Z2071 72),Z5589,(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨Z2842,Z6580,Z2842,Z2842⟩⟩,⟨⟨Z509,Z4211,(R Z7740 u128 128),Z509⟩,⟨(R u29 Z1472 29),Z5020,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2265 u60 60),Z5689,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨(R u124 Z3034 124),(R (R (R Z6828 u24 24) u88 88) u128 128),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z4439 u39 39) u103 103),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5254,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2483 u80 80) u108 108),Z5788,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3333,Z7210,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3689,(R Z7530 u128 128),(R u65 Z71 65)⟩,⟨Z1120,(R (R Z4632 u39 39) u103 103),Z1120,Z1120⟩,⟨(R u45 Z1879 45),Z5494,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u113 Z2714 113),(R Z6268 u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3882,(R (R Z7657 u24 24) u88 88),(R (R Z325 u8 8) u39 39)⟩,⟨Z1369,Z4961,Z1369,Z1369⟩,⟨Z2150,Z5610,Z2150,Z2150⟩,⟨(R (R Z2888 u88 88) u128 128),Z6664,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z545,Z4246,Z7772,Z545⟩,⟨(R u93 (R Z1499 u77 77) 93),Z5041,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u109 Z2315 109),Z5719,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6850,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u16 Z787 16),(R (R Z4483 u39 39) u103 103),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1735,Z5280,Z1735,Z1735⟩,⟨(R u113 Z2513 113),Z5810,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3422,Z7310,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3729,(R (R Z7570 u24 24) u88 88),(R u65 Z125 65)⟩,⟨(R Z1172 u24 24),Z4656,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1948,Z5531,Z1948,Z1948⟩,⟨Z2771,(R (R Z6452 u24 24) u88 88),Z2771,Z2771⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4076,(R (R Z7674 u24 24) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1406,(R (R Z4983 u39 39) u103 103),Z1406,Z1406⟩,⟨(R Z2184 u108 108),Z5639,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2969 u60 60),Z6753,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z564,Z4343,(R Z7816 u128 128),Z564⟩,⟨(R u93 Z1535 93),Z5215,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2356 109),Z5738,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3205 u128 128),(R (R Z6971 u24 24) u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z926,(R (R Z4524 u39 39) u103 103),Z926,Z926⟩,⟨(R Z1788 u39 39),Z5299,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2531 49),(R (R Z5833 u39 39) u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3530,(R (R Z7340 u24 24) u88 88),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,Z7490,(R u65 Z25 65)⟩,⟨Z988,Z4564,Z988,Z988⟩,⟨Z1827,Z5452,Z1827,Z1827⟩,⟨(R u49 Z2589 49),(R (R Z5984 u24 24) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3799,Z7618,(R u65 Z221 65)⟩,⟨Z1309,Z4716,Z1309,Z1309⟩,⟨Z2042,Z5566,Z2042,Z2042⟩,⟨Z2818,Z6536,Z2818,Z2818⟩⟩,⟨⟨(R u78 Z492 78),Z4118,(R Z7711 u128 128),(R u78 Z492 78)⟩,⟨(R u124 Z1443 124),Z5005,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2241,Z5675,Z2241,Z2241⟩,⟨Z3019,Z6813,Z3019,Z3019⟩⟩,⟨⟨Z594,Z4414,Z594,Z594⟩,⟨(R u93 Z1593 93),Z5240,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2420 109),Z5769,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3273,Z7139,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,(R Z7515 u108 108),(R u1 Z44 1)⟩,⟨(R u93 Z1070 93),Z4615,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1851,(R (R Z5473 u39 39) u103 103),Z1851,Z1851⟩,⟨(R Z2649 u60 60),Z6131,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u72 Z286 72),Z3861,(R (R Z7644 u24 24) u88 88),(R u72 Z286 72)⟩,⟨Z1348,Z4932,Z1348,Z1348⟩,⟨(R u72 Z2075 72),Z5596,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2851,(R Z6604 u108 108),Z2851,Z2851⟩⟩,⟨⟨Z522,Z4219,(R Z7747 u128 128),Z522⟩,⟨(R u29 Z1477 29),Z5025,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2297 45),Z5700,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3041,Z6834,Z3041,Z3041⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4450,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5260 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z5792 u39 39) u103 103),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R (R Z2487 u80 80) u108 108) u128 128)⟩,⟨Z3351,(R (R Z7228 u24 24) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3708,(R Z7547 u108 108),(R u1 Z91 1)⟩,⟨Z1139,(R (R Z4641 u39 39) u103 103),Z1139,Z1139⟩,⟨(R u109 Z1917 109),Z5502,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2734,(R (R Z6403 u24 24) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z332 72),Z3886,(R (R Z7661 u24 24) u88 88),(R u72 Z332 72)⟩,⟨Z1381,Z4968,Z1381,Z1381⟩,⟨Z2157,Z5616,Z2157,Z2157⟩,⟨(R (R Z2892 u88 88) u128 128),Z6692,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨Z550,Z4314,(R (R Z7781 u108 108) u128 128),Z550⟩,⟨(R u29 Z1504 29),Z5046,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2320 109),Z5724,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6856 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4495,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1751,(R (R Z5285 u39 39) u103 103),Z1751,Z1751⟩,⟨(R u113 Z2517 113),(R (R Z5817 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3463,Z7317,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3735,(R (R Z7575 u24 24) u88 88),(R u65 Z129 65)⟩,⟨(R Z1195 u88 88),Z4667,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1954,Z5536,Z1954,Z1954⟩,⟨Z2775,(R (R (R Z6468 u24 24) u88 88) u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z408 1),Z4082,(R (R Z7680 u24 24) u88 88),(R u1 Z408 1)⟩,⟨Z1410,Z4987,Z1410,Z1410⟩,⟨Z2189,Z5649,Z2189,Z2189⟩,⟨(R u124 Z2975 124),(R (R Z6767 u24 24) u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z569,Z4351,(R (R Z7831 u108 108) u128 128),Z569⟩,⟨(R u29 Z1555 29),Z5220,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z5743,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3209,(R (R Z6976 u24 24) u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z931 u84 84),Z4531,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1800,Z5306,Z1800,Z1800⟩,⟨(R u113 Z2551 113),Z5839,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3538,(R Z7346 u108 108),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3596,(R (R Z7501 u24 24) u88 88),(R u65 Z29 65)⟩,⟨(R u20 Z997 20),Z4587,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1831,(R (R Z5456 u39 39) u103 103),Z1831,Z1831⟩,⟨(R u113 Z2603 113),Z6000,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3827,(R Z7631 u128 128),(R u65 Z233 65)⟩,⟨Z1323,Z4730,Z1323,Z1323⟩,⟨(R (R Z2052 u8 8) u39 39),Z5572,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2831,Z6548,Z2831,Z2831⟩⟩,⟨⟨(R u78 Z498 78),Z4195,(R Z7722 u128 128),(R u78 Z498 78)⟩,⟨Z1451,Z5010,Z1451,Z1451⟩,⟨Z2247,(R (R Z5680 u39 39) u103 103),Z2247,Z2247⟩,⟨(R Z3024 u60 60),(R (R Z6819 u24 24) u88 88),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4426,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1606,Z5245,Z1606,Z1606⟩,⟨Z2435,Z5774,Z2435,Z2435⟩,⟨Z3280,Z7158,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3647,Z7519,(R u65 Z63 65)⟩,⟨(R u93 Z1083 93),(R (R Z4622 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1860,(R (R Z5482 u39 39) u103 103),Z1860,Z1860⟩,⟨(R u124 Z2665 124),(R (R Z6188 u24 24) u88 88),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u78 Z290 78),Z3874,(R (R Z7648 u24 24) u88 88),(R u78 Z290 78)⟩,⟨Z1354,Z4953,Z1354,Z1354⟩,⟨(R u109 Z2110 109),Z5601,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R Z2862 u24 24),(R Z6633 u108 108),(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨Z533,(R (R Z4224 u39 39) u103 103),(R Z7752 u108 108),Z533⟩,⟨(R u93 Z1486 93),(R (R Z5030 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2302 45),(R (R Z5709 u39 39) u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3051,Z6840,Z3051,Z3051⟩⟩,⟨⟨Z750,Z4462,Z750,Z750⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5264,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2505 49),Z5797,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3373,(R (R Z7233 u24 24) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3715,Z7558,(R u1 Z101 1)⟩,⟨(R Z1144 u88 88),(R (R Z4646 u39 39) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1928,Z5516,Z1928,Z1928⟩,⟨Z2754,Z6416,Z2754,Z2754⟩⟩,⟨⟨(R Z352 u103 103),Z4056,(R (R (R Z7666 u24 24) u88 88) u128 128),(R Z352 u103 103)⟩,⟨Z1385,Z4973,Z1385,Z1385⟩,⟨Z2161,(R (R Z5626 u39 39) u103 103),Z2161,Z2161⟩,⟨(R u113 Z2928 113),(R Z6708 u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z556,Z4326,(R Z7790 u128 128),Z556⟩,⟨(R u93 Z1527 93),Z5053,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 (R Z2328 u77 77) 109),(R (R Z5728 u39 39) u103 103),(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6866 u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4510,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1759,(R (R Z5290 u39 39) u103 103),Z1759,Z1759⟩,⟨(R u113 Z2521 113),(R (R Z5822 u39 39) u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3493,Z7328,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3756,(R Z7581 u108 108),(R u20 Z161 20)⟩,⟨(R Z1199 u88 88),Z4676,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1963,Z5546,Z1963,Z1963⟩,⟨Z2780,(R (R Z6484 u24 24) u88 88),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z441 65),Z4088,(R (R (R Z7687 u24 24) u88 88) u128 128),(R u65 Z441 65)⟩,⟨Z1414,Z4992,Z1414,Z1414⟩,⟨Z2209,(R (R Z5655 u39 39) u103 103),Z2209,Z2209⟩,⟨Z2982,Z6793,Z2982,Z2982⟩⟩,⟨⟨Z574,Z4356,(R Z7845 u128 128),Z574⟩,⟨(R u29 Z1565 29),Z5225,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5749,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3234,(R (R Z7056 u24 24) u88 88),Z3234,Z3234⟩⟩,⟨⟨Z936,Z4546,Z936,Z936⟩,⟨(R Z1814 u103 103),Z5422,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2555 113),Z5845,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3564,(R Z7361 u128 128),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R Z7370 u108 108),(R u1 Z18 1)⟩,⟨Z980,Z4552,Z980,Z980⟩,⟨Z1820,Z5433,Z1820,Z1820⟩,⟨(R u49 Z2576 49),Z5859,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z178 72),Z3763,Z7592,(R u72 Z178 72)⟩,⟨(R u93 Z1286 93),Z4702,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1972,Z5557,Z1972,Z1972⟩,⟨Z2785,(R Z6505 u108 108),Z2785,Z2785⟩⟩,⟨⟨Z475,Z4096,(R Z7696 u128 128),Z475⟩,⟨(R u20 Z1421 20),Z4997,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2232,Z5662,Z2232,Z2232⟩,⟨(R u124 Z2987 124),Z6801,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z580,Z4370,Z580,Z580⟩,⟨(R u93 Z1580 93),Z5230,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2386 45),Z5759,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R Z3260 u128 128),(R (R Z7109 u24 24) u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3618,(R (R Z7506 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u20 Z1005 20),Z4595,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1836,Z5463,Z1836,Z1836⟩,⟨(R u113 Z2614 113),Z6024,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u78 (R u72 Z275 72) 78),Z3848,(R (R Z7637 u24 24) u88 88),(R u78 (R u72 Z275 72) 78)⟩,⟨Z1333,Z4924,Z1333,Z1333⟩,⟨Z2067,Z5583,Z2067,Z2067⟩,⟨(R Z2839 u103 103),(R Z6568 u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u78 Z503 78),Z4206,(R Z7734 u108 108),(R u78 Z503 78)⟩,⟨(R u29 Z1469 29),Z5016,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2257,(R (R Z5686 u39 39) u103 103),Z2257,Z2257⟩,⟨(R u124 Z3031 124),(R (R Z6824 u24 24) u88 88),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4435,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5251,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u16 Z2455 16),Z5782,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3325,Z7204,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3674,Z7526,(R u65 Z68 65)⟩,⟨(R Z1117 u24 24),(R (R Z4628 u39 39) u103 103),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R Z1868 u108 108),Z5489,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2682 49),(R (R Z6245 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3879,(R (R Z7654 u24 24) u88 88),(R (R Z322 u8 8) u39 39)⟩,⟨Z1359,(R (R Z4958 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u109 Z2128 109),Z5607,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2872,(R (R Z6652 u108 108) u128 128),Z2872,Z2872⟩⟩,⟨⟨Z542,Z4234,(R Z7767 u128 128),Z542⟩,⟨(R u93 Z1493 93),Z5037,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2312 45),Z5716,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u124 (R Z3099 u108 108) 124) u128 128),(R Z6847 u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R u124 (R Z3099 u108 108) 124) u128 128)⟩⟩,⟨⟨(R Z776 u77 77),Z4472,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1730,(R (R Z5277 u39 39) u103 103),Z1730,Z1730⟩,⟨(R u113 Z2510 113),Z5803,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3403,(R (R Z7277 u108 108) u128 128),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3724,(R (R Z7567 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z1167,Z4652,Z1167,Z1167⟩,⟨Z1945,Z5525,Z1945,Z1945⟩,⟨Z2768,Z6436,Z2768,Z2768⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4072,(R (R (R Z7671 u24 24) u88 88) u108 108),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1395,Z4980,Z1395,Z1395⟩,⟨Z2180,Z5633,Z2180,Z2180⟩,⟨Z2952,Z6750,Z2952,Z2952⟩⟩,⟨⟨Z561,Z4336,(R Z7807 u128 128),Z561⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5211,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u45 Z2334 45),Z5734,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3181,(R Z6877 u128 128),Z3181,Z3181⟩⟩,⟨⟨(R u20 Z897 20),Z4520,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨Z1765,Z5296,Z1765,Z1765⟩,⟨(R u49 Z2527 49),(R (R Z5828 u39 39) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3512,(R (R Z7337 u24 24) u88 88),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3578,(R (R Z7382 u108 108) u128 128),(R u65 Z22 65)⟩,⟨(R Z984 u84 84),(R (R Z4559 u39 39) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1824,Z5443,Z1824,Z1824⟩,⟨(R u49 Z2586 49),Z5868,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3793,(R Z7613 u108 108),(R Z191 u84 84)⟩,⟨(R u93 Z1299 93),Z4707,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1976,(R (R Z5562 u39 39) u103 103),Z1976,Z1976⟩,⟨Z2796,Z6528,Z2796,Z2796⟩⟩,⟨⟨Z488,Z4104,(R Z7704 u128 128),Z488⟩,⟨(R u20 Z1430 20),Z5002,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R Z2238 u108 108),Z5670,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z2997,Z6807,Z2997,Z2997⟩⟩,⟨⟨(R u16 Z584 16),(R (R Z4390 u39 39) u103 103),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u93 Z1590 93),Z5236,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2409 109),(R (R Z5764 u39 39) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3267,(R (R (R Z7117 u24 24) u88 88) u128 128),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R (R Z7510 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z1042,Z4606,Z1042,Z1042⟩,⟨Z1847,Z5469,Z1847,Z1847⟩,⟨Z2626,Z6080,Z2626,Z2626⟩⟩,⟨⟨(R u78 Z282 78),Z3855,(R (R Z7641 u24 24) u88 88),(R u78 Z282 78)⟩,⟨Z1344,(R (R Z4929 u39 39) u103 103),Z1344,Z1344⟩,⟨(R u72 Z2072 72),(R (R Z5590 u39 39) u103 103),(R u72 Z2072 72),(R u72 Z2072 72)⟩,⟨Z2843,Z6592,Z2843,Z2843⟩⟩,⟨⟨Z512,Z4212,(R Z7741 u108 108),Z512⟩,⟨(R u29 Z1473 29),(R (R Z5021 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2266 u60 60),Z5692,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3035 124),Z6829,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4442,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5256,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z5789 u39 39) u103 103),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R (R Z2484 u80 80) u108 108) u128 128)⟩,⟨Z3334,Z7213,Z3334,Z3334⟩⟩⟩,⟨⟨⟨Z87,Z3691,Z7536,Z87⟩,⟨(R Z1121 u24 24),(R (R Z4634 u39 39) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 Z1880 45),Z5497,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u113 Z2719 113),Z6272,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3883,(R (R Z7658 u24 24) u88 88),(R u72 Z328 72)⟩,⟨Z1370,Z4962,Z1370,Z1370⟩,⟨Z2151,Z5612,Z2151,Z2151⟩,⟨(R Z2889 u88 88),Z6673,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z546,Z4247,(R Z7775 u128 128),Z546⟩,⟨Z1500,Z5042,Z1500,Z1500⟩,⟨(R u109 Z2316 109),Z5720,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u124 (R Z3103 u108 108) 124) u128 128),Z6851,(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R u124 (R Z3103 u108 108) 124) u128 128)⟩⟩,⟨⟨(R u16 Z796 16),(R (R Z4484 u39 39) u103 103),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1736,Z5281,Z1736,Z1736⟩,⟨(R u113 Z2514 113),Z5812,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3427,(R Z7313 u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3730,(R (R (R Z7571 u24 24) u88 88) u108 108),(R u65 Z126 65)⟩,⟨Z1187,Z4658,Z1187,Z1187⟩,⟨Z1949,Z5533,Z1949,Z1949⟩,⟨Z2772,(R (R Z6456 u24 24) u88 88),Z2772,Z2772⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4078,(R (R Z7676 u24 24) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1407,Z4984,Z1407,Z1407⟩,⟨(R Z2185 u108 108),Z5641,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2970 u60 60),Z6756,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z565,Z4346,(R Z7818 u108 108),Z565⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5216,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u109 Z2357 109),Z5739,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3206 u128 128),(R (R Z6972 u24 24) u88 88),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z927,Z4526,Z927,Z927⟩,⟨Z1789,Z5301,Z1789,Z1789⟩,⟨(R u49 Z2532 49),(R (R Z5834 u39 39) u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3531,(R (R Z7341 u24 24) u88 88),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R Z7494 u108 108),(R u65 Z26 65)⟩,⟨(R u20 Z991 20),Z4568,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1828,Z5453,Z1828,Z1828⟩,⟨(R u49 Z2590 49),Z5988,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3814,(R Z7622 u128 128),(R u65 Z226 65)⟩,⟨Z1316,Z4718,Z1316,Z1316⟩,⟨Z2044,Z5567,Z2044,Z2044⟩,⟨Z2820,Z6540,Z2820,Z2820⟩⟩,⟨⟨Z495,Z4119,(R Z7713 u108 108),Z495⟩,⟨Z1445,Z5006,Z1445,Z1445⟩,⟨Z2243,Z5676,Z2243,Z2243⟩,⟨(R Z3020 u60 60),Z6815,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z599,Z4418,Z599,Z599⟩,⟨(R u93 Z1594 93),Z5241,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u109 Z2421 109),Z5770,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3274,(R Z7145 u108 108),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,Z7516,(R u1 Z45 1)⟩,⟨(R u93 Z1076 93),Z4616,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1854,Z5476,Z1854,Z1854⟩,⟨(R u124 Z2659 124),Z6136,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u78 (R u72 Z287 72) 78),Z3866,(R (R (R Z7645 u24 24) u88 88) u108 108),(R u78 (R u72 Z287 72) 78)⟩,⟨Z1349,Z4933,Z1349,Z1349⟩,⟨(R u72 Z2076 72),Z5597,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2852,Z6608,Z2852,Z2852⟩⟩,⟨⟨Z528,Z4220,(R Z7748 u108 108),Z528⟩,⟨(R u29 Z1483 29),Z5027,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2298 45),Z5701,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3042,Z6836,Z3042,Z3042⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4451,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5261,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2490 49),(R (R Z5794 u39 39) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3353,(R (R Z7229 u24 24) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3710,(R Z7549 u108 108),(R u1 Z92 1)⟩,⟨Z1140,(R (R Z4642 u39 39) u103 103),Z1140,Z1140⟩,⟨(R Z1920 u103 103),Z5505,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2748,(R (R Z6404 u24 24) u88 88),Z2748,Z2748⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z3942 u39 39) u103 103),(R (R Z7662 u24 24) u88 88),(R u72 Z334 72)⟩,⟨Z1382,Z4969,Z1382,Z1382⟩,⟨Z2158,(R (R Z5617 u39 39) u103 103),Z2158,Z2158⟩,⟨(R u49 Z2895 49),Z6696,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z551,Z4319,Z7782,Z551⟩,⟨(R u29 Z1505 29),Z5047,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2322 109),(R (R Z5725 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6857,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4498,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1752,(R (R Z5286 u39 39) u103 103),Z1752,Z1752⟩,⟨(R u113 Z2518 113),(R (R Z5818 u39 39) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3469,Z7318,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3737,(R (R Z7576 u24 24) u88 88),(R u65 Z130 65)⟩,⟨(R Z1196 u88 88),Z4668,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1956,Z5537,Z1956,Z1956⟩,⟨Z2776,(R (R Z6472 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z429,Z4083,(R (R (R Z7681 u24 24) u88 88) u128 128),Z429⟩,⟨Z1411,Z4989,Z1411,Z1411⟩,⟨Z2197,Z5652,Z2197,Z2197⟩,⟨(R u124 Z2976 124),Z6771,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z570 16),Z4352,Z7833,(R u16 Z570 16)⟩,⟨(R u29 Z1556 29),Z5221,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2361 109),Z5745,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3211,(R (R Z6979 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨(R Z932 u84 84),Z4534,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1811,Z5308,Z1811,Z1811⟩,⟨(R u113 Z2552 113),Z5841,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3539,Z7348,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3613,(R (R Z7502 u24 24) u88 88),(R u65 Z30 65)⟩,⟨(R u20 Z998 20),Z4588,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1832,Z5457,Z1832,Z1832⟩,⟨(R u113 Z2604 113),(R Z6004 u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z244 u77 77),Z3829,(R (R Z7633 u24 24) u88 88),(R Z244 u77 77)⟩,⟨Z1327,Z4731,Z1327,Z1327⟩,⟨(R (R Z2053 u8 8) u39 39),Z5576,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨(R Z2834 u103 103),Z6552,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z499,Z4196,Z7724,Z499⟩,⟨(R u124 Z1452 124),Z5011,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2249,(R (R Z5681 u39 39) u103 103),Z2249,Z2249⟩,⟨(R u124 Z3026 124),(R (R Z6820 u24 24) u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4427,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u16 Z1616 16),Z5246,(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u16 Z2442 16),Z5775,(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3284,(R (R Z7176 u24 24) u88 88),Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,Z7520,(R u65 Z64 65)⟩,⟨Z1091,(R (R Z4623 u39 39) u103 103),Z1091,Z1091⟩,⟨Z1863,(R (R Z5483 u39 39) u103 103),Z1863,Z1863⟩,⟨Z2666,Z6200,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z291 78),Z3875,(R (R Z7649 u24 24) u88 88),(R u78 Z291 78)⟩,⟨Z1355,Z4954,Z1355,Z1355⟩,⟨(R u109 Z2115 109),Z5602,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2864 u24 24),(R Z6636 u108 108),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨Z534,Z4227,(R (R Z7753 u108 108) u128 128),Z534⟩,⟨(R u93 Z1488 93),(R (R Z5031 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2303 45),Z5710,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3080 124),(R Z6841 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z4466,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5266,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2506 113),Z5798,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3375,(R (R Z7236 u24 24) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3716,(R Z7560 u128 128),(R u1 Z102 1)⟩,⟨(R Z1145 u88 88),(R (R Z4647 u39 39) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1936,Z5517,Z1936,Z1936⟩,⟨Z2757,Z6420,Z2757,Z2757⟩⟩,⟨⟨(R u72 Z380 72),Z4062,(R (R (R Z7667 u24 24) u88 88) u108 108),(R u72 Z380 72)⟩,⟨Z1388,Z4974,Z1388,Z1388⟩,⟨Z2162,(R (R Z5627 u39 39) u103 103),Z2162,Z2162⟩,⟨(R u113 Z2933 113),(R Z6712 u128 128),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z557,Z4327,(R Z7795 u128 128),Z557⟩,⟨(R u93 Z1528 93),Z5056,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2329,(R (R Z5730 u39 39) u103 103),Z2329,Z2329⟩,⟨Z3158,(R (R Z6868 u108 108) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4514,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1760,(R (R Z5291 u39 39) u103 103),Z1760,Z1760⟩,⟨Z2522,(R (R Z5823 u39 39) u103 103),Z2522,Z2522⟩,⟨Z3495,(R (R Z7332 u24 24) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3758,Z7582,(R Z163 u8 8)⟩,⟨Z1200,Z4679,Z1200,Z1200⟩,⟨Z1966,(R (R Z5551 u39 39) u103 103),Z1966,Z1966⟩,⟨Z2781,(R (R Z6488 u24 24) u88 88),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4090 u39 39) u103 103),Z7688,(R u65 Z446 65)⟩,⟨(R u20 Z1415 20),Z4993,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2210,Z5656,Z2210,Z2210⟩,⟨(R u124 Z2983 124),(R (R Z6794 u24 24) u88 88),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z575,Z4362,(R Z7847 u128 128),Z575⟩,⟨(R u29 Z1566 29),Z5226,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5752,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3235,(R (R Z7083 u24 24) u88 88),Z3235,Z3235⟩⟩,⟨⟨(R u20 Z941 20),Z4547,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1815,(R (R Z5423 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2556 113),Z5846,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3566,Z7362,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33234 ok33234)
