import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s44608 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3309923) (lf 286725) (lf 286725)) (node (lf 12148056197) (lf 7822320290746845429784) (lf 12148056197) (lf 12148056197)) (node (lf 8560262138234951729288) (lf 14161412144) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429720636300764741676) (lf 8781713118765142343716) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 900803497552822404) (lf 102259078152220) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 792728653582860428) (lf 1008922871206674460) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 123159329734856) (lf 720657313635139596) (lf 123159329734856) (lf 123159329734856)) (node (lf 7986913337) (lf 127555295051826) (lf 7986913337) (lf 7986913337))) (node (node (lf 7748434236364146507923) (lf 1144008874291871788) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319124) (lf 8265006130714777223212) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1008925627771322520) (lf 140748226936846) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3244301) (lf 1153052362329145452) (lf 3244301) (lf 3244301))) (node (node (lf 119309428072601) (lf 1144026466477916236) (lf 119309428072601) (lf 119309428072601)) (node (lf 565315) (lf 8265042170506912530496) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 101165807632422) (lf 1925315) (lf 1925315)) (lf 3211583))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 15637717129) (lf 864777994168942620) (lf 15637717129) (lf 15637717129)) (node (lf 1679437) (lf 15839518828) (lf 1679437) (lf 1679437)) (node (lf 69826438291535) (lf 17181573158) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1946263563) (lf 774706000279396382) (lf 1946263563) (lf 1946263563)) (node (lf 1450033) (lf 7600869293167915466782) (lf 1450033) (lf 1450033)) (node (lf 134704738771093) (lf 6272631652368769122316) (lf 134704738771093) (lf 134704738771093)) (node (lf 2056427) (lf 1062963873617641528) (lf 2056427) (lf 2056427))) (node (node (lf 83418980840616371656237060) (lf 1144013269854748707) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1405158271937314840) (lf 7084387492795500675124) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 2056403) (lf 1153049057485979662) (lf 2056403) (lf 2056403)) (lf 3490073)) (node (node (lf 12550660251) (lf 900803493189877784) (lf 12550660251) (lf 12550660251)) (node (lf 117111478853765) (lf 9371900862525073948744) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 114361558630456) (lf 16443580645) (lf 16443580645)) (lf 3342661))) (node (node (node (lf 13221568645) (lf 107212584484888) (lf 13221568645) (lf 13221568645)) (node (lf 12550774955) (lf 837768490630152220) (lf 12550774955) (lf 12550774955)) (node (lf 130305886822541) (lf 76974940848136) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317388120112) (lf 8707664940288851722288) (lf 202317388120112) (lf 202317388120112))) (node (node (lf 112161729912964) (lf 954849988058570782) (lf 112161729912964) (lf 112161729912964)) (node (lf 16308936883) (lf 9371810767442782191646) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038938879508502) (lf 101164465455116) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2089087) (lf 130855037943876) (lf 2089087) (lf 2089087))) (node (node (lf 2080579607) (lf 1008913531397734458) (lf 2080579607) (lf 2080579607)) (node (lf 94905178124557991190806554) (lf 9371846808334429126708) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843423) (lf 6789194534027151147028) (lf 1843423) (lf 1843423)) (lf 3227941)) (node (node (lf 88521357615247) (lf 6641602569237720039448) (lf 88521357615247) (lf 88521357615247)) (node (lf 98531217785703672605851654) (lf 14966423564) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 140750643003460) (lf 16577847527) (lf 16577847527)) (lf 3490125))) (node (node (node (lf 13355835527) (lf 1008895936929988632) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416805) (lf 918839882200645660) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405532717255) (lf 1153022668803866632) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662549) (lf 17181311024) (lf 16443662549) (lf 16443662549))) (node (node (lf 1006739465) (lf 864785690951942188) (lf 1006739465) (lf 1006739465)) (node (lf 64325255864341) (lf 7527082324569524437036) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510288981) (lf 1071971069919608844) (lf 6510288981) (lf 6510288981)) (node (lf 17248821441) (lf 17181868148) (lf 17248821441) (lf 17248821441))) (node (node (lf 31337759285257) (lf 1008911880586788928) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 7527172404258653405242) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909216) (lf 129752305074196) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3457325)) (node (node (lf 123158188531864) (lf 9371756720948718764056) (lf 123158188531864) (lf 123158188531864)) (node (lf 114912455614661) (lf 1826976) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 8707655926492527198244) (lf 16040960235) (lf 16040960235)) (lf 3473751)))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (node (lf 125906229502117) (lf 7822338305145354944536) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302231115) (lf 1062965522348212272) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 11945787430) (lf 15906676941) (lf 15906676941))) (node (node (lf 5033271307) (lf 109962102112284) (lf 5033271307) (lf 5033271307)) (node (lf 1062944631225090188) (lf 6862963501421172195358) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1745107) (lf 936830095748923404) (lf 1745107) (lf 1745107)) (node (lf 1693418338862825528) (lf 8707908135768241799218) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 29139004465171) (lf 837768491234181172) (lf 29139004465171) (lf 29139004465171)) (node (lf 16577405107) (lf 7822320301741961707564) (lf 16577405107) (lf 16577405107)) (node (lf 761883) (lf 96766553096206) (lf 761883) (lf 761883)) (lf 3375377)) (node (node (lf 7969822190145161576596) (lf 1008919579315667022) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1663171) (lf 8265060184905422045248) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 828759099197292592) (lf 1597603) (lf 1597603)) (lf 3375425))) (node (node (node (lf 1409359877) (lf 3539321) (lf 1409359877) (lf 1409359877)) (node (lf 15637880969) (lf 954849988058529820) (lf 15637880969) (lf 15637880969)) (node (lf 12249052438445024641036) (lf 2097363) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 140203773452495) (lf 101166478721066) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3020136461) (lf 810734797835231262) (lf 3020136461) (lf 3020136461)) (node (lf 532529) (lf 7084387480700872769566) (lf 532529) (lf 532529)) (node (lf 1098997070630109332) (lf 8707601870102859120652) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17114816699) (lf 8781695115361749106744) (lf 17114816699) (lf 17114816699))) (node (node (lf 99516071190661) (lf 864793387331960867) (lf 99516071190661) (lf 99516071190661)) (node (lf 1581241) (lf 7822257255745224917044) (lf 1581241) (lf 1581241)) (node (lf 2056347) (lf 10738630676) (lf 2056347) (lf 2056347)) (lf 3440925)) (node (node (lf 1279038238836817932) (lf 1008889885857382424) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182341) (lf 8265096220299510841420) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676933) (lf 13154648132) (lf 15906676933) (lf 15906676933)) (lf 3408201))) (node (node (node (lf 11074183301) (lf 810737553325326360) (lf 11074183301) (lf 11074183301)) (node (lf 129205167038635) (lf 927840484519739420) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062962225558880396) (lf 78074452492296) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577896691) (lf 8560118009296671146032) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301854223) (lf 1008913529518686238) (lf 5301854223) (lf 5301854223)) (node (lf 16308986035) (lf 9371846796239801221150) (lf 16308986035) (lf 16308986035)) (node (lf 2023641) (lf 107761535320076) (lf 2023641) (lf 2023641)) (node (lf 14093884494345342271550) (lf 15839395948) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10268893331) (lf 1144021520219095098) (lf 10268893331) (lf 10268893331)) (node (lf 137451504287914) (lf 7822347327737772490804) (lf 137451504287914) (lf 137451504287914)) (node (lf 1843297) (lf 8707655917696434176020) (lf 1843297) (lf 1843297)) (lf 3162407)) (node (node (lf 999887088878043278) (lf 7527046284777389129752) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 15503843527) (lf 140751649472524) (lf 15503843527) (lf 15503843527)) (node (lf 860263) (lf 1062977066146562152) (lf 860263) (lf 860263)) (lf 3440975))) (node (node (node (lf 4899020807) (lf 1143997876692082712) (lf 4899020807) (lf 4899020807)) (node (lf 11068532859376786292748) (lf 1144019866924613660) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8191291231262545068174) (lf 127552476479496) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16443416757) (lf 1062963873080770608) (lf 16443416757) (lf 16443416757))) (node (node (lf 149534520999944) (lf 900827139401121836) (lf 149534520999944) (lf 149534520999944)) (node (lf 11363716796102272647188) (lf 9371756731943835041836) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510288969) (lf 1153052355886694412) (lf 6510288969) (lf 6510288969)) (node (lf 3227907) (lf 1044949475913433156) (lf 3227907) (lf 3227907))) (node (node (lf 84628054252196339615170568) (lf 1144021520621748288) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 175926223028272) (lf 7600977394952135344186) (lf 175926223028272) (lf 175926223028272)) (node (lf 876579) (lf 1044949472692207636) (lf 876579) (lf 876579)) (lf 3309875)) (node (node (lf 417827) (lf 7600896311467144855576) (lf 417827) (lf 417827)) (node (lf 114912455614601) (lf 127557510103144) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846282987) (lf 1153022670682914852) (lf 16846282987) (lf 16846282987)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (node (lf 1324114368157466630) (lf 8265069170114444247064) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 99740291179273090748661770) (lf 14966784056) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1067481769849749676) (lf 507942) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 11476770955) (lf 116553869975580) (lf 11476770955) (lf 11476770955)) (node (lf 16040468623) (lf 7600833264370896437278) (lf 16040468623) (lf 16040468623)) (node (lf 1744981) (lf 792721504743063564) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 107764488110136) (lf 2056315) (lf 2056315))) (node (node (lf 29139004497941) (lf 864790088998453300) (lf 29139004497941) (lf 29139004497941)) (node (lf 135252279705750) (lf 8265060173910305767468) (lf 135252279705750) (lf 135252279705750)) (node (lf 1007691) (lf 107761669537806) (lf 1007691) (lf 1007691)) (lf 3522833)) (node (node (lf 1269787) (lf 1144030864524427348) (lf 1269787) (lf 1269787)) (node (lf 97926681115943860034904130) (lf 9371873836529263165504) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047258181) (lf 1044931881311469616) (lf 7047258181) (lf 7047258181)) (lf 3506497))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 127555698196616) (lf 837764092583575580) (lf 127555698196616) (lf 127555698196616)) (node (lf 114912724082885) (lf 127557510496360) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144045712696983758) (lf 13960036394) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 81000834017453136196747268) (lf 837756396002107422) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12953460909) (lf 7822257243650597011486) (lf 12953460909) (lf 12953460909)) (node (lf 974937) (lf 93467883945996) (lf 974937) (lf 974937)) (node (lf 17249034477) (lf 13153894462) (lf 17249034477) (lf 17249034477))) (node (node (lf 810731505810817156) (lf 900822190994817082) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 106115288703129) (lf 7527136372163099492404) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510321693) (lf 1062937482922655764) (lf 6510321693) (lf 6510321693)) (lf 3359007)) (node (node (lf 10478164980977407000588) (lf 6862900447727854010392) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670170696942895236) (lf 9371900865823608832078) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369543845) (lf 15973220462) (lf 15369543845) (lf 15369543845)) (lf 3162443))) (node (node (node (lf 1006706695) (lf 864780748853870616) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 864793387331960860) (lf 1417261) (lf 1417261)) (node (lf 12322848423038629232654) (lf 1062937482117349384) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16846315699) (lf 1153022671488221232) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671480971) (lf 810742501865848876) (lf 10671480971) (lf 10671480971)) (node (lf 31339638579237) (lf 7822347315643144585246) (lf 31339638579237) (lf 31339638579237)) (node (lf 1728663) (lf 130851279847436) (lf 1728663) (lf 1728663)) (node (lf 9445881521099734106334) (lf 129757942218856) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10671546515) (lf 900827140743299136) (lf 10671546515) (lf 10671546515)) (node (lf 1126002723126591642) (lf 9371900851529957670964) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 193520556818524) (lf 1153019371074240532) (lf 193520556818524) (lf 193520556818524)) (lf 3309863)) (node (node (lf 123705863954585) (lf 9371720692151699734552) (lf 123705863954585) (lf 123705863954585)) (node (lf 1646665) (lf 116009215361044) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 140753327358060) (lf 15638241481) (lf 15638241481)) (lf 3375445))) (node (node (node (lf 9740205143286557491204) (lf 94560953065500) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304007577771) (lf 1144024264971190300) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858317001) (lf 17180983304) (lf 114912858317001) (lf 114912858317001)) (node (lf 974963) (lf 1153049059767681072) (lf 974963) (lf 974963))) (node (node (lf 1204243) (lf 927848737165393964) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 7600896322462261133356) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973286937) (lf 87970459992078) (lf 5973286937) (lf 5973286937)) (node (lf 3350935) (lf 1062977069367787624) (lf 3350935) (lf 3350935))) (node (node (lf 84122774184073) (lf 1008916280780783688) (lf 84122774184073) (lf 84122774184073)) (node (lf 141300197695665) (lf 8265069188806141919290) (lf 141300197695665) (lf 141300197695665)) (node (lf 1990885) (lf 140751448211476) (lf 1990885) (lf 1990885)) (lf 3522869)) (node (node (lf 1351717) (lf 7379562404179991855128) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 11006533668) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 127554355527716) (lf 15772246187) (lf 15772246187)) (lf 3473761)))) (node (node (node (node (lf 1204363) (lf 3391859) (lf 1204363) (lf 1204363)) (node (lf 11879620745) (lf 9371954879332323426328) (lf 11879620745) (lf 11879620745)) (node (lf 15772278987) (lf 1728720) (lf 15772278987) (lf 15772278987)) (node (lf 8523735143) (lf 15838576678) (lf 8523735143) (lf 8523735143))) (node (node (lf 13624270987) (lf 123156241842204) (lf 13624270987) (lf 13624270987)) (node (lf 130853696258190) (lf 6862999530218191224862) (lf 130853696258190) (lf 130853696258190)) (node (lf 102762089264516544363790356) (lf 882793497290637324) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8255332411) (lf 134152767569976) (lf 8255332411) (lf 8255332411))) (node (node (lf 29139004465157) (lf 927848737702264884) (lf 29139004465157) (lf 29139004465157)) (node (lf 35737953542169) (lf 9371873825534146887724) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827019) (lf 130851414065166) (lf 1827019) (lf 1827019)) (lf 3375385)) (node (node (lf 3959660571) (lf 774702701744455704) (lf 3959660571) (lf 3959660571)) (node (lf 117111747322053) (lf 7822338331533634011208) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 11946688562) (lf 7852564549) (lf 7852564549)) (lf 3195205))) (node (node (node (lf 4630814725) (lf 3473791) (lf 4630814725) (lf 4630814725)) (node (lf 10994520700901422022666) (lf 927836086473162780) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130305886871693) (lf 1071984268823871592) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315726385) (lf 134151828045866) (lf 7315726385) (lf 7315726385))) (node (node (lf 112159649513604) (lf 878307491057238046) (lf 112159649513604) (lf 112159649513604)) (node (lf 11289920812058490978322) (lf 7527136360068471586846) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 778263) (lf 936845488911941644) (lf 778263) (lf 778263)) (node (lf 17181917428) (lf 2097214) (lf 17181917428) (lf 17181917428))) (node (node (lf 954862087049461892) (lf 927848738104918074) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638576115755) (lf 9371810779537410097204) (lf 34638576115755) (lf 34638576115755)) (node (lf 794719) (lf 7231862348601457147924) (lf 794719) (lf 794719)) (lf 3490079)) (node (node (lf 10551960982613777399830) (lf 7600770210677578252312) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 6912811079) (lf 14966390792) (lf 6912811079) (lf 6912811079)) (node (lf 7449927719) (lf 130852622024766) (lf 7449927719) (lf 7449927719)) (lf 3375437))) (node (node (node (lf 9597689991) (lf 927848735823216664) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 954865381221548060) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912858300615) (lf 93467615510536) (lf 114912858300615) (lf 114912858300615)) (node (lf 7852679221) (lf 127555160834096) (lf 7852679221) (lf 7852679221))) (node (node (lf 113810124955783) (lf 837764099630121004) (lf 113810124955783) (lf 113810124955783)) (node (lf 64324987412517) (lf 9371954882630858309662) (lf 64324987412517) (lf 64324987412517)) (node (lf 1630359) (lf 140746884104204) (lf 1630359) (lf 1630359)) (node (lf 1148555360443678942) (lf 130857722298476) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1237127) (lf 927848738507571264) (lf 1237127) (lf 1237127)) (node (lf 69823216705567) (lf 7600923351756606799930) (lf 69823216705567) (lf 69823216705567)) (node (lf 141302345441441) (lf 1153022669609173012) (lf 141302345441441) (lf 141302345441441)) (lf 3244331)) (node (node (lf 123156108132504) (lf 7527082313574408159256) (lf 123156108132504) (lf 123156108132504)) (node (lf 12101532535098123534404) (lf 14966489108) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 7315742763) (lf 6494019616045590200356) (lf 7315742763) (lf 7315742763)) (lf 3490133))) (node (node (node (lf 10268778629) (lf 98966985670684) (lf 10268778629) (lf 10268778629)) (node (lf 97318390243469) (lf 1144026463994478620) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322191048) (lf 720654015100207116) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023667) (lf 101167015591986) (lf 2023667) (lf 2023667))) (node (node (lf 10403094675) (lf 1008900885470511148) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025317) (lf 7379562415175108132908) (lf 134702591025317) (lf 134702591025317)) (node (lf 14564368537) (lf 882793497424855054) (lf 14564368537) (lf 14564368537)) (node (lf 3211529) (lf 140753327751276) (lf 3211529) (lf 3211529))) (node (node (lf 119307817394325) (lf 954875282128011340) (lf 119307817394325) (lf 119307817394325)) (node (lf 140750441873584) (lf 9371954898024021098554) (lf 140750441873584) (lf 140750441873584)) (node (lf 1990887) (lf 8781713109969049321492) (lf 1990887) (lf 1990887)) (lf 3309881)) (node (node (lf 10773348927598900822020) (lf 8265006119719660945432) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 128107132035209) (lf 1728550) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315742765) (lf 17181212708) (lf 7315742765) (lf 7315742765)) (lf 3162467))))) (node (node (node (node (node (lf 90119) (lf 3342691) (lf 90119) (lf 90119)) (node (lf 15369412773) (lf 8265042148516679974936) (lf 15369412773) (lf 15369412773)) (node (lf 8560262142083443769480) (lf 14966718512) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726093) (lf 11408850982) (lf 15906726093) (lf 15906726093))) (node (node (lf 1138699) (lf 107214866432028) (lf 1138699) (lf 1138699)) (node (lf 1062946280693907620) (lf 1144030862041055260) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 696403) (lf 6051198665889813790732) (lf 696403) (lf 696403)) (node (lf 7986815033) (lf 129754318340146) (lf 7986815033) (lf 7986815033))) (node (node (lf 1220629) (lf 1144021519279570988) (lf 1220629) (lf 1220629)) (node (lf 1098977826827436180) (lf 9371810775139363586092) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 761939) (lf 90169483231246) (lf 761939) (lf 761939)) (lf 3293453)) (node (node (lf 119309428007049) (lf 1144026463994478659) (lf 119309428007049) (lf 119309428007049)) (node (lf 614467) (lf 9371846814931498893376) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 1310758) (lf 1925283) (lf 1925283)) (lf 3244351))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589961) (lf 900806791724777500) (lf 12416589961) (lf 12416589961)) (node (lf 42336231399437) (lf 15973638254) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773485263) (lf 96768432144426) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3020005387) (lf 774708756708950046) (lf 3020005387) (lf 3020005387)) (node (lf 4362477613) (lf 7822230222052832739358) (lf 4362477613) (lf 4362477613)) (node (lf 134704470204565) (lf 6493992581253686394892) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056379) (lf 1071971072872398904) (lf 2056379) (lf 2056379))) (node (node (lf 99516071190675) (lf 1144013272338382900) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953526453) (lf 7379535397975390371892) (lf 12953526453) (lf 12953526453)) (node (lf 1728667) (lf 738678309751390228) (lf 1728667) (lf 1728667)) (lf 3522841)) (node (node (lf 12550627475) (lf 918817891967795224) (lf 12550627475) (lf 12550627475)) (node (lf 125908377247941) (lf 9371954905720602493000) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 1098979474886524984) (lf 15638241477) (lf 15638241477)) (lf 3227975))) (node (node (node (lf 10000375941) (lf 734173610880778264) (lf 10000375941) (lf 10000375941)) (node (lf 11611234443) (lf 864790088797028380) (lf 11611234443) (lf 11611234443)) (node (lf 1062963875027697860) (lf 7231754255613330292744) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1990771) (lf 8781451916583824146480) (lf 1990771) (lf 1990771))) (node (node (lf 1171471) (lf 954849988058832926) (lf 1171471) (lf 1171471)) (node (lf 102816485367955) (lf 7527172388865490616350) (lf 102816485367955) (lf 102816485367955)) (node (lf 1777875) (lf 936849886958518284) (lf 1777875) (lf 1777875)) (node (lf 14093884496544902529118) (lf 134153572876356) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1677910023) (lf 1144016568389681187) (lf 1677910023) (lf 1677910023)) (node (lf 102816351084699) (lf 7600977391653600460852) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 96766955749396) (lf 1827023) (lf 1827023)) (lf 3260709)) (node (node (lf 88521357582479) (lf 6862963498122637312024) (lf 88521357582479) (lf 88521357582479)) (node (lf 13893181639) (lf 114358605209612) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 127557308776552) (lf 16040911047) (lf 16040911047)) (lf 3539277))) (node (node (node (lf 891795199122014343) (lf 1008913529116033048) (lf 891795199122014343) (lf 891795199122014343)) (node (lf 59926672416781) (lf 927847081589604380) (lf 59926672416781) (lf 59926672416781)) (node (lf 113813078204559) (lf 9127313416) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662517) (lf 114361020956720) (lf 16443662517) (lf 16443662517))) (node (node (lf 3288457229) (lf 878307491996762156) (lf 3288457229) (lf 3288457229)) (node (lf 64324987297813) (lf 7600869300864496861228) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973385289) (lf 1098992667683880972) (lf 5973385289) (lf 5973385289)) (node (lf 141304291655872) (lf 127557308317758) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 10330428896601853558792) (lf 1008911876090257472) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356228145) (lf 7600959380553625829434) (lf 35738356228145) (lf 35738356228145)) (node (lf 1153045214564843680) (lf 130851816718356) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3506477)) (node (node (lf 303139) (lf 7084387477402337886232) (lf 303139) (lf 303139)) (node (lf 128106595147973) (lf 116011631378500) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846266603) (lf 97867541135396) (lf 16846266603) (lf 16846266603)) (lf 3359067)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 8265060162915189489688) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7181279307) (lf 1071972721602969648) (lf 7181279307) (lf 7181279307)) (node (lf 15906676909) (lf 12348489766) (lf 15906676909) (lf 15906676909))) (node (node (lf 2885804043) (lf 109964249595932) (lf 2885804043) (lf 2885804043)) (node (lf 1062946280693858444) (lf 7084324430306089467934) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728707) (lf 1153002877862707212) (lf 1728707) (lf 1728707)) (node (lf 1693418338862694456) (lf 8781695112063214223410) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 46731190509587) (lf 878304193998700596) (lf 46731190509587) (lf 46731190509587)) (node (lf 12349489302) (lf 8265042159511796252716) (lf 12349489302) (lf 12349489302)) (node (lf 680011) (lf 936845489046159374) (lf 680011) (lf 680011)) (lf 3408145)) (node (node (lf 7969822186296669536392) (lf 1144027568137027662) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1613893) (lf 9371864829330008408128) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 11812470832) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193))) (node (node (node (lf 2483101701) (lf 3187075) (lf 2483101701) (lf 2483101701)) (node (lf 101166882259080) (lf 1008893184392282140) (lf 101166882259080) (lf 101166882259080)) (node (lf 12249124496039062568972) (lf 2097375) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718439) (lf 1153022671085568042) (lf 17114718439) (lf 17114718439))) (node (node (lf 5167620109) (lf 810737553727979550) (lf 5167620109) (lf 5167620109)) (node (lf 1450157) (lf 7379535385880762466334) (lf 1450157) (lf 1450157)) (node (lf 9002984002601856041108) (lf 1153011673955860492) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16846315707) (lf 1153049060304551992) (lf 16846315707) (lf 16846315707))) (node (node (lf 117108257235077) (lf 864793393975787578) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526425) (lf 8264979113515059462196) (lf 12953526425) (lf 12953526425)) (node (lf 1126021966727823514) (lf 87970862841876) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3473693)) (node (node (lf 10478164980977407000588) (lf 1143997876691763224) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670172896167502018) (lf 9371900864724097204300) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676901) (lf 1704096) (lf 15906676901) (lf 15906676901)) (lf 3424585))) (node (node (node (lf 13221666949) (lf 878300893584719896) (lf 13221666949) (lf 13221666949)) (node (lf 12550758539) (lf 954862082686615580) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027648652) (lf 81372987424776) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16846332147) (lf 8707691961886615994416) (lf 16846332147) (lf 16846332147))) (node (node (lf 43432789794827) (lf 1144001175226703902) (lf 43432789794827) (lf 43432789794827)) (node (lf 16308920467) (lf 7822338308443889827870) (lf 16308920467) (lf 16308920467)) (node (lf 1777815) (lf 13959790604) (lf 1777815) (lf 1777815)) (node (lf 115457101795695841518534718) (lf 15973613678) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10671562903) (lf 900825483422728227) (lf 10671562903) (lf 10671562903)) (node (lf 137451504287898) (lf 8265069185507607035956) (lf 137451504287898) (lf 137451504287898)) (node (lf 1585320401457348696) (lf 8781442893991406600212) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211559)) (node (node (lf 999887088878010510) (lf 7600833261072361553944) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 13893165191) (lf 122606285078542) (lf 13893165191) (lf 13893165191)) (node (lf 860261) (lf 1071984265401319528) (lf 860261) (lf 860261)) (lf 3457359))) (node (node (node (lf 1677795333) (lf 1144021517937393688) (lf 1677795333) (lf 1677795333)) (node (lf 11068532859376786243596) (lf 927851479636181020) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8781650092566125297806) (lf 129751499767816) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 134705544077493) (lf 1071971072335527984) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 149536802717708) (lf 918828887084204067) (lf 149536802717708) (lf 149536802717708)) (node (lf 11363716797751741415444) (lf 7084387488397454164012) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 794713) (lf 1153055654421626892) (lf 794713) (lf 794713)) (node (lf 3252619) (lf 1062963874422947908) (lf 3252619) (lf 3252619))) (node (node (lf 10330573028832560988168) (lf 918844288233209928) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047669808) (lf 7822338323837052616762) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 106994141370981130044981282) (lf 1062963871201722388) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391797)) (node (node (lf 1351843) (lf 7822257240352062128152) (lf 1351843) (lf 1351843)) (node (lf 128106595147913) (lf 134154579869812) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 11006361636) (lf 16040943819) (lf 16040943819)) (lf 3375457)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 1324114368157466630) (lf 9371873814539030609944) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 13893214411) (lf 116012436881464) (lf 13893214411) (lf 13893214411)) (node (lf 1957999) (lf 13153894438) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 116559171977244) (lf 13624254603) (lf 13624254603)) (node (lf 16040419471) (lf 7822194193255813709854) (lf 16040419471) (lf 16040419471)) (node (lf 51132995510293) (lf 801728703997820940) (lf 51132995510293) (lf 51132995510293)) (node (lf 8523833459) (lf 13960151096) (lf 8523833459) (lf 8523833459))) (node (node (lf 46731190542357) (lf 878307492533633076) (lf 46731190542357) (lf 46731190542357)) (node (lf 16510288022) (lf 9371864818334892130348) (lf 16510288022) (lf 16510288022)) (node (lf 614427) (lf 13959806990) (lf 614427) (lf 614427)) (lf 3178773)) (node (node (lf 2080612379) (lf 1144030866671910996) (lf 2080612379) (lf 2080612379)) (node (lf 97926681079912863791333380) (lf 8265096213702441074752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258149) (lf 1062946279820984368) (lf 7047258149) (lf 7047258149)) (lf 3522881))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 127555698294920) (lf 864785690750451740) (lf 127555698294920) (lf 127555698294920)) (node (lf 130306155323595) (lf 129756533751916) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449976937) (lf 127554758180906) (lf 7449976937) (lf 7449976937))) (node (node (lf 112711552835723) (lf 837759151492251678) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466419) (lf 8264979101420431556638) (lf 1466419) (lf 1466419)) (node (lf 729111) (lf 765688906628022284) (lf 729111) (lf 729111)) (node (lf 16846332141) (lf 1703998) (lf 16846332141) (lf 16846332141))) (node (node (lf 954846693886673028) (lf 900827140340645946) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416622745) (lf 7600923348458071916596) (lf 12416622745) (lf 12416622745)) (node (lf 6241820749) (lf 1071944682177413140) (lf 6241820749) (lf 6241820749)) (lf 3408159)) (node (node (lf 1279072873654419468) (lf 7084261376612771282968) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8412670172895966150788) (lf 9371954909019137376334) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892455) (lf 16375873652) (lf 1892455) (lf 1892455)) (lf 3244363))) (node (node (node (lf 2617319431) (lf 878307490654584856) (lf 2617319431) (lf 2617319431)) (node (lf 26941055131685) (lf 900822184887795740) (lf 26941055131685) (lf 26941055131685)) (node (lf 12322920488879339945998) (lf 90169080578056) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9224480056519836713138) (lf 11811668016) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 113810124955787) (lf 810742495423397932) (lf 113810124955787) (lf 113810124955787)) (node (lf 31339638579221) (lf 8265069173412979130398) (lf 31339638579221) (lf 31339638579221)) (node (lf 2023647) (lf 134149814779916) (lf 2023647) (lf 2023647)) (node (lf 1153061709118619870) (lf 130857453863016) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1237139) (lf 918839888039215168) (lf 1237139) (lf 1237139)) (node (lf 35738356244511) (lf 9371954894725486215220) (lf 35738356244511) (lf 35738356244511)) (node (lf 193520556818520) (lf 101165002326036) (lf 193520556818520) (lf 193520556818520)) (lf 3326247)) (node (node (lf 123708011454623) (lf 6862999526919656341528) (lf 123708011454623) (lf 123708011454623)) (node (lf 40136939708425) (lf 950349691261059092) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541542600) (lf 140753461575790) (lf 128108541542600) (lf 128108541542600)) (lf 3391829))) (node (node (node (lf 10268778631) (lf 94568939094044) (lf 10268778631) (lf 10268778631)) (node (lf 95119232770189) (lf 927853678659469340) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085573325) (lf 1044949471886901256) (lf 123709085573325) (lf 123709085573325)) (node (lf 1040503) (lf 1153051258790969392) (lf 1040503) (lf 1040503))) (node (node (lf 1543675923) (lf 954857684640038947) (lf 1543675923) (lf 1543675923)) (node (lf 134702322573477) (lf 7822257251347178405932) (lf 134702322573477) (lf 134702322573477)) (node (lf 729113) (lf 765699907113009166) (lf 729113) (lf 729113)) (node (lf 3482023) (lf 1071984268622545000) (lf 3482023) (lf 3482023))) (node (node (lf 88520954929289) (lf 1144024267454660680) (lf 88520954929289) (lf 88520954929289)) (node (lf 141300197695649) (lf 9371873833230728282170) (lf 141300197695649) (lf 141300197695649)) (node (lf 1876163) (lf 8707908119275567382548) (lf 1876163) (lf 1876163)) (lf 3178809)) (node (node (lf 10773132750418740527108) (lf 7527136356769936703512) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 128107668906181) (lf 14161313828) (lf 128107668906181) (lf 128107668906181)) (node (lf 9224444023324234301610) (lf 129753378816036) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3490145)))) (node (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 15637815461) (lf 774706000279355420) (lf 15637815461) (lf 15637815461)) (node (lf 13893197963) (lf 15570985064) (lf 13893197963) (lf 13893197963)) (node (lf 7449927759) (lf 15972810790) (lf 7449927759) (lf 7449927759))) (node (node (lf 11476885643) (lf 123158389325852) (lf 11476885643) (lf 11476885643)) (node (lf 130853696258190) (lf 7084360459103108497438) (lf 130853696258190) (lf 130853696258190)) (node (lf 102762974726248130400632852) (lf 1044923083876270092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8255266875) (lf 17181376568) (lf 8255266875) (lf 8255266875))) (node (node (lf 46731190509573) (lf 954870335466537012) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362543157) (lf 8265096202707324796972) (lf 4362543157) (lf 4362543157)) (node (lf 2056415) (lf 134149948997646) (lf 2056415) (lf 2056415)) (lf 3408153)) (node (node (lf 3959676955) (lf 810731499300290584) (lf 3959676955) (lf 3959676955)) (node (lf 125907840344261) (lf 9371864833728054919240) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 12349341752) (lf 7852564517) (lf 7852564517)) (lf 3227973))) (node (node (node (lf 9463472261) (lf 3506559) (lf 9463472261) (lf 9463472261)) (node (lf 10994736881380184383522) (lf 954857684640038940) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130306155323589) (lf 1071986467847127148) (lf 130306155323589) (lf 130306155323589)) (node (lf 202317522370664) (lf 17181261866) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 918828891447050372) (lf 900827138461597726) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 92487031319405306755432466) (lf 7600923336363444011038) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 974919) (lf 8707655913298387664908) (lf 974919) (lf 974919)) (node (lf 17181917420) (lf 13960249412) (lf 17181917420) (lf 17181917420))) (node (node (lf 954862087250813060) (lf 954865386523361338) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11585104751532957909018) (lf 7600959377255090946100) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 778319) (lf 1153011674492731412) (lf 778319) (lf 778319)) (lf 3522847)) (node (node (lf 10551960982613777399822) (lf 7822131139562495524888) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4899528711) (lf 116009215295500) (lf 4899528711) (lf 4899528711)) (node (lf 16040927463) (lf 17181179966) (lf 16040927463) (lf 16040927463)) (lf 3391821))) (node (node (node (lf 10134560903) (lf 954846689523687448) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964965) (lf 1008908577555300380) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405666967755) (lf 96766150443016) (lf 131405666967755) (lf 131405666967755)) (node (lf 7852564565) (lf 129754184122416) (lf 7852564565) (lf 7852564565))) (node (node (lf 13892706439) (lf 878304193461829676) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412501) (lf 6862999537914772619308) (lf 64324987412501) (lf 64324987412501)) (node (lf 2023575) (lf 936856484028383244) (lf 2023575) (lf 2023575)) (node (lf 17249067233) (lf 134156257230956) (lf 17249067233) (lf 17249067233))) (node (node (lf 1253401) (lf 954868685058244672) (lf 1253401) (lf 1253401)) (node (lf 1432179870104240158) (lf 7822284280641524072506) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 141302345375905) (lf 107762072190996) (lf 141302345375905) (lf 141302345375905)) (lf 3260715)) (node (node (lf 1008911880453079192) (lf 7600869289869380583448) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12101460469257547055112) (lf 116012436586516) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7449960523) (lf 93469494558756) (lf 7449960523) (lf 7449960523)) (lf 3539285))) (node (node (node (lf 110511187370117) (lf 107214463729692) (lf 110511187370117) (lf 110511187370117)) (node (lf 130304007577765) (lf 954876376337989660) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912791199944) (lf 78074720927756) (lf 114912791199944) (lf 114912791199944)) (node (lf 17114783975) (lf 1153022671622438962) (lf 17114783975) (lf 17114783975))) (node (node (lf 12013707411) (lf 1008900880973979692) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 7527136367765052981292) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272265) (lf 114359947870222) (lf 15101272265) (lf 15101272265)) (node (lf 3293449) (lf 140753461969006) (lf 3293449) (lf 3293449))) (node (node (lf 119307280490633) (lf 954875284275494988) (lf 119307280490633) (lf 119307280490633)) (node (lf 140750441873568) (lf 7527172407557188288576) (lf 140750441873568) (lf 140750441873568)) (node (lf 1892547) (lf 1153052356423565332) (lf 1892547) (lf 1892547)) (lf 3359035)) (node (node (lf 12148121765) (lf 9371810764144247308312) (lf 12148121765) (lf 12148121765)) (node (lf 8560262142083443769540) (lf 1826854) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315693645) (lf 936856485638996004) (lf 7315693645) (lf 7315693645)) (lf 3195235))))) (node (node (node (node (node (lf 286731) (lf 3178861) (lf 286731) (lf 286731)) (node (lf 15369281669) (lf 9371846792941266337816) (lf 15369281669) (lf 15369281669)) (node (lf 8560262142083443753096) (lf 116012436815920) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726061) (lf 828759092217905190) (lf 15906726061) (lf 15906726061))) (node (node (lf 1006739467) (lf 105564055535644) (lf 1006739467) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 1144037459110920220) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 680003) (lf 81373255860236) (lf 680003) (lf 680003)) (node (lf 7852597305) (lf 134152364916786) (lf 7852597305) (lf 7852597305))) (node (node (lf 15944596496403) (lf 837768490630152227) (lf 15944596496403) (lf 15944596496403)) (node (lf 1098979476296204436) (lf 7527172396562072010796) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 761931) (lf 9529769998) (lf 761931) (lf 761931)) (lf 3211535)) (node (node (lf 6789122479188201341064) (lf 1144026468625399884) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1614019) (lf 7600977398250670227520) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 11409817642) (lf 1990851) (lf 1990851)) (lf 3277119))) (node (node (node (lf 1089541) (lf 3473785) (lf 1089541) (lf 1089541)) (node (lf 15637881009) (lf 918821190502694940) (lf 15637881009) (lf 15637881009)) (node (lf 59928551661581) (lf 16376291444) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 8707655929791062081578) (lf 17114718443) (lf 17114718443))) (node (node (lf 42333143932939) (lf 774706001822973982) (lf 42333143932939) (lf 42333143932939)) (node (lf 4362477613) (lf 8264952079822667284510) (lf 4362477613) (lf 4362477613)) (node (lf 1098997070630109380) (lf 90169349013516) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17114816755) (lf 140751448506424) (lf 17114816755) (lf 17114816755))) (node (node (lf 117108257235091) (lf 1144013269854871604) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515701) (lf 7527109350565335220276) (lf 1515701) (lf 1515701)) (node (lf 2056395) (lf 792721505279934484) (lf 2056395) (lf 2056395)) (lf 3375389)) (node (node (lf 12550627467) (lf 927825091356753944) (lf 12550627467) (lf 12550627467)) (node (lf 117111747289221) (lf 7822347340931912024140) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 140749837697080) (lf 15638241445) (lf 15638241445)) (lf 3293511))) (node (node (node (lf 11074117765) (lf 878288798956634136) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 900818886352863260) (lf 15772000427) (lf 15772000427)) (node (lf 936861435992506508) (lf 1152998479547695112) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7852679219) (lf 101166881374256) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080497675) (lf 954870333990141982) (lf 2080497675) (lf 2080497675)) (node (lf 133603213615283) (lf 7822320294045380313118) (lf 133603213615283) (lf 133603213615283)) (node (lf 1827033) (lf 1153022669072302092) (lf 1827033) (lf 1827033)) (node (lf 14093884496544902398014) (lf 17181474884) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2080563219) (lf 1144016570873266234) (lf 2080563219) (lf 2080563219)) (node (lf 138001260109995) (lf 7822338320538517733428) (lf 138001260109995) (lf 138001260109995)) (node (lf 2089183) (lf 936845489448812564) (lf 2089183) (lf 2089183)) (lf 3309861)) (node (node (lf 8191075032088930599054) (lf 7084324427007554584600) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 15503794375) (lf 116012436520972) (lf 15503794375) (lf 15503794375)) (node (lf 1108016365787996358) (lf 134154378543220) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3359055))) (node (node (node (lf 1122313) (lf 1143997876691820568) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 954868679756480540) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532717199) (lf 107761266884616) (lf 131405532717199) (lf 131405532717199)) (node (lf 16443547861) (lf 936856486444302384) (lf 16443547861) (lf 16443547861))) (node (node (lf 3288457225) (lf 900814488306286627) (lf 3288457225) (lf 3288457225)) (node (lf 11363446580124630417428) (lf 7822230229749414133804) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 729173) (lf 140751448145932) (lf 729173) (lf 729173)) (node (lf 3162371) (lf 130855843250238) (lf 3162371) (lf 3162371))) (node (node (lf 10330573011789929414664) (lf 1008913531800387648) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187619047669808) (lf 7822320309438543102010) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876647) (lf 134150351650836) (lf 876647) (lf 876647)) (lf 3162419)) (node (node (lf 319523) (lf 7379535382582227583000) (lf 319523) (lf 319523)) (node (lf 110514274869385) (lf 14161674400) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 1153019372147982372) (lf 15906726091) (lf 15906726091)) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3375473) (lf 1204357) (lf 1204357)) (node (lf 161630826807302) (lf 9371864807339775852568) (lf 161630826807302) (lf 161630826807302)) (node (lf 5167996939) (lf 14161428530) (lf 5167996939) (lf 5167996939)) (node (lf 130307497500845) (lf 114361557778470) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 9597722763) (lf 112163272884252) (lf 9597722763) (lf 9597722763)) (node (lf 11879669903) (lf 7379472335485979164702) (lf 11879669903) (lf 11879669903)) (node (lf 1990867) (lf 738678309214519308) (lf 1990867) (lf 1990867)) (node (lf 1693418338057388088) (lf 8781713126461723738162) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 46732801122323) (lf 864790088797028387) (lf 46732801122323) (lf 46732801122323)) (node (lf 16510288050) (lf 9371846803936382615596) (lf 16510288050) (lf 16510288050)) (node (lf 1007699) (lf 97866064740366) (lf 1007699) (lf 1007699)) (lf 3440913)) (node (node (lf 7969822190145161576584) (lf 1008922875703066708) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 46734412161093) (lf 7822347334334842257472) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 96767761170480) (lf 1876069) (lf 1876069)) (lf 3440961))) (node (node (node (lf 4630585349) (lf 3219847) (lf 4630585349) (lf 4630585349)) (node (lf 127555698294948) (lf 1144001175226662940) (lf 127555698294948) (lf 127555698294948)) (node (lf 12249124504285601153036) (lf 116012436979780) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040911055) (lf 11409014826) (lf 16040911055) (lf 16040911055))) (node (node (lf 5167751181) (lf 810734798842003486) (lf 5167751181) (lf 5167751181)) (node (lf 12953460909) (lf 7527109338470707314718) (lf 12953460909) (lf 12953460909)) (node (lf 1098995421161226388) (lf 9395552268) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846250171) (lf 8781713129760258621496) (lf 16846250171) (lf 16846250171))) (node (node (lf 117110136316053) (lf 864793387533336634) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515673) (lf 9371783757939645825076) (lf 1515673) (lf 1515673)) (node (lf 6510321749) (lf 882793497827508244) (lf 6510321749) (lf 6510321749)) (lf 3490077)) (node (node (lf 1279072873654468628) (lf 6346391613663047041048) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 7822338331541218279556) (lf 9371954907919625748556) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547845) (lf 15570567272) (lf 16443547845) (lf 16443547845)) (lf 3457353))) (node (node (node (lf 13221798021) (lf 837759151089598488) (lf 13221798021) (lf 13221798021)) (node (lf 15772115115) (lf 1008905279020367900) (lf 15772115115) (lf 15772115115)) (node (lf 1695823) (lf 792721504474628104) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 8781478938181588418608) (lf 16443662515) (lf 16443662515))) (node (node (lf 43432789794823) (lf 1144021518340046878) (lf 43432789794823) (lf 43432789794823)) (node (lf 8929061900174174208146) (lf 8265060166213724373022) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728711) (lf 127552744914956) (lf 1728711) (lf 1728711)) (node (lf 141304358985975) (lf 16376266868) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10268893319) (lf 900825489529700416) (lf 10268893319) (lf 10268893319)) (node (lf 137451504222362) (lf 9371873829932193398836) (lf 137451504222362) (lf 137451504222362)) (node (lf 1585320401457348696) (lf 1153018271562596372) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3227943)) (node (node (lf 999886538786652302) (lf 7822194189957278826520) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15503777927) (lf 14161133582) (lf 15503777927) (lf 15503777927)) (node (lf 860233) (lf 140753058922600) (lf 860233) (lf 860233)) (lf 3490127))) (node (node (node (lf 4899020805) (lf 89620801110044) (lf 4899020805) (lf 4899020805)) (node (lf 97318390292645) (lf 954873077803057180) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125265038) (lf 130851011411976) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1103514964915290292) (lf 1098992670099800112) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 149536802717704) (lf 927836086473162787) (lf 149536802717704) (lf 149536802717704)) (node (lf 101716973740197) (lf 7379535393577343860780) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288921) (lf 81373390077966) (lf 6510288921) (lf 6510288921)) (node (lf 3293443) (lf 140751448604740) (lf 3293443) (lf 3293443))) (node (node (lf 10330573028832560971784) (lf 927851487487967304) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 175926222979120) (lf 9371864826031473524794) (lf 175926222979120) (lf 175926222979120)) (node (lf 1892581) (lf 1071971070456479764) (lf 1892581) (lf 1892581)) (lf 3424565)) (node (node (lf 1400995) (lf 8264979098121896673304) (lf 1400995) (lf 1400995)) (node (lf 119311039013061) (lf 17181597856) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943787) (lf 107763145932836) (lf 16040943787) (lf 16040943787)) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 1324114368157466630) (lf 8265096191712208519192) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 15772262603) (lf 14161576004) (lf 15772262603) (lf 15772262603)) (node (lf 8523735147) (lf 1703974) (lf 8523735147) (lf 8523735147))) (node (node (lf 10403045515) (lf 116553870237724) (lf 10403045515) (lf 10403045515)) (node (lf 11812552846) (lf 8264916051025648255006) (lf 11812552846) (lf 11812552846)) (node (lf 64327135043605) (lf 828750301762093068) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523833451) (lf 127555697705016) (lf 8523833451) (lf 8523833451))) (node (node (lf 29138736029701) (lf 900827139937992756) (lf 29138736029701) (lf 29138736029701)) (node (lf 16510238870) (lf 7822347323339725979692) (lf 16510238870) (lf 16510238870)) (node (lf 1007643) (lf 127552879132686) (lf 1007643) (lf 1007643)) (lf 3195157)) (node (node (lf 1946378259) (lf 1144037461594194016) (lf 1946378259) (lf 1946378259)) (node (lf 97926681115941660810297348) (lf 9371900858127027437632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 1071953479075741744) (lf 7315693637) (lf 7315693637)) (lf 3547567))) (node (node (node (lf 2483200005) (lf 3408255) (lf 2483200005) (lf 2483200005)) (node (lf 1044936280432214152) (lf 900814488306286620) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 114912724082829) (lf 1062977069569114216) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976881) (lf 129753781469226) (lf 7449976881) (lf 7449976881))) (node (node (lf 112711552835717) (lf 878304192522305566) (lf 112711552835717) (lf 112711552835717)) (node (lf 63225878454323) (lf 9371783745845017919518) (lf 63225878454323) (lf 63225878454323)) (node (lf 680007) (lf 8707628891700623392780) (lf 680007) (lf 680007)) (node (lf 17248985325) (lf 15570108478) (lf 17248985325) (lf 17248985325))) (node (node (lf 954862087250813074) (lf 918841538850160698) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953526425) (lf 7822284277342989189172) (lf 12953526425) (lf 12953526425)) (node (lf 6241820701) (lf 140748226986004) (lf 6241820701) (lf 6241820701)) (lf 3440927)) (node (node (lf 1302559) (lf 7379409281792660979736) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 9371954912317672259668) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 2097312) (lf 7449944167) (lf 7449944167)) (lf 3293515))) (node (node (node (lf 4764803079) (lf 900827138058944536) (lf 4764803079) (lf 4764803079)) (node (lf 26941055131661) (lf 918836583665713180) (lf 26941055131661) (lf 26941055131661)) (node (lf 12322920488879339913230) (lf 7231862342004387381256) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 2007157) (lf 107763951239216) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 878300894926897196) (lf 13892706443) (lf 13892706443)) (node (lf 64325255864371) (lf 8265096195010743402526) (lf 64325255864371) (lf 64325255864371)) (node (lf 1826967) (lf 17181016076) (lf 1826967) (lf 1826967)) (node (lf 1153061709118554334) (lf 134155988795496) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 10671546503) (lf 918841539252813888) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956091) (lf 7379562422871689527354) (lf 69823350956091) (lf 69823350956091)) (node (lf 141302345441489) (lf 936849887495389204) (lf 141302345441489) (lf 141302345441489)) (lf 3162411)) (node (node (lf 123708011454617) (lf 7084360455804573614104) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933166948361) (lf 950360686377500692) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925227) (lf 765702099425345572) (lf 1925227) (lf 1925227)) (lf 3424597))) (node (node (node (lf 110511187370119) (lf 94562496643100) (lf 110511187370119) (lf 110511187370119)) (node (lf 130303739125925) (lf 954875276826345500) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573321) (lf 140751448113160) (lf 123709085573321) (lf 123709085573321)) (node (lf 974951) (lf 1153052358302613552) (lf 974951) (lf 974951))) (node (node (lf 3422724115) (lf 954857684640227372) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 8264979109117012951084) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272277) (lf 792721504877281294) (lf 15101272277) (lf 15101272277)) (node (lf 3514795) (lf 140753059315816) (lf 3514795) (lf 3514795))) (node (node (lf 88520954912905) (lf 1144024269602144328) (lf 88520954912905) (lf 88520954912905)) (node (lf 141300197630113) (lf 8265096210403906191418) (lf 141300197630113) (lf 141300197630113)) (node (lf 1876131) (lf 8781695095570539806740) (lf 1876131) (lf 1876131)) (lf 3211577)) (node (node (lf 10773348927599370608674) (lf 7600923333064909127704) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 128106595131529) (lf 11006631972) (lf 128106595131529) (lf 128106595131529)) (node (lf 1941613) (lf 130852890460196) (lf 1941613) (lf 1941613)) (lf 3514795)))) (node (node (node (node (lf 1597579) (lf 3375481) (lf 1597579) (lf 1597579)) (node (lf 12416491657) (lf 810734797835190300) (lf 12416491657) (lf 12416491657)) (node (lf 15772246155) (lf 15571083368) (lf 15772246155) (lf 15772246155)) (node (lf 8523735119) (lf 16375513126) (lf 8523735119) (lf 8523735119))) (node (node (lf 13624500363) (lf 139648916504604) (lf 13624500363) (lf 13624500363)) (node (lf 15973351566) (lf 7379508364282998194206) (lf 15973351566) (lf 15973351566)) (node (lf 102762974708232082422267924) (lf 1071944681640542220) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2089211) (lf 114361557827640) (lf 2089211) (lf 2089211))) (node (node (lf 46732801187861) (lf 1008905283517022260) (lf 46732801187861) (lf 46732801187861)) (node (lf 3825639449) (lf 9371900847131911159852) (lf 3825639449) (lf 3825639449)) (node (lf 1826971) (lf 17181032462) (lf 1826971) (lf 1826971)) (lf 3424537)) (node (node (lf 10671579283) (lf 837753097467166744) (lf 10671579283) (lf 10671579283)) (node (lf 112713432342661) (lf 9371873840927309676616) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 101165807681592) (lf 6778560549) (lf 6778560549)) (lf 3260741))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 10994736873683535806474) (lf 1008900880973791260) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912724033677) (lf 140753327775852) (lf 114912724033677) (lf 114912724033677)) (node (lf 202317522370608) (lf 97868346441776) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 112161729912970) (lf 918841536971112478) (lf 112161729912970) (lf 112161729912970)) (node (lf 12550840499) (lf 7822284265248361283614) (lf 12550840499) (lf 12550840499)) (node (lf 581655) (lf 1153018271025725452) (lf 581655) (lf 581655)) (node (lf 16779215084) (lf 127556503011396) (lf 16779215084) (lf 16779215084))) (node (node (lf 1237015) (lf 954870335869190202) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957843482) (lf 7822320306140008218676) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1040479) (lf 9932423188) (lf 1040479) (lf 1040479)) (lf 3178789)) (node (node (lf 10551960982613777367054) (lf 8264852997332330070040) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 6912860231) (lf 87970326241292) (lf 6912860231) (lf 6912860231)) (node (lf 16577798375) (lf 1044942876427747396) (lf 16577798375) (lf 16577798375)) (lf 3440973))) (node (node (node (lf 13355786375) (lf 954846689523949592) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964941) (lf 1144016568389681180) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967751) (lf 97865662087176) (lf 131405666967751) (lf 131405666967751)) (node (lf 7852564533) (lf 130853695766576) (lf 7852564533) (lf 7852564533))) (node (node (lf 13892837519) (lf 864785690750451747) (lf 13892837519) (lf 13892837519)) (node (lf 31339638464533) (lf 7084360466799689891884) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002143725928598) (lf 1153029266142167052) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17249067201) (lf 17181802604) (lf 17249067201) (lf 17249067201))) (node (node (lf 13745439023113) (lf 954870336271843392) (lf 13745439023113) (lf 13745439023113)) (node (lf 1432213955031851066) (lf 8265006138411358617658) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1153045214564909264) (lf 13959856148) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3309867)) (node (node (lf 123158188531870) (lf 7822230218754297856024) (lf 123158188531870) (lf 123158188531870)) (node (lf 12101532535098123534344) (lf 116010289201200) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 7449960491) (lf 8707628904894762926116) (lf 7449960491) (lf 7449960491)) (lf 3359063))) (node (node (node (lf 13490004101) (lf 102258473984028) (lf 13490004101) (lf 13490004101)) (node (lf 130304007577741) (lf 1008919572671741980) (lf 130304007577741) (lf 130304007577741)) (node (lf 123159329751244) (lf 936826797213990924) (lf 123159329751244) (lf 123159329751244)) (node (lf 2089207) (lf 107764085456946) (lf 2089207) (lf 2089207))) (node (node (lf 12013723795) (lf 1008913530458210348) (lf 12013723795) (lf 12013723795)) (node (lf 828761849185206420) (lf 7600923344060025405484) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15101272217) (lf 1044923084010487822) (lf 15101272217) (lf 15101272217)) (node (lf 3326217) (lf 1153051262549065832) (lf 3326217) (lf 3326217))) (node (node (lf 101715631349897) (lf 1008918479804039244) (lf 101715631349897) (lf 101715631349897)) (node (lf 1153027619828400288) (lf 7600959383852160712768) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1892515) (lf 828752502127525924) (lf 1892515) (lf 1892515)) (lf 3391803)) (node (node (lf 11611185285) (lf 7527172385566955733016) (lf 11611185285) (lf 11611185285)) (node (lf 7969930299079227113608) (lf 14161362986) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315693613) (lf 1062963872275464228) (lf 7315693613) (lf 7315693613)) (lf 3228003))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3244397) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 7600977376260437671960) (lf 99517413499013) (lf 99517413499013)) (node (lf 1663051) (lf 1044951123838697520) (lf 1663051) (lf 1663051)) (node (lf 130307900154029) (lf 11811553318) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 2885787659) (lf 107215269134364) (lf 2885787659) (lf 2885787659)) (node (lf 1062946280693907596) (lf 6641602572536254922782) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 942163) (lf 7231790286609372577804) (lf 942163) (lf 942163)) (node (lf 1693418338862825560) (lf 17181327410) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 29138736029715) (lf 837768497676632116) (lf 29138736029715) (lf 29138736029715)) (node (lf 12416606359) (lf 7600959372857044434988) (lf 12416606359) (lf 12416606359)) (node (lf 1007709) (lf 93468018163726) (lf 1007709) (lf 1007709)) (lf 3293455)) (node (node (lf 7969714099905612644488) (lf 954876383787122766) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1630403) (lf 7822338327135587500096) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 1062942981286101034) (lf 1990819) (lf 1990819)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3506553) (lf 872488965) (lf 872488965)) (node (lf 15637815433) (lf 927828389891653660) (lf 15637815433) (lf 15637815433)) (node (lf 12249124504285601153092) (lf 16376389748) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040943823) (lf 97867943788586) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946263557) (lf 878296495940796446) (lf 1946263557) (lf 1946263557)) (node (lf 401453) (lf 9371756724247253647390) (lf 401453) (lf 401453)) (node (lf 972894631594852500) (lf 7231862344203410636812) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 17114816747) (lf 8707908139066776682552) (lf 17114816747) (lf 17114816747))) (node (node (lf 117110136283283) (lf 1144021519816441908) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622745) (lf 7600896326860307644468) (lf 12416622745) (lf 12416622745)) (node (lf 1663131) (lf 828750302298963988) (lf 1663131) (lf 1663131)) (lf 3391773)) (node (node (lf 837756402512576650) (lf 954846689523630104) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125907840311429) (lf 9371873843126332932172) (lf 125907840311429) (lf 125907840311429)) (node (lf 16443613413) (lf 1310782) (lf 16443613413) (lf 16443613413)) (lf 3375433))) (node (node (node (lf 13221601413) (lf 878296495538143256) (lf 13221601413) (lf 13221601413)) (node (lf 102815948431499) (lf 918833285130780700) (lf 102815948431499) (lf 102815948431499)) (node (lf 1062963875027697804) (lf 720654014831771656) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 111830139851395719213236274) (lf 936849889374437424) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 2080497671) (lf 1008895937332641822) (lf 2080497671) (lf 2080497671)) (node (lf 12550824083) (lf 8265042151815214858270) (lf 12550824083) (lf 12550824083)) (node (lf 1777863) (lf 9395748876) (lf 1777863) (lf 1777863)) (node (lf 14093884496544365527102) (lf 15570960488) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 2080563207) (lf 1144016568389754938) (lf 2080563207) (lf 2080563207)) (node (lf 102816283967642) (lf 9371864822732938641460) (lf 102816283967642) (lf 102816283967642)) (node (lf 1826975) (lf 8560081965106489327636) (lf 1826975) (lf 1826975)) (lf 3326245)) (node (node (lf 999887088878043286) (lf 7379472332187444281368) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 13490512007) (lf 1071933684510777356) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 17181573280) (lf 1908841) (lf 1908841)) (lf 3408207))) (node (node (node (lf 1677795335) (lf 1144003925751349272) (lf 1677795335) (lf 1677795335)) (node (lf 11068262641749675245580) (lf 1008911876090232860) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8781650092566125297862) (lf 13959757832) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16443547829) (lf 1044949474571255856) (lf 16443547829) (lf 16443547829))) (node (node (lf 3288440841) (lf 900814488306475052) (lf 3288440841) (lf 3288440841)) (node (lf 11363716797751741530132) (lf 8264952087519248678956) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 5973385241) (lf 1153049057351761932) (lf 5973385241) (lf 5973385241)) (node (lf 3195139) (lf 140753461166142) (lf 3195139) (lf 3195139))) (node (node (lf 10330573028832560988180) (lf 1144019869408149568) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 175926223028280) (lf 9371846811632964010042) (lf 175926223028280) (lf 175926223028280)) (node (lf 942183) (lf 17181081620) (lf 942183) (lf 942183)) (lf 3195187)) (node (node (lf 352291) (lf 7527109335172172431384) (lf 352291) (lf 352291)) (node (lf 128107132035271) (lf 14966980768) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 101166076067876) (lf 15906726059) (lf 15906726059)) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3408241) (lf 1335429) (lf 1335429)) (node (lf 161635054706722) (lf 7822347312344609701912) (lf 161635054706722) (lf 161635054706722)) (node (lf 5302214667) (lf 14161477688) (lf 5302214667) (lf 5302214667)) (node (lf 15906480301) (lf 140749836845094) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403029131) (lf 113262784528412) (lf 10403029131) (lf 10403029131)) (node (lf 16040468651) (lf 7527046288075924013086) (lf 16040468651) (lf 16040468651)) (node (lf 1728659) (lf 87970325774348) (lf 1728659) (lf 1728659)) (node (lf 1693417238545760312) (lf 12348538936) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 15944596496389) (lf 864790095440904244) (lf 15944596496389) (lf 15944596496389)) (node (lf 135252279705750) (lf 7822338316140471222316) (lf 135252279705750) (lf 135252279705750)) (node (lf 679963) (lf 101164599672846) (lf 679963) (lf 679963)) (lf 3457297)) (node (node (lf 7969822190145161560200) (lf 1008922877850550356) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 55531042054213) (lf 8265069192104676802624) (lf 55531042054213) (lf 55531042054213)) (node (lf 7852597349) (lf 114361021759536) (lf 7852597349) (lf 7852597349)) (lf 3473729))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 127555161325704) (lf 810742494416699420) (lf 127555161325704) (lf 127555161325704)) (node (lf 12249124504285601103884) (lf 140751649931332) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 17114718415) (lf 107763548586026) (lf 17114718415) (lf 17114718415))) (node (node (lf 42334217805837) (lf 878300893987373086) (lf 42334217805837) (lf 42334217805837)) (node (lf 1581233) (lf 7600896314765679738910) (lf 1581233) (lf 1581233)) (node (lf 729159) (lf 6494019602851450667020) (lf 729159) (lf 729159)) (node (lf 17249034485) (lf 1153052358839484472) (lf 17249034485) (lf 17249034485))) (node (node (lf 117110136283269) (lf 878307492936286266) (lf 117110136283269) (lf 117110136283269)) (node (lf 12953526453) (lf 7379562419573154644020) (lf 12953526453) (lf 12953526453)) (node (lf 6510321741) (lf 114359947919380) (lf 6510321741) (lf 6510321741)) (lf 3522845)) (node (node (lf 1279072873654468620) (lf 6641539518842936737816) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 8412634141899923931268) (lf 8265096221399022469198) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547813) (lf 15839002732) (lf 16443547813) (lf 16443547813)) (lf 3539273))) (node (node (node (lf 7231862348606289805445) (lf 878304192119652376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633913990596238000266) (lf 1144013269854748700) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12322920488879339946054) (lf 10738532360) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 16577880243) (lf 9002839867066505691184) (lf 16577880243) (lf 16577880243))) (node (node (lf 9961593097067773902854) (lf 810742494416699427) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1482805) (lf 9371864810638310735902) (lf 1482805) (lf 1482805)) (node (lf 2023635) (lf 129751768203276) (lf 2023635) (lf 2023635)) (node (lf 141304358953199) (lf 2097360) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1253527) (lf 900825483422752832) (lf 1253527) (lf 1253527)) (node (lf 1126002723126591642) (lf 8265096207105371308084) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1585320401457348696) (lf 97866467393556) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3260711)) (node (node (lf 106113677910169) (lf 8264916047727113371672) (lf 106113677910169) (lf 106113677910169)) (node (lf 8486430125394151096454) (lf 14966439950) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 1071986464424575084) (lf 15638257865) (lf 15638257865)) (lf 3539279))) (node (node (node (lf 4899151881) (lf 107212987154460) (lf 4899151881) (lf 4899151881)) (node (lf 97318390292621) (lf 1008916274136809500) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092016033906830) (lf 134149546344456) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2023543) (lf 140751448440880) (lf 2023543) (lf 2023543))) (node (node (lf 149536802701320) (lf 927836086473351212) (lf 149536802701320) (lf 149536802701320)) (node (lf 101716973740181) (lf 7527109346167288709164) (lf 101716973740181) (lf 101716973740181)) (node (lf 729161) (lf 936830095883141134) (lf 729161) (lf 729161)) (node (lf 3326211) (lf 1153049061109858372) (lf 3326211) (lf 3326211))) (node (node (lf 88520954929301) (lf 954873085252239432) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288670369) (lf 7822347331036307374138) (lf 106115288670369) (lf 106115288670369)) (node (lf 1925349) (lf 1098992668220751892) (lf 1925349) (lf 1925349)) (lf 3506485)) (node (node (lf 1466531) (lf 9371783742546483036184) (lf 1466531) (lf 1466531)) (node (lf 128107132035269) (lf 17181696160) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846250155) (lf 13959987236) (lf 16846250155) (lf 16846250155)) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (node (lf 12416589989) (lf 9371900836136794882072) (lf 12416589989) (lf 12416589989)) (node (lf 13758980235) (lf 14966882372) (lf 13758980235) (lf 13758980235)) (node (lf 7449960527) (lf 15570108454) (lf 7449960527) (lf 7449960527))) (node (node (lf 11476787339) (lf 116561319460892) (lf 11476787339) (lf 11476787339)) (node (lf 15973351594) (lf 9371720695450234617886) (lf 15973351594) (lf 15973351594)) (node (lf 102762974726248130400632900) (lf 10738565132) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8523833403) (lf 129754720993336) (lf 8523833403) (lf 8523833403))) (node (node (lf 46732801155093) (lf 918841538447507508) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515577) (lf 8265069181109560524844) (lf 1515577) (lf 1515577)) (node (lf 104576584825608356753915930) (lf 129751902421006) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3277077)) (node (node (lf 1946378251) (lf 1144037463741677664) (lf 1946378251) (lf 1946378251)) (node (lf 97926681115943859833552900) (lf 9371954901322555981888) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 140749300826160) (lf 7315693605) (lf 7315693605)) (lf 3178821))) (node (node (node (lf 4630683653) (lf 3441023) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 918828887084204060) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 1071984262045827155) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449944113) (lf 130853293113386) (lf 7449944113) (lf 7449944113))) (node (node (lf 94567463469188) (lf 864780749256523806) (lf 94567463469188) (lf 94567463469188)) (node (lf 11289920815357093109794) (lf 7379562407478526738462) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 679959) (lf 96766418878476) (lf 679959) (lf 679959)) (node (lf 140754267570412) (lf 15838576702) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 7822230218758660702340) (lf 927843788759089210) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1531963) (lf 8265006135112823734324) (lf 1531963) (lf 1531963)) (node (lf 6241755165) (lf 90169885884436) (lf 6241755165) (lf 6241755165)) (lf 3473695)) (node (node (lf 10551960965571011592206) (lf 7526983234382605828120) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 5302198343) (lf 14161084424) (lf 5302198343) (lf 5302198343)) (node (lf 7047274535) (lf 127554087092286) (lf 7047274535) (lf 7047274535)) (lf 3342667))) (node (node (node (lf 2617368583) (lf 918841536568459288) (lf 2617368583) (lf 2617368583)) (node (lf 59926672416811) (lf 927843783054671900) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644899552838074382) (lf 9127116808) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7852679253) (lf 13960085552) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671480967) (lf 837764092583575587) (lf 10671480967) (lf 10671480967)) (node (lf 29140480991253) (lf 9371900839435329765406) (lf 29140480991253) (lf 29140480991253)) (node (lf 2023623) (lf 114358605037580) (lf 2023623) (lf 2023623)) (node (lf 1153061708850118878) (lf 17181769832) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1302679) (lf 927847087293972544) (lf 1302679) (lf 1302679)) (node (lf 69823350956063) (lf 7527136375461634375738) (lf 69823350956063) (lf 69823350956063)) (node (lf 123709622460577) (lf 8781478922788425629716) (lf 123709622460577) (lf 123709622460577)) (lf 3195179)) (node (node (lf 105563922088088) (lf 7379508360984463310872) (lf 105563922088088) (lf 105563922088088)) (node (lf 57729259970569) (lf 14161182740) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449976939) (lf 11006165028) (lf 7449976939) (lf 7449976939)) (lf 3473749))) (node (node (node (lf 13490004103) (lf 107213926793244) (lf 13490004103) (lf 13490004103)) (node (lf 130303739125901) (lf 1008918473160097820) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085556937) (lf 1153049057083326472) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783987) (lf 1153055656837546032) (lf 17114783987) (lf 17114783987))) (node (node (lf 10134659219) (lf 1008900880973791267) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 9371783753541599313964) (lf 101716973625493) (lf 101716973625493)) (node (lf 14564368585) (lf 10738581518) (lf 14564368585) (lf 14564368585)) (node (lf 3547567) (lf 1071986467645800556) (lf 3547567) (lf 3547567))) (node (node (lf 101715631349909) (lf 927853686511222860) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115221553312) (lf 9371900854828492554298) (lf 106115221553312) (lf 106115221553312)) (node (lf 1925351) (lf 1153049057888632852) (lf 1925351) (lf 1925351)) (lf 3277113)) (node (node (lf 10773348923200854310916) (lf 7822284261949826400280) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107668971721) (lf 14966620196) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315742797) (lf 134151425392676) (lf 7315742797) (lf 7315742797)) (lf 3539297)))) (node (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (node (lf 15637880997) (lf 837756396002066460) (lf 15637880997) (lf 15637880997)) (node (lf 8634004080183119200394) (lf 15839420524) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324303) (lf 2097190) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155085) (lf 139651063988252) (lf 1155085) (lf 1155085)) (node (lf 15973302414) (lf 7527082316872943042590) (lf 15973302414) (lf 15973302414)) (node (lf 134704738771141) (lf 140748226920460) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056435) (lf 140749836894264) (lf 2056435) (lf 2056435))) (node (node (lf 83417800140907063963435012) (lf 1008913530995081268) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362543129) (lf 9371954890327439704108) (lf 4362543129) (lf 4362543129)) (node (lf 1728715) (lf 1044949472289554446) (lf 1728715) (lf 1728715)) (lf 3473689)) (node (node (lf 10671579275) (lf 864774695634042904) (lf 10671579275) (lf 10671579275)) (node (lf 125908377215173) (lf 8265096218100487585864) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 882806692772347960) (lf 15906709733) (lf 15906709733)) (lf 3293509))) (node (node (node (lf 11074084997) (lf 89620398440472) (lf 11074084997) (lf 11074084997)) (node (lf 10994736881380117200906) (lf 1144008871808172060) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306155323533) (lf 720652915320127496) (lf 130306155323533) (lf 130306155323533)) (node (lf 202317522337840) (lf 8560090987698906873904) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 918828891447050372) (lf 927848736225869854) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170899) (lf 8265006123018195828766) (lf 12148170899) (lf 12148170899)) (node (lf 974871) (lf 97865930522636) (lf 974871) (lf 974871)) (node (lf 17181868268) (lf 129755526299716) (lf 17181868268) (lf 17181868268))) (node (node (lf 1677910035) (lf 1008908582051905594) (lf 1677910035) (lf 1677910035)) (node (lf 11585104749883086422042) (lf 8265042163909842763828) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 778271) (lf 93468420816916) (lf 778271) (lf 778271)) (lf 3195173)) (node (node (lf 88521357615255) (lf 9371657641756916432920) (lf 88521357615255) (lf 88521357615255)) (node (lf 5302181895) (lf 14161117196) (lf 5302181895) (lf 5302181895)) (node (lf 15638257863) (lf 1098986071956291652) (lf 15638257863) (lf 15638257863)) (lf 3457357))) (node (node (node (lf 10134610055) (lf 954870333587488792) (lf 10134610055) (lf 10134610055)) (node (lf 26941055082509) (lf 900825483422728220) (lf 26941055082509) (lf 26941055082509)) (node (lf 131405666967695) (lf 101164197019656) (lf 131405666967695) (lf 131405666967695)) (node (lf 7852433461) (lf 134152230699056) (lf 7852433461) (lf 7852433461))) (node (node (lf 927828394254614662) (lf 864785697394393132) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 64325255864357) (lf 7379508371979579588652) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777753) (lf 1044949472155336716) (lf 1777753) (lf 1777753)) (node (lf 141304358772929) (lf 17181818990) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 31337759301641) (lf 1008911876090232867) (lf 31337759301641) (lf 31337759301641)) (node (lf 1432213954964701214) (lf 9371810782835944980538) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1013431976446263456) (lf 127553281785876) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3440941)) (node (node (lf 1008911880453079192) (lf 8264952076524132401176) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12101532535098123517960) (lf 1728672) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 7181262891) (lf 96768029491236) (lf 7181262891) (lf 7181262891)) (lf 3424599))) (node (node (node (lf 13490135177) (lf 102265520603164) (lf 13490135177) (lf 13490135177)) (node (lf 130303739076749) (lf 1144027563506122780) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329751240) (lf 1152999579327774732) (lf 123159329751240) (lf 123159329751240)) (node (lf 2023655) (lf 13960101938) (lf 2023655) (lf 2023655))) (node (node (lf 12013756563) (lf 1144008871808172067) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319140) (lf 7822284272944942678060) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 14564270233) (lf 1071944681774759950) (lf 14564270233) (lf 14564270233)) (node (lf 3178765) (lf 1153052362060709992) (lf 3178765) (lf 3178765))) (node (node (lf 119307817394313) (lf 1144026463994478627) (lf 119307817394313) (lf 119307817394313)) (node (lf 1153027619828400288) (lf 7822320312737077985344) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1990891) (lf 11007164452) (lf 1990891) (lf 1990891)) (lf 3506491)) (node (node (lf 15369347237) (lf 7600959361861928157208) (lf 15369347237) (lf 15369347237)) (node (lf 8560226109437932765320) (lf 14966669354) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7315497005) (lf 140751448342564) (lf 7315497005) (lf 7315497005)) (lf 3260771))))))
set_option maxRecDepth 524288 in
private def p44608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4286812881c8fbb20cc3ee84c0a13f19dc33d858a8f271e543c9509d90721f2e40a87caa1371a74369509980de05aa84bc6690d714256154836ca127044c0b35091817a02ac64f508f89d614c42a7508d8c3a18ea845c6e10ac1422636d8560895304b4254508789de42162e6868ca03f3d7c80f5083857a0c0280fc34b069a0b2480f50819e0a008a83fc4bb07b941f608881ac8fff1ddc2b5880b0ffd41ee0c4818d007a41e62a3907900b2072a83cc547205e3fa40ce80228a9b13a42a6503d8a62152a398c7890f2220cc3fa87310fe640f40dc50778a9605043fb81b90e771e5439d50759b3636cc16f8d7ea0e714a435c50718a6213b42a5816720df1fbc38ec8230e3941b635186b8a0d7130438c88330fb941a63c4879110661fd439887f3037214242a74ff59fea06e27f8cff11061419e3c48364a0cb151c78850638a8e3faa830c545038e14a43695031a0621cc282fc6a70d4a162a82ec48d0d4a194a82dc5450d521b6282cc4890951415e1cc84a4a0ab027c0d7505389121292828c7f50fe5413e2f08fd6a09b06640d6504b835a41267fd871a9e4f3c9c0b3504782824052822c5450da5410e398883320831e241b4503f8c2618fa81ec4b30a9d40ee312858aa0733a1c6fc8d6705a205dc74d50378c4a18ac2c550018906400281ac2bd068d40ce15e834aa00714f4801503190661faa817c54702ae071a801c54f0fd620cc3988831200540b63fa872d0359401e2738483200d40ae1b390298fe61fd43c850278fd640964198830a0470af4187502181c206aa80ec5472039407e126858aa03b055c788501b8d8a20c441990198f120d9a80bc3c30805405629f8353033606e2809c7ed1e1540461ef87d38fa6403e41787a88fab208c3ea500d8a6a402e24184e1093640267a98f0aa00f126c0b390058fa620bc38d5003837212fc362500189361f54411872903591b462dd86d09fff053c0c447398fea1ce27fecf4703593fee41787269ff31a2c7fbc7f30fea209a7fac3671fe71cc47f8c8330f113fbe0a7867d061d3fb639888330e493fae0a58f10883b069420e852a9f0b15047c24fe9833e071a0fbc03903ed3f9e1cc84a69fcb0c7c279816a9fc71aa47f0c67d0da53f7e2bf858301fe0b327eec2450b153f6e41387218fea1c827ecc091016d3f5e2cf86109fab179c0488277049d083e2dc820e8f0b026c29540c18b4e1ae205ec0bd001603023adc78510161d6a17ac1ef05e93f4e2ee8fd080bf017c26e42f581f60bd47c547758e7e20b43ba4fd1811608f2107c1e3041d3f3e2eb86009f9b1d5439e479f8fd21e7a7e5c7490e793f2605f8fc7887214aa7e2c3c508053f0e07d8fc1808604c27dfc5bd0b153ef615586109f7709bc1274fb9878e008a7dbc08701613ed62cb8c549f6713dc26e4fb18096128c09c4f5b80963d6a7d7c1a50346008a7d6c7590dd60842372c6e5000d3eae0f285b9041d3ea60d1834a856f079415b46e78dce001a403c81b100d0ece1c2844107653e9e1c08599092a0e5a7c3c4f709511d9621b852a8e4720ac3b246f78dee1c8a401c38507651d360f58f868e9320ac3a446eb8dd61d32378c56b0de2200a7d2c5e30bca14aa7d1c58b004619fc7d0c15906253e7e00c824705993e763a58757905a1d5a7cdc7550dfd3e661c2804d0b620eba7cbc385009a16c41d84f9583ca083a3aac82b0ea93e4e3a58767905a1d9a7c8c4cb06251c0e3f487029f1f1c047c6c81b0f353e2e32682cc842b079410a474190361d027c4c5f1013a093a7c3c5af0c9a0b34006820a8ffb1bac3fe856a9f0b13d42af421183ce015c1084f838e123e0641987309eff168c2e94f7d8b521ada7bdc64d05e619b27bccdf105c6357a109c05304253dde119822b1eeb16942e94f73813a14aa7b8c6730d1a1bd61b586f39042208c3c64169904a209c37986f50f5a1c841ee84bd02d13dbe4128f6d902a1eb27b5c5cd15393da62a0848909ea13727b3c54108e6104c2344dd583ca078c0f38dd49ecb024413780b69ec70fcc1f184dc9ec33d643184f5f8d5a1aac2c54f5d9e420734202c19f0045084e2db821287ff101426383fe9eb70e1425185ad07653d662f585e90a553d5e27f818a9eab13fc0c64f538fda3d4641787d29e9f14d424c8f4d83563d2e3ea88230e513d2629881ab0a9a3d1e393882f0fd93d1620484289e87106c2374f41991a085c64846cd8a8a1374366852a8f9b1bd43e64f3f83aa288279ec333025a062a25cc4bf09721b1279dc5430786104c238846885370904155829a9e731a8c79bc24106993cd62a08475078611b2799c3c30a8211d42344f318d521b52797c54108ee1572796c6a30d793cae27f84890732129c0968ae71696183c238841308853ca62a2867d0d521b64149834c9e4f1cc441987189e4b14fc0cd869703763c8e36287390fea20ea1a4c67f0b15063e2f8852a830b063c2658184868f0d2429483469e4305440ce81cc9e3f07fc2e8822c9e3b16842e94f1b86360d9a78cc6030c12162a78bc2a91e2b02ac0754f138c0a182c2c54f118342071a787c4d7099201fc2004f0d8666062a785c53909c214b42a74f09838e06740984f078a7213b42a9454b89da152a782c08f012614aa62ac1e303ed310e62a80310056310a62acca7004e3152781c043017138062ca859d1c01) (q (ReplayFast.packedGroup 6 0x120c24d44978906125a2a8c5390aa11b1629e86c4836f14fc0db41bd8a7e06f2363c53d0d8d1b0e29e86c28d9714f436544578a76115a22ac53b08a9113e29d844e88a714ec22941f983c607e20f9c1e303e51dc63ca87708a2f1fd428b472d8fea1cb21e0c81b07811ba640d86e88fbf20b43ef46e7905a1b9a3ccc82d0f311c5641687148e7f20b439f47bf902a1efa3b0c8150ec11c3e40a870e8f63208c3d847bb904620823b6c8230ed9191e41786468f6b20bc3da47b7905e1eea3b5c82f0ed51e8e41987b68ef720cc3bd47878f0e1e8a3d0c7870f411ece3f487b28ddf1fa437747078fd21c1a37dc7e90df51dde40587768e2f202c38b456b905615aa208c82b08211b9641586e48c8f2064323456b8ff215aa3f0c8010ad51f7e3fd856a8a2f1f9c28b47b78fc6145a3dac7e50a2d13063f084c08f631f7c26044118f6210423d9c7b508211e963d984108f471edc20843c18f460f02377c7a50781001e37780068dd31ba4003519f8ce6467634b90d5833643528cdc5b70429153629c854c837314fc0dc519989da153a8cbc0190599415e27b90568d9314f436446d18a8a1b427f4c5471fd142262a29088a11715048454fa7806e3e9a7e9c1e71fa53dee2d78f7a9f1707bc7c5474d85e61d32798c5451e613d0e2a18f42841707ac10543ab870a0eaa1d8c3850761194e24686528203123c08045638a82158a2afc5410abd15762a0855c895b122425644a78912129a255c4890955107e1c4841e875b0e141d64f03811e3c0a1d7c385075d11a62a18468879f0e1c1e7424f83da093a235c54308d5119e2a1846688db150c236446f8a8611ba36cc5450db11b562a286d4859b07bc16641cb8a8e072a0e2c547038907262a381c88daf151436b517b89f645ea82ec67720b93f560f68fd49f1307b47c44f2f89f63cba790c5471e41465604f80eea327055c0e6c547039946462a280c301922bf41e1862f08de149436c518f878a13728c6c1b70a2611428c5c015026d4626276854b8a7205ac837854aa30f104c22351858d6a112a872c4890cca4392368c67b0da145063399140a26b045c89a51838a860f0c26e518185c20b8c6f3517f82ae0c3a8bec09f088d45ee2a084770abd45e62a0861d15fa11d42af4807829e3d5a3cdc8070f3545de04f8444a2eb1ea438d816522e712f41ee47c18fea1f02807c3b71e8a0f6c80787baa2e3027c0d9516f9516040c8b6c193035945ae309863aa2d3053c0c546d38a8a1aa436951678fa60f6281ec53920791eb640a84bb0f5a0f722a7c5390a9d412e8258162a2cb05ac7ed868ca2c702ac64b51618826457e2398442a2bb0c9c09690b8a2b714fc0a081b8a2b314d4089904ca2af44f40eb4ff1820641621b2cff106c94556350869f0b15454e29486bc8f57208c3d55151a0de058a8a7c7f7209a1cbe3ca872ea16f14f434b90b6a29b1a3440e8831906614f441886c48ac315042b0514b8a621a5c0cc83592007400c25984b11e45452633e91478a8a184c36c51458d3a3f862a28fe0a28713ac34b83592005071e2a381c6a2832c0c89fc69d227912a627c84a8a27b151c7f050db8d2e14f42a386c30c3a436c0e544998906126289dc54709fa07442b044a5894a415c1cf8610a2730444879d0f306d944de0888535226b197c80351338a6a044c80350b58a7e42d2898c78906d944be25f868ca25b3fec3c5512b871a3bba894c6731605449e29a90d8a24b0edc1ee51238f8a1c22864c5372191448632088211046204288fc38d07b144760248132a23704740d65119871a2bfa88bcf3b15f9400608e9000a22b195485546ed800e1fa4376511383ba36ea888c531032641de29f9076a1870af486144a98cd212a2887c59f0b1544360a08166a217069420b852a9fc715147f151098906040c24d5091a1222bea393c7ed105e1c9c0d75107829e3d52882c66f2207053c26e51019ff61c2a87fcf6d0e3d43f6410882321c543a6346861d21d220923ecc7f50fb143ee05587af01de1c463ca87108f8b20cc3e250f98b7618c2819c6a3206505b601d80b682c705b425981629fd715040e88feaa1ef145428381aca1eb0b6c0d650f382ce43c638e878ca1df120c272811d0cbe14d424d50578912415a7f3c4891fcd43b602380b6a1d714e484790291e3543a631f8813902a204a873cafb015606ca7f7c2bd1fdd43961cf84a4a1c71e341b64f87891219a47c350e182ae3c4286fc19103593c462a381e11e21424e27390928953122425450dd8c3a18fa3f9c7f30fea1e441b650db81ba2bf286cc11303593fd629f8ff49fdf0c9c7f74ff386a605041b38ff32029435e34b90d586b23c8e29e8f22a17f13cc85f50d3a1521a2a80dc53d2035434609781270045433e2a3815703420732866c06f219717341ee507d833241f2864c0ab0355431e209852aa18b19842c54ff989d63c2c32f8ff8a1870c9c18550c189661a1a85fc1671fb61a2a85ec11d0a6a197c800430d8c3a36c2185c30b09b60c3285dd07f0d0d3c8e79181b8a13719f484d50b9829e13e40c4509b8a8a1b7484d50b78ce60d5480d50b5837242ce7f9836aa16314f433983550d2e0aa436290af9fe20da2856c103035942ae27c90589ffb14e47fe908ea1533d4440f50a78636429632f868aa0f70cac83d477d905e1df2851c625213d) (ReplayFast.packedGroup 6 0x30c07450ed864a0c4a677c443008e0ec2670c443011a43b21f5c1d7138a07841f58af900de1734633815719c213242ac8ef504520c4a670c1d7138a0fac57c806f0b9a055c6338a3319c22bec05e80ab19be08a4189867f1e3a174c2d190532232336a670c1e1138a0fac57c806f09e6173463381d724622c0c3398ce11e12020402e8059219e3d9c5758afd0d2e0edc30e83dd0d8640943d34ce1938a0fac57c806f09e617346338a3315fe14d408991751ea243bc24d8add0caa0c945e180810026005402c80b7026633bc6448d6901c6089c6a24bc3807a00fc18243eb83c2075c9188b03146615044e288df11c613ec1f58afb017a02ac5e28bc3238a43940ab924524523da433c867f0b1645549258afd0c3a33847ac81c1103201dc031524b883214ac0e08468a48314dc7fd87b7248149165e2853716060ed41e183c515fa102430e844f19c21f1c3188ffb1eb206440d55241835648fe289842897872bec51980ab017a2c0c4e28aff022632245e18c6700fa04ec0999237864a0afc1854bc395f602ac4e28aff022632240328bc307fa100c02590058ba2200a5e1c0ab178619cc4e284f3076a0f0c91b8afd02be102430e8cc3089e0c943e38add1ea243ba1f5c1e109f615740eb92310a820fac751cfe720ae0e6435a84430896105c6b5c043016d0fae51989c515fe044c92283eb15ba0c74877900502c50fae5198aff248a319c03e8b03248212f44e2867302ae044c29a84f311be238c19283eb1d4648fc24d87d71ea21c3c40f86870b8e0fec1cd8d6b249319fc1894d6b82ae45546b58133091e067426e852b0cf245f620a858a9ad735bc35a86631ad6162c31c841522fa03ba91fc07d0caa1a1491f815707360fd46188d6909ba04cc33c867f033a162c901d15523ed3a8e0b18d5518261c6c09984dd1ea2006433c867f093202dc78c920287d701f451989c515fe044c29a8b030ce613cc26683eb07860f1457e861d1d464924342849b0fa21f148129234a49335a49248ef29d4735547519249826618c40ce8f58a48b2c0c92089c50ce6044c279806502be491456e9247a1de197c869524582ae2c0c33988df11c60c9491d924389ae0c4a920c9c50ce6044c29a848309e6237c471922715ba48dc91d806502ca1c6c7a8849909360e2c32a923f87f617442e791552472162c78c923d882a110a91dc53507fa100c1c5839b0b8e173c24c91550fb63d44397881f0d0e195491c858b1e3210548b88446a47319e41608652a46f14f41da83c309821ec457e87cb106e187491ac44f2467144436152318db61a742ae84c9208948be28a86c4a45b092c1a6522b9e0a02ea914c07d07420ff288bc0c30192445a913c31d0cbe045c85f522589ea1572835d06b02c9488e33986c2a4430d14295521f9ea2125a90ec1a10399486e01e8080a433006409847d387be1f4c24b51db82a6476a90bc7350f9220ba90ac4bd0d0a05aa908c5cd2421484e0098080a4230f7c1ee838b097a12ec0b28687020646a2907c4ed0b9a0f7c1ee84bd09760594906c4950d0d482e2fa863ca4130ed420152078d2e481633986c4a4070e2c22552018caa3fc2232cf5908ca107a8ffc54709b20ed426683c30a562bf4203845123fb030c0e651fb882e11128fcc041075942ee2e690baa3ef105429551f5811a02fa419c1591065461682b8399230947ce0a08193036d47c67a98496a3df14c42a781930fd63e040db4fed83563fb40db51eda04e153a213c38d0932109c8f5c7bf0fad47a6296865f239d479e24c8f510fda153a8b3c533071a459c24c45178a2e20ea8f2c44f0c761f363e68816a3c70edc86551e182a2008a8efc52708dd477633484aca3b70afc08051d98b5a0eba8ebc41308cd47561db8454a3a7144c22851d18b2631528e7c54f1ea6126a8e6c1510201472e2568f99060947262fa86bea38f1a7436a51c58206044482c91c38cd22b728e0c6ed0fc146fe8268aeaa37b0afc01146ef8c2a1bbc3f051b5a36a2c0c8a2c6db228946d61ac91b4a3771b6c7f151b98b460eba8dbc633089d44be38e87bb09e644bc84951b5a0022baa8d9d00502c946c626c8312a35f024405f5143a2861a1a8d6c5cd07bd46ae2e38232a0e31eec8389139071646a632a84aca34f17b412751a3a34605aa8d2c04d0b62082a8d1c71d211d468634e9044a31b3fdc15c514389760f6289cc5cd0d1d423e3f782b8a0f31fac15c50718f561eec2e683d909761a32834c409089d402e1788310a0030af41854fd1a0a6416409783ae9f77012c1d74f9f8e4a06b27aec41308d13d3e37287729e9310cc2954f3f8c3a113a79ec5a307553c96101820110051be637386f89e1300f402084a69067054c011482f8a764632252c489094920b618c9138905714d4800482382ae41e2410c53920e1206e29c90688e6314e4398416989e205a240cc5471eb920562418f4e901714e47a448018a8e3c223fdc19b22851fe6296900a8feb0d6479241f78b3a07da3f4c539211d1f9e0f68fba8fcb07947e847e380363e7a3cac4f91e79154e0e88f3e837714fc0dd420d83ca083215cc5390aa507a60f482b8857707a415d423d83ce08f211cc1e7047108ee0f3823a847f079c11f439387020e4a1cac38107290e461c08390872f0e041cb449d890612720fac1e303e9114629d84508937))) (q (ReplayFast.packedGroup 6 0x150c2098a331a6a2f44371869d21be14aa906c52d0a9a1fbc3dd84e107d60c5c1939277227135c65808aff0a5a13841f5854f0fda3fec5198d7102de07749068b0115fe439c57c8d710a5a13842a785cd07d605d43f888130fd640943e2847f15fa319c1db91770c3a2c0c8949148a41b040c06e90df039945de22a916b81ca18fa8a3c2c90ca535c658090e715f22bfc270852d0a9e1fbc3d583eb11be238c6b8806502e601e403981dd0b9a0f741db91769ae328cc8738af915fe17346b88afb090202f41c680ab19be3cf466d4d7187d62c0457f90e715f207740a584e10a5a153c3f787bb24f6062c261924f0b9a1fc44098d710826451c58186e30ce61a1c32a916b0a5203740e6516b8a8e14ac35b81c10bea45ac23751478a8e1a7429581c124fd35c61f58b0115fe439c57c81dd02961384296854f0fde1eec93d818b099217343d587eb204a11fc57e8c67076e44a41ec914716061b8c339920d1ae1451e3f587c52502451c22a52818fe2204c07291470c7d493e26384d9031545de57e80dd10311e1e3c38006905f0edc064882f22ee12fc927503f8186039481f846ea4ff18bc237527d8b62200a93dc32d07d549de32f8adca4e31f2c3f85171829606328b7c4bd08a1439e1f584ff16022bfc29684e1146601fc2a787ed1ff63d448778add0666439c0c68185029645ba873c3eb16021384296854f0fda3d448778add06663fec03f81dd02963d5c08190e716021384296854f0fda3d441f5807f21de2b7419981dd02963d5c08184990716126c32a81290246151c7fd87eb204a1f1427f88df11c649c42388afd225247fc20085d10b9e49dc86f9170a4ef147c20a843309ba1adc84f86e2a2e314ac2468f1922e211228ffc8df11c60f1c20291fea2531a74894924ea4e30fac03f84ff11be238c1fe83ff078e0f142e8802322aa067c8ff525d80fe201a908c4d509b2471688284012387171c3435179899e14aa8bbd0db23862c0a86dc61d20d7115422984bd0a2606da5f6c3b507862bf430e8454977b0f0c23e49c58bc218421f5cbed138a28cc1f59277177a13d484491c5160619cc86d8af900de173483581650e3e1c847b6882707be1a1c89fc38b0caa414a86dc3eb17da28cc8bd8afb017a458a5decaff177a2be493b8a33138a044c0378bed0b9a404457d853520d646cc0b2865f0e361c7c56e8ffb1ea23db48c8849907ba2bac1c583b703322bf40d58473082645da835c9c500de0fac5f692770b9a04f425e84bf02820f7454587a7203a409457590db1606324e36d913e977b28cc57f8535138a044c24183eb17da49dc8bd84fb15f602f4844855f01562c0c23a8bbd0ce645e457e925d0936324c0338143077e41aa907cffb0355324e5198afb015602f41f58c8f041a1d2c39f8767138a28cc05e8aff02260fac57d80ab1902196c32f865703ea2b74646820105e204cc64980f103d1470e8a48454a3230c948004bed97da2bfc4e28b0109da28cc81e87ef0f761eac38e921116022fb457f89c5146640f43f68ffb0a6213dc8e290e716022714519903d0fde1c743dd8bed15fe13b482b9271238542460559240a0770e7405b4bed946627140898b010a6240f43f68ffb21be27145198b01207a1fbc38e87ab0f762fb457c8bef80de483a5f6c9c514662c0481e8531022613b43f68f51093619543f58f8107d62fb481d84cb038e2a2c0a08193232206da5f6cb01138a28cc81e87eb204a0fac58186e30ce62fbc5f68dc7212211c457e924f1e921ada81dc9c514662c0481e87ef0e3a044c27683eb2076059409e8141038e2a2a81dcb01138a13b451981130a6240f43f68f5109320e2c3f587c500ca49ec545869d23fe40ec200527ba07a1fac7c084ed0282064c0db80e1101549e629286bca4ef13cc4e25011871a14cc8088498a4eb03243fa5273a1a6126a908caf900de4842938c4f71fce415c0818655249949be30986c2a4db0d648ad526b808e0eba934c3cd1ed1499e227909d0d8549960a080c902ca1c7490b51918cfa4642931c3b70192494490b51b3a366126a928c7ab07b948561c58103094d0f6e2788655095a0e2c1ef921507b545d62928448a11b19fc2e247af8cfa1b621f5c3eb138a07842ab87af15f613cc8468aff146614dc05591c503661ca43958ffb0f761c743df925115fa11d457c806f0b9a45d2928c4f31e8a0e2c82986550cd24942846c9c509e61ebc57d8533146602ac08981b30e521f5424c849b071a195457c87af15f60fac0f0847515fa10244e28a33022602ac05e85330ab6423434e86b70bea06cc21692618f7e1caa92ec7d10fb6409439786c30a2a06aa846cb0315fa187467488df11c642342e885cf22aa18c42f086b6a11b33ac673865f0d0a2b741928cc48f5f0fac0f085570ab6271423b847315f22bf403784f1076e17341ee87a70f521ebc3d58f810f8a40947a886f71022497454591411466423457f91c502c60c7456e866920a610ec92786b6a11b450408985350936195492786b7227a17d48468b02a4bf016404052318ce648c292ec141019220ba92dc08124b3005409852578f961cda92ac117200d494e8aa852aa4a3493456e524f8d221a749188b02a2131954884503b8a8e237c47185d10b9e055c33e86d909ba123481d524d863a059c925c4bf0d1548c630e86c2a233) (q (ReplayFast.packedGroup 6 0x1be491283eb14660744545819309fa3cbc2398af915fa03241db882f103a2fb432a84ef0b9a1a1c25f8673036e2c0c39b869d22921f2c22a4beda0a610ec35f46f9960228cc2ad86f915f602f4575c0ab199523762ad8cca8df32c042ad806909120fac27e85410df204ac46e90530d5e1ad42258f05016d2376580855b07d613f40348ea315f21be40ba8c67025604942e684ef0db62c0c339848903a22a2c2a088df11c60e2c1d188dd0fea2bac3518bed15fa104c29581a5004631161e580db1ecd2fb61db882f0f4e0f6246ecaf90b9a2c042a088df11c6030c06480e115fa3d9c1e583c90046174c8aa8f0519bd1be6580855b07d613f40348ea315f2173427786db160619cc51981d11516064c2539059071619543439287104a1cd47b68f5c80d30fac5808a3315fe14d40e88a8b032613f4034855d0df2040c46e8afb015606ac392872b0f8a1c3c3df84e5102a0e3457c847515fa0324204845311c33c5431a842c91bb2c041f584fd0aba28cc29a81d11516064c797847315f22bf44178f9e8df301a457f848307d628cc66d8afb017a02ac645811d0236042c56e833309ca1be457c838d0b9a337479e8ce68df32c041f584fd0aba0744545815b11c223741e8807f1eae11d4622814d15fa03245f68c7f00aa037c03880830df1336e58083eb09fa15742418a331e5e11cc57c8afd09c60edc2e6882f0f4e1f441ee90ef00ca2b741998bec905f0fac58081d115163e043e29025105d2fb61f58b0103a22a2c064853f09fa15040c590df027a485a034caff16020fac51981d11516064c27e85410ab61b6c272806915f602f40558bed020605d440a838b071a2be492283fc97db0fac5198afb015602f457f8c89023a2b741998bed0cce338c57c83ab071a336a671d25d07d52fb61f580bd14662bec0558aff1912047456e833319c6125466d8f25060901a658086db160619cc57f84e50ab60fac519853503a22a2c27e80690caa35bc081817509361f447a887c5103e1a1c2e385cd15f2445c5f684029adf195458086db160619cc57f84e50ab60fac519853503a22a2c0c98e0d15ba43bc7a8881f0d0e49ec2e68d6f15f1383635a865516022bfc272855b07d628cc29a81d11516064c19986671ade4a7403c83b10886112c20b80b69adf0fac58084fd00fe445c0c5924f027a0ff40db838b243e1cca034cb0115fe13941f58a3303a22a2c0c98069217a2b72034c3eb1ade05dc0ba810316021b6c581867309ca156c51985350906074454581930a7e056c47088dd059e434c57c85cd18ce01b403491b523fe0f4c70687330e6a3fec3dd87b103561a340a280a11e9e0c82706c3eb02b6238446e81b90376051406286e50dce1dcc3a58321041a38328ffc5350326126440a87d101c23e040dd50d396021b6c58186730ab60fac51981d1151613f446f88e3222e1fd457586a31e5a139491d923923fd35be580855b1466434c57c85cd24a22b7408e865f1add49468698af916021b6c581867309ca0fac199929d00ca0fac5808a33066607445458193236a494434b908315d5494679186c5097a494441b528d892a0f7a869cb010db62c0c33984e50ab60fac51981d1151613f446f88e300fe445c3fa8aeb25422b74877865f251a434a950c07f06663cb492783010c06182420182c50b9e162a94fcdef1d9a0b7c749529d87d62c048b4c4fd22d14a3e20b8448a38b3d1c2a74f5d87b20ed47ae5141811a02da847c7bb0d1535c626b840296032c041f58d71211e28cc29884f909d6153c3f787bb0f564a3c32a84a3228249ec8e28af90b9a1a1c25d929907b94846032818ca38b49ec1f584f9091201fc9088f54a2830fac6b8908f025612a49478665041619545198b010a6213ac2a787ef0f7613e4244817502ee450437191c50a8a2be42e68687220a08c494dc5bf1e3947168e29140a3ff0f1478c514187d6423c0bb81751ae204ac254928f0cca082c32a8a33160214c4275854f0fde1eec0ee82312282470a8e2c3eb211e05d46b8928f094619545198b010a6213ac2a787ef0f761fac3e2812b024a13e424486e30d5e15140ee91ff23894a660329297829e0632947cb011ae20fac8478103146614c4275854f0fda13e4829928f15f64a561c59090a5270f0c233528f87d635c427c90530716423c5198b010a6213ac2a787ef0f5604ac254848920ae0e8c57c820b0b9a49ec1ef83d900ca0ed41db8afd029e150c26e867f0ba608c2847c3eb1ae213e458084a720b20e2c32a84eb251e2be42e69287211d4a46039814d030d4a3e1f5880780fe0cb4403528d87d60c5c403528ba0b2129c32a838b22854a26288842ca50f1eec3d59142a50b136c0c452838a4e111a940c3b720d149de29684e1071a479a906c3b10b52111a8dfc1cd01a3034406b8022a1cf45d435e440d881a102c8e050df87d6493c0c5813d09a244143d84f5d897a0edc0db8afd01863d726b8cb0115fe138429690e715f2173486f8103146615343f68f5109320e2c1c68afb241a2a2c7fd8d7107d6418c8df520d8a9a1fc440987ef0f561fb47fd87eb204a1f147c08193105e06ac57e809f082611242fa864101ce038c1ee84bd23dd437e5808aff21ce2be4906852d0a9a1fbc3d587bb0fda3fec2e68d7109c20fac0c2806507be0f741c684bb076e2bec3438afd092a) (ReplayFast.packedGroup 6 0x1bc1e081ab246a498c3e8849887831ca489785c700ab0abc11940058d2e066429e853509061c6438d90250f463fec361923b0355000603487d3105e426c0ec832902ae044c29a8f0b0fda1fbc7a887bb0f561c7424c838b21de000435181a1219e45bc1a6834b11aa234404b82c9058e2fbc56f80d7049a0c4c0118ceb0992135c03e8400800314d40898f0b0fda3d4424d84990b32195c47586850d020e043fb87110fde1c743d587bb1ff61fac812853902ae120c4048055027e050c0af83c103321a5c04481ab0f461b0c00080050ad202ac30e8bef19190f0646b81ad03221f840e680a72231015629a81131e161fb47a8849b093216641c087ef0e3a3fec3f590250a72120c0b287dd005a0f4c02a88ff03321a5c0d587a30d8602ac050861d0c3218541e087a491ff3fec46b81ad0fc314540ca87e10c321b0a404c53502263c2c3f68f51093612642cc87f110261fbc38e87ab0f763fec57b8bef033206ac05380ab07261e7c4048fcf01ce059409f814311fd3f3e3208fcf0c7d23ae78587ed1ea243bc1c087ef0e3a3fec3f590250a72044c29a80691042058c89784bf027e050c032802d0b8e17342e488eb22de2ba4467926c91d70e2c1c090250a6a23fc93d81990d2e02240d586c311ca02ac30e83ff11d611c4476527b91ae49b60d687e18a2a065c36186ed0fc123fe1c088ff15ee06640d59263815602841c980078f42001a3c3c045016d02261c090250a6a120c0cc869703561e8c36180330112108c3c3525d81ba0a72928c0970045491603b8022a47702ac050861d0c3218543fe87a4a46b409429a848303321a5c0d587a30d8602ac05087878c3a18543c352278b3e1afa90fc41301ba11ba908c6f100ce001a8dac3410bbe08f28b7c323200144a63cb8392a23b1bb430c87e18c2a1f8288bc56b0f2d44167a3903ca1bf1fb47fd916c9ff30c747fc50d58c9a19b2869c04110053e7e1c4852a91bf1fdc38880ec8fa701a47cf81d31436266451d814109ce1b848698a3500de173484d8a3f0ce6489c517832321aa1954343881d104a209c7c08f6d0e42237c1ef81651462124c80787d2a1ab1ae4836869121aa28c2869c6e103a6286c0a084fb1e5e157451b847514720324204909b147e19cc30e87f5244e114c5188a2f0f9e1cec8198191036d1f4e273814100de1f4c1c68a370aba11cc9318a389f3f28f44cc8f9f105e28ec51a852d0a9e1fbc3dd87ab0e3a2fba811c4db039932366468392a01f132c26490229f3f3e7c51e4fed8ce6489a7cfc06921360ca44178999147628fc2968f0b0fd61fb48128f5103b2055c7cf849b022e28bc7f69005834240ca7cfc1571f3e3fb651886730d2e1b0c309861d147203741e191df03993e7e51d86551f3e197c5174f9f857a40cc18082ff01f244727c6c5ab1edf01141054f5d8ce61a2a79ec2af04593a8e119807700fa008a675c5cf0ba2162a646cf8d0f492c0e3f0879f07252c062e8839b07f52bf6159830a95f7055c1894af9849a0d32545c0c901d128ce06481b691c70abc1bc48df833649b2417c82f139a13b458d482f89ce13844e746298f421d1a311c6290c46162a1f5c5a9075d01a61f58b0109fa237c4718069105e3a8c092812b1e7a2bec8448b0319d62be493d8f5d15fa28cc545814b031a01cc56ec023033e034c0e24a339e7a2bec1f5882f1d4628cc580806909fa42245818ceb15f202ac05e927b0b9a13bc3398537025a2b740818193192a326c0d587290f76053c343818d05be08846464f5d8b9a13bc339853d08120edc30e844f0f921f2c64588390a1a1b0a675c3eb065a33aa7a7c7c508a13cf61f5882f1d4628cc095812500d22c047c2848909fa150446f88e322f611cc57c8afd076e422458184ef0b9a19cc30e927b1e7a2a2c0a5818d00ca01cc1ee80230f4e105c0cf9025225214aa79ec4ef076e14ec0c980c908aa1f243e78c8b0e7612dc0db4f258186072a706c193037132ae7b7868695ff04746b3482f95fe01a41f58b0109fa32ac57d9089160613943398a331d4620bc56e865f21de3d4440f868724f61734706482f82062bfc27283eb160213f4299882f06662a2c7928af90b9a4a648084f2583260fac58084fd0abe01fc23a818d15fa04f405580c91fd93a8e580806907d613f493d8ffe9c1b2be403f9296905f0fac0a58aff0a662c0427e8333105e06340cf806500fe071457c80ab01a6138c1c6900f15f935be1fe9005080533ae03483eb00fe441a671c7c11075337e8548686993302ac1c68c9899572bfc241806907d62c0427e917b0abe2be423984e315fa14ec1db908916061734339861d19161f2441b923499171eec3d587b10d1a0f7409e8317242120be1f58b0109fa237c47181230252008c03986f986660632034cc8b15f22c041f58a33105e2bec0558537017a1be403484a915ba12240e88a8b032613f42a08cdf020605dc0d58cc50e521eec655865509de1734673868725364412655d05319d63e6416f8caa99bf322c57c8b0107d628cc4178afb015614dc03481d11516064c27e84a720b20e2c32a84ef0b9a4a1c39481ae99172c041f58a33105e2bec055853700d21be491281d11516064c27e847515fa03242048c8b020606ac66ec7251f021f1466dd16f036d322e29b84a707162fb621487c30e5e06ba417c0691602)))) (q (q (ReplayFast.packedGroup 6 0x4de61db8450a6ef0374867530b80764c2a9bac3f50b4601041d8537389363d2c864537181f20254011536f89d20ae29b6c4af097a153c81881b8a6d713bc2e69286a6d318749b486c3096212ec2a79271089d4da641c883b0f96414422784af0a9d4d9e65b8ddf04ca396a15bc645056d373e02085a307ea0eba13ac5e70b5609d43084d959b9e365431c8dcaa6cb09cc02280bea6c7173444550a18ce64282980c4eb26020ae29b0c8130fe14c0698087f0a6bf0f442e9535d801e006c05b535b8b5216b435f53599cc237e412f8cd4a6af16bc17c866ca6ab003405c53539be2333412f8e58a6a3182435d534f9bc6389c12c8cbea6634cc46fc534d9bde09646655329a69a4ca4658825b19494ca612e9328a69b333c6f982591c694d2e12e8ec8a69307340ec5347801600640995345801200540995343946202ac57753418b9a25c299fc43f08f9321e01a80390062321a99ec2b106f14cee75a83391c654ce638887f6a66f073c0e35335815603ba999c4730ab94cc666a82591c754cbe0ea908aa65b02a40568a54a65737bc665825f1cad4ca61328ddaa64f3c146b54f7d8cca3df48295021a0421a32992c07900e6008a1bec2af06f94416882907ca6474404075502d8caa0b9c816876ea6433c1496e80b6a63f010c09c531d801e004484f531ba31a082a98cc537015e06c298bc4f50ac106ce0548af4835306a428481b2a62b0fec11483fca627114c282854ea6231abc295530f8a5e153a986c0472617023405c530986e2362a983c0910171001e0038394a60b02f466a5303809212b28c6c049009a129a842c4eb231a4212980c8130c794bfe1cc83fca5fb1cdc3e587350a7e4bf287fc4f30b9a01bc0b590ff07bd4bf606483b70f62142c228520f815614dc90752fb89e6059a97cc511089d338e204861d085a338c36147bd8f761ef297bc4f525df414c9779058a5eb3c4c35d52f383420762978d05920a603ec977c04b02614bb62e68daca1431a2c85086c2a5d711fc7f3847c82ab3c840aa81cd1032149c1e5846882ab13640aa846925d3106c01152e788da11ac26c92e58a4e07327f3c4f71fcd4b8e0558cd8a5c302ac65c52df8aee174a96ec043008e129a96dc5cd1dfd4b662cf822e880b4b340e581c902aa101296bd09f0dad44660229118a0bf417c851d04521461b5296ac52508854b4e0d081c8a5a315fc33652cf9b3234a416b8d7ea59b06740a881c6a39f14b48e752cb8c520e4a8e6c19d23994b260a088f2a58f090414352c58c1e1aea961c60f0891498e0539262a583117c23e52bf807602e295ec40908a54aee32a90bea48f139492352b989ca42f28f0c241068d46de0888d28a0c305548f04f3f88120edc79f4427881246dc2134c818156320236fc6df0ac2132426590608ee31dc417352b7822234d295ac5cd16814ace0c9915aa56302ac29b81aea55f15fc30852ad883e14aa932c3b724c94aa612782930d4e1b62953d2a725564aa471152ab84a6097c65852a984b232da953cddf25434a846ed52a584a6098471a52a384b6396a950c25519494a762bc866ca31700248c55299809249ee2d7820aa47713ac91d4f2782823c9c8ad526d8096200a932c06f24c9490e283854ea47713942798a148b7f14cc24d45bd8b7e16f426e52358d3e489e2d7866ca3d714cc21691eb093547262d09226a367079c12981f6a2db3b8474382d91bf13f3e7e78db291a323442a751198b5609fc105510789ca437e32f853324e5435e1c68498a1a71a2c810cff70a9d404e27987bb0e3a1a3425f81669f9f366416c8d7e9f230ac41454f538492162a3b8c77110511d1e378874699eb13ec2b04c4798f2311c0738cf4991b14c48b64bef8a62437c3f448ff80fe0cb488348f5a1a60fea479c111104123ae0cc81ae91af19cc0a0819321ad234641887ea905f3d4c877413b9ff6404a09ac13b001a04d2404c0ab10151f8608988208fa7037479d400180d200043d2c6e10ddf0ca44714681801602022b4c32311c50f062648f90811305040c984e7022614d48d9849b0fa21f6c7c0872f204206da033c655239100063e98069105e00044e68b1b0a62153c3f587ef204a1eac84d8b1d0ce6019c579914b0d2e2a4c36181570c26187458a80dd039a149c23783b5078643345844067a1362c7433985310a9e1fbc38e87bb0fda3fec3f5902511ea23cc4e686a300ce2a4c0d0916f06962b941638111063a493432c865d026a20840b1814300d61f8419481ab1ab2039c1ba8d4080cf27340a0916f15ca0016088831d10410006034909b0fa614d42418001139e274429c8f0b0ce61fac3f690251ea243bc4e0832322de270c0cc914b0d2e26b43d186c302ae101c309861d13960374921846e800301a484d87d30a6a20bc08981d90652000447b88fb163e19cc1e0831d15ce45bc57a8089106a3fec7a8849b0cae196c3428005097a04fc0a1815f00cd022634b86c30c261874157925d162d019e03381990a7a14d40d58089014e498c3d383dc80cf066429e8535093220543e887db014e1cbc91a40058226001434b848302ca019c03786810e4a15a2340c53d204a1f74361861d0c321bba2b4c1990a6a06b21e0c673022614d4939865f07822b9c8b78af487830664339853d11f623dc08985350cae196c002816702c604fc0a1806500d6) (q (ReplayFast.packedGroup 6 0xca4158837ea88f0a9ca23527d809a49f2a69c38d13d55346339869706b24532a67c5a7255553362ff8640a9971a2c40e8f81204a48bc8ad54c98092525aa63c1fb0609531607d82cca98719fc33c8f12a98315d42c18610a97f13d482c91d9282d52f61e38fb2a55f15c495754bb8bce093a217c1eb03da0a02215c42b0a0a10baa5cd025240952de36e9490a96b173477a51cb8cd2472a7c8c1fb1f2146e61f791b8a9670ca4a58c2af06ed52be317905aa95b0bd4185540189965002a55c3c700ee1002a54c141217d529e0648450a94b050418e8673217d3ab6185831302a60b32753ce4b1d4e18dc75654a3828228caa50c4c50a55527e2d385a9095952761568376a93713942778b9ea9330f1c20154978b56082aa4ac2470699524e1e5846e857703d415d54918d3a1aea9e5d3cb0d0d523e339945ea91b150c1e18fb2a1bf0c7486f548b84820a5aa44c3290615521e04b829ca90b506c236948381b6008aa40c52708d151fe032947d8b8e0152a3dc1ed050551e61ac9206a8ef07ec9cb547589d6153c3f787bb0e3a49325dec401177a0ffaa39c1b7018611ba936c5a924d947c61c691f10a9d51c631786d90a4a51be235846f0786120289ac31d2269472e82c84f723954b462b792d0a8db07ac17e546b8cbe126a02ac32900a951a603e8201045546ae279816b0d1a01948d554678d7a129627b84a49d4707b4157824d049633ac75154658bea195435e54639e12061aa30c31b063e275aa2fc141233944d686f84bf22693ace27d8475202d3a766d3855b1d6536766ce855b1d393dc61ab883109663dc2890c409019206dc92b84509c8f44843464d899c8e3622a24d4491b3540661ab901928af3e048129456a8bb0a8c1b6545b86ae3fd428a901aa16b066c1a990b4a89f513c6d752898a0e4a2280cc31f203144d62999134a8b319fc1e48f68906319cc1ab836b216a1e2428a8830a48b13ec23a83c307f6100c0209244a8af0d5c2fdd2050a2a456a2fbc5fb0bee1f7aa2ac35506cb0d94a0a54539b165146730855b1cad513e76e855b1d91391e723855b1ca151367c0902503761454902544b89e60c7c346516589e64592a24ce930ab63a6aa23c0ad0bfe10bc32094458f82205a8d0c2ab03f6510c1fc939698772a5c0648b18986b1b6c8d04c09981230d431b8c3aa8870c940fd822aa8833adc71a83391d0550fe127856f041550f61c3848b09b950ee2ff863ca8730b0c080c14902014a162649284a86f05340315435899e12341668310a867395472f84951a8550c61e38062a85f0d5c1aa8a98a85b168c40150a589ca4292a15c8350efa0ceaa14c4830a661ed2a13c893112e008aa12c7cd0c7d43a633990e88df3053c37c46898d1212c434754238b9a4042a10c32d0319507e33e941d829e0cb4189541b81aa3d0aa0cc6730d2e187493353e589f611d42af50df89e6045c86f538582ae072a9bdc61d0c79435e29990d6a6874cb49a152a9812e4aa28f4c4eb23d140462719010a27313a489c52ab8bce4f92951c25526f50ade16a82b6a5430b849c2522984a64a8a3d9d2ab2541191e27b9228890f121c323438387061eca208c38308214f6e2d693daa66f052c99b536581224d92807c323201d07de0f181f6a813052ca04541789ea129a997c4fd265d1b7e0e986dea5330bec94c50e589ee4392a0ac69706aa4812a09c6a3212d5046162905ca7e7187497c86c68eff0cec3bf877d0e7220d49f9540fa08606ea974c46d08d60f2c974540d8a9a1fc44098640a817075498b5409839e41927d9c4891f65501e1db844e88cb14ac04cc09908c94f9e0d0854727cd501634b9368a8073a5c76d82df1be550062648310a7ff134c295515f870a0e248af53fd89ea414a9fdc8f10c3a240a0b8c17109b94fd603f93f49de33bc473386351de54fe629486baa7ef173442a53f5870a0e1c27f8400a69b4d3471853f383364fc61ac93ef8d8a4fb625f81b8a7d71a8c35d53e98a8a122c1c391038cfa440a9f3c6a30a554f961388610a7c725541c6895ca7c326144ba838d13251f9e04887e6a7bf0c7c97d516783f60bfa7fcc6731ff1109e1db853709e20e34089849922ce1f443e28426a7bb02a40558a8ea7b7128c1d845e98b7617a42c553d989fa42229ebc5410a8e07629e5c5c7272d40c62a89031037541de283851520ed309e60193cb17fd0ece02385a90765305e5ec8c27092a305a9eac06501dd4f4e30e8abaa7a307bc0f6834e8427079410953cf9f9607e29e6c1ed049e160401153cb84a62fda9e4c00f017d4f1e9d58c2aa78b0c9426984d5062508ee2ee823aa7872f045fb825f18054f062bb8610a77f147428d8f36a77b091414153bb8dc61ae25e5c0c917954ee62ec823ca76f1eac8925165828245928edc12323b54ed60fd8280a7673f2c9d253b180a64e729d7c08b04794eb60298214a75715142a086e2a67f150c2a0933ea7531cf43a48f94a74f177411e53a580ae4e729d1c05704194e8639e939f8e9208329cec5b904294e6e303858aa733023406f5397864a08b28cdc05723354e560c9853103554e4e33987f4a72313ac15c538f8e4e15429c6c5410a8e07729c5c05901bd4e2601881f29f9b3f3411e538789fa15829c2c2dd1bed4e0e17f84a305f94e060158c54a6ff00c462a537d87e23e629bdc0870479) (ReplayFast.packedGroup 6 0x49e2b1ec14127bd1e7638b879c892f14b424b563b80fe3d5ab1cc0650315045608a91c0a7974f2c18550c78a86431ab1bc3a5094d4f2e32a82f32795468e03791a2a1b7032486d563580ca3ddab19cfe705ea415a95dcfe720ae040c95d507189d6173415c87ef2af241c2a41c0d5290558c626b80628e8f1d1c0fc562f819241aaa66c2a7299958b6153943aa17701bc85d520b882611c4b1484470c26482ab15c2a70c8158a620984712525589e03780ecac4b14bc2a787eb1f021f14b11c40919b7032466d53138e6e3e043e587eb26250e6e1cd8442ac43197c87790a90d11587e08191c4ac3b1734a0651c58a6247149ca561b8d3a1eba66fccdf093556261999588ac331be4ab9901180ca040c808508189a20534840561787921372417c82f1e1548b67d7922d004558560948d6eac27187453156118d1a1a1c17081acac1f044c24d560d813e06a289bc141063a44dab05c00f003e04c2b04d191165d581e32a8f5c8847108ca1456059ff641f2b01d059095a13dc7cc56018a5a045c32f9474abff16a440155fd8ae20b32afdc25b1b0957e6015859703f1576e80d95db06cd57de07d95f5809204e2af9c38d12f91b4636894f51e3a1ada9edc04b27b557c62779070abdf064479c55ed8b9a18faaf5c103209957a625391d920b14536339914cabcf0d4c1ab8a5cabcb48e4af1cf190d79534ea6989e6abc310642c55439824650e2027c4ff0256013aaefc32d078157760f78314abb71e2caeccffb21ed575e14887aeabab4d8431f55d386a60d5c5b355d1a16e2812ae7c1931fe957363349518ab970af48f04c35a112132461a55c98caa5462ae3c661228d57161b18d8aab870b0467555c18c5e29eaadfc1ef03da0d1aadec6e31b6956ee5928f3b164d56e6aa88b6eab6f1984aab55b58cd2415aad9d45d15e556c633486bcab5f01940818184ab5b16a42d39052ab57040c64655a9808604ca3e7c7cf0e7606daad3c06522495696824910cab4707ec1208282ab43464459a559f8caa12aaacec8372b371eec343405f80c2017aaccc32528ad565e1b4912d035d5656055838d1029564e01581f8ab230d5cac7d0af282950e60d19438a41b4834222558d8556362aac5c505035d562603c81290309561e2de8f1cab0b44b4ac1c537015e06baac0c2b306753e0e7c181ba8eff066c3bf557f8f761954925557d8e323f92abdc3a3095955e60819012aaef0aac6cb557585520da2ab9c3271ffd4e0e0f79382aae3091c1a7556f85460da2ab6cffb2ad702a40d755698c2654caab3c3172001559696e80b8809f0e8478492dd231a013a821d0430371555e81b87aea8af19f4189526188124984214507789d60d5c339814128ae41dc3f595571e45558e18f8f26aac30aa4064940eaabf11cc2af555d89fa157aaadc3a327f9556620a824d0be5555e284854ea1a713ac86947cd8c7e1f3422a55558f261f6aaa9c67d0629492e259924aa1c71a3c15490e288bb117426e55518c5e1ebaaa7c76d0e5155360a081b699bb03242048cdd035d551e29b9546aa9744b41b6468f8b9a13bc3dd868f0976421aaa3c0ab035e54367fd878b2129423e409872a8b6b14dc0c9831b0ce60d5c847950d1e36406c32c865d028a051c3c4878b0f1a1a548128ffb0f761b240d681af0d1a16d408c9546aa930cb40c45547814a4702415c4e50cbe064c415554586ae36eaaa1c4ef0b9a5342aa0c67d295d54f61c6953caa730d5ca9c553f8a660e342e687d6aa7b13942998496a97b0534a5e553b8812540aa9cc673106212cc37a518f8cfe463aa9bc543078654d6246867909b948ae128922aaa6719f482d47d789de1f5aa98c14f065a062a847c3570ce6516c1b384b3211e1e32a97c32d046554b633386630b1554ae2778533071a125c34283d8aa1719cc93a48f5878611d427d88f507f616b4a8586bca9a319cc0cd83590d2e53449028835106e1df43dd868705aa0ceaa94c31b216d549e152943aaa4b171ca91c6550d0d1f0e05687c32a0542ce85981baa28713ec23a855c8faf125c3eb8f511eda207c8a146f58dea1a2aa90c34d2a3f17c420f551d8f560f62a8dc31b0d15546627a9058aa2f13ec1e1847507f93ee61c38fb8aa2b0af4a8a47c381d61c443e15515864a0c02a89c3251f4154460819416aa1f13d496e94bea9d34554a74550d8ce6516a47ac475078613ec47a8eb2aa1716a42cf83faaa1307ec155939705060914675513f8832189c12285f28d1f1eec3d5868f227e0f62a83c7d5092d532e18f84f30ce60d5ca65548587865212a82c3250455540e05685ff08593e0e7c180eaa8ef0aac0345165855651da3d6d1650f5a1c7aa80c2ab288553fe15585c728ed448629f9120896b12d43da54fd855651dc6e79442a24310240649121036e12d43da8732a9f7030c7994fdb89e601bc2e6816b1fb61a22a7cc2531bf153de590919f167153d62cf85d2a9e71af491c8f12a9e3199c3319036a9df199482c54ed8cca182c35e45fb9f0240942fd54eba0262042a74c6bb0d72198478954e788121f143d184b520d15396a728b5d06ae2de2a72c35306b22e5aa71c31f1fe553866f38e7905ae354aa3dc1eb28f5537e2b9857b0ba553762de85d2a9b70cac1bb54d98ba608b2939c4e524e5535e0a78312a9ab0c4c185867905994e0e0f5938286ff))) (q (q (ReplayFast.packedGroup 6 0x2a1c088815b263604d40008d27863a349a98dd03d0fde1c745438111063a404c0b185c700ca1734546823509ee439498d572181c20592b8fc47d20ae11fab8ec1032a315c6e54a8613210e18745468a911e6a58a40618f17151d5c6604780b89bfb17646fe80871f993e6e7cd823cae2f2a741c68aa2ae2b12341664c4d992203846264f8f9f1e02c2881c5452205376612e8dd8ab270fa402e83ce8b37166cac9508182924202b89c67321494a967658ec70c663b22914d713254a48a471157139bbe37cc12b8ddaab3b19ccace9478a3033b843428ed69d333a646a94e799cf20b5416f8de29cf3379c16c8e789d33460474c571180ea01eca4ac0231f5e52529d6c5d1040608c288dc53522353bae01593ad1f9631526fec59704ca4dfa6fdceeb1bfa16546fd4eeb8b3a165c775468389de1eac38e91250d064262b87c7c5204a41a425d86c2ae1b19cc7fb570b86e20c2ab84c14d2cfd5c1e194949cae0b0dcc6c55703851a0ddab80c14f039e5bfe99b81cb2d5a132418956fd82ae0cac0e792cd29a95bee03f8402adf3068479c56f7864a2bee33e8afaa3ef47dc2c556f588e6590a917c1d109fa48bcb4c56f38ab64e12917d6ad038d47b627591ed282912e63c484b90e624094258922eade3053403a8f54addf3b746fc825b1c755bb69f887eaadd70c7c85b56e98dda1d72820c3570d924102b73c0910f0d5b9678494beadc702cc05a8022adc3055cb6fc1e1038d2c0e1c08b02ab8b369cae28d9a9f5b3eb43f2549fa93e12b482c844109ee49aab6ec5a307614ebe2ec93aeadb7094430853b39b4e0ce46c24e85a76607e20e2c0b7011e071216dce851a6e37dc16d8de29d0b3a146a782d91ac93a1617182d71d0900d6b6d80350072356ab6dcd37006e37b2b6cc6490c9e0c0ab6bc03b1ec907a632281e8adab166c171803503f15b4e2c981f89dcf0854001823c9dcb4c3498583fc9b733b946dc855b1dcd5b460ab87af0a520732b67c0dd25cd5b3627d855ca13313c484c56cb89fe3ee4011807507f95b2606e962383c24e12930c7c51f02064cb114e7b8a6e54649fe8103071649840d44d519aa20b7416b8e7a9aa335641688d50ad8f03d408f56c59bf2359c16b8e86ad870f1420056c180721cfc3cc81f70bfe0e4ab5fc41908dd3c0631b86391e015af607c81a6ad771facb5cc61d2b915ade296852f0a6229d2810c4eb20414e5629893952d6b3fec3f68550ad6713ac8f75031832640c2b58c0ad2d5f448c99cd33901d5159e3a48723275a159c0f44ff789d617342a68ff70d0d5ab60c6818900b200f49b856ab891e122409c4e779ce21a1473b56a99cde18dc77a56a78b0a00441668139250a0c3ab52c14b039e072aa31c4f90256518ab51c59104260e4cb50c7990e9559de877811d0fb61cbc0d45367a6ce59da811c465204545ce2599172a90f521c127569f89e212f40af83dc8bdf17bc1274be79d0a37dc1688e9897cb2f945f3852aad3b4e448139414ab931f1481286ca9a7313cc18f868a994f040cae4437b86460dea641cc871a72320c01b8ca69a7300bc0198d38a6cf5a749b3825f199d5a761328261196d59de6f9967726cd5a6e34e86db0d71336e3e28f8119b5448e29785509e2b448c78a56838d3a1ada9f6c0f90261238603f8eb28d97115422984bb2465115eb4287eb27da5a0a0dec1bd037612f425f85130a2a115c84e86ca8f9f102406485370156064c0db87cf0e661cdc3db870f11c15a660a581d103955a5e1eb8392ad2b0474642569385521fcc2a8515b8282001283cc353033613ac8ad8f8120f15a460e7814f06563d5403d8822ad1f14c42a7568d820605841ed568b80f2008aa39c13d09b251cab37c0db2cdd5a26b44835906a62e42b44cb5906ae2dcab43c61d16bd5a163e28f812c5d4c4e39b93130f9612bc22a56838aa20ae4b3dc5052cf55a061ab9243a3a61fac921567f80ee50c2b3ec3191fe502662938098ac8f068cb23449789c2125a8a3c679228d526e275949aa1af138c86b4c8b89de322a945c4ef25154dce29a9372a6431224990524d89e64932943c4ef250d529e20a85f2a4df0ed425d926f08dd4fc60cd90251f021a5c9f8525786ae187436452438192490c15c85090a0a12bc0dd9257294d59ee25987cea7db14242a847cf81921f3c229506b819215443f586d91f021f14309906aa48715448e987ea903718b423746c99f02409436386c90a2a4fb225cc3570f121e4440d902520a2490c25c56798792506ab3bc263194941be8378164aceb19843328fa2ace74a64a6486bcaaf749ecabd820a9a170e241c2844898fb31f40738d0aa7e71b2425d93f2ace33cec1489628acdf104ca4951d38f8a3e0406481bd037612f48e9566d8206201aa35c4eb28d540a681482b8acd70c6c18f89e0a9e71a743d794f10c5653cab1dc3332c7546b61c691acacd3030c95e566783f62c4ab32c317061d598e18f836cacc30c7c838565fabca198c2c586672bc93e7e2458f9ea16b050418f90b4acbb19bc189565b82ea08cab2cc5b1100e0ec2b2bc31d217d59562e6863aaca7592c01156518892112c209847eac9f3b6c71c82571cbd59362b985850cd9592e0399530ac9312343365647858e0402a36c1ef28d9591603a8f56ac87104c23556418c1e1af2a35c52d28d558fe22584470946) (ReplayFast.packedGroup 6 0x2e6e5d391a31fe234a40328b9b042e06146d181611345562e3a48212934702b405489a2a347468c70295638d6a36d28d1cba72c063fc61288e0529920bdc10d8d9b1b5a1a146d94e059b5e09746c24bad992e09546c24ba7854e362a5cdc495015202b453a4acf84a202f23cec79d0241260e1e880808f5b0504279831f0b9a01bc3d6909892ff15ac53c46e58192064c05482a301d61c243858cdb1ff6562a2b5c805159e0aa42b58bab10562d1c29a819312fe260c8c88b6d06a6503c8219597018a031c0a280a701521b9458996670e7a0aac0f98dde8ed7027c145456b8ed628342548b47063642543c58ffb1c0a040c3b58a0d09522d1c5d6831b100a2b3c84a878d0f1213e40c981ad035214142b58f850d1e336c5cd8475174d38163b58a0d09522d1c5d6831b212a1e343dd95190caa1a242e697848ad71dac50684a9168e2eb418d8805159e42543c687bb055225fc4c180a701520284589856b096612fc0a2814724961a3437686550b921d44a8c821502ee0aac702456b900a2b3c3b58a0d175a15ac2ad84a9168e0c6c84a87891f02064c0db80e118ce05f4a244bad8ad60d84371456b900a2b3c3b58a0d09522d1c18d84f90ad62eb427587e917de1fbc08187bb20b21954345866f283915ae3b58a0d09522d1c18d84f9100a2b3c0c9897f1306489484a82a90f121e2c3c6878f1f023fec3dd868f0e1e204c5cd8475174e0324b428cdb146615ac07680eb0c36185c2078145028e492c2e580270cb247023b5c805159e064c18f84f302821dacb1e95630e321c741a98f810f1a2db40db80c306da0a8414a824128ba2c4a3b5c76b17362014567814109e60c7cbbd91a317591dae3b581030222044cbc1476b89e60c7c0ad8805159e064cb1e95630e361c741a9876b0f1a1fbc5b687e9175a13eca2e8b132b9647845a382b310560b9c5d5865525e120161b08805141a5df45d68a791fe21fa2bbed77d162620145068a792ef60c7cbc6c2a32a9702a4aa581a8aefb5be45b68805141a0c7c84a8805141a29e4bbd831f0f121e2c3c687c51ff61c7480981a9209a5df40b185c701c2141425e806500de5e32bbdc1132ef55e365cd84511d662e9a74ece9d1d715e26037831f0b9a0dac3c687ab0e3a26068b99098900b29e4bc48b47100a2eb43f487f70f261fb47fd8531029626144c082a906da0c5c8028b6d06160c4c82682bf0992040ca98964b00f25e2e0688818af1320145d687e90fee1e4c3f68f511ff614c418d90ef28ba2eac58984f92df22db4bc3d04d020641642539531100e01048ec4addab12008a402c985130213f40e8855f100a052cac483332e5206340c4847b00e6048c56e480583a213f453c814b168e0c6c84a878b0f1a3d448778bab0d1e2e6c1968f548ad71a2431f86410caa196432e861b0c2e54642b58103100a06a40548600af0b201c5cd5783968e3e1c5d54ff18fde1c743d587bb171613cc18f978317563fc45cd806f21320f6c92557838fde1c743f68ffb171615240ad8a7903c245640898b6d2c7a40745674ff18fde1c743dd8b8b0a920c7c0ad8a7903c23fc432a924b2eb623cc0818f87168d3fc627b87ef0e3a5e0c5678ff12c795e0e29884f70fda3fec80e8b6d2bd64162bc0c32d245d5dfe414879321295df618f909327be5dee5d58103022257345a3577985560a02bbbc3570d914e3e298819901524e3abbac73b107a1cdc3e580c90d97187436557738b3a0e54314c62903ed5dc61ab86c920cd48460359210aedf0c7ca2a560d82065832981c04d26055db681785290f5d5dae0f0974303b95da6195945691a313ac46893790f8a1f2c3f588390a9e141c90248d189d619cc288850511a15d9e31a86391871501e0c9904306d212fc3c4878b204a3fec87b86c4a4731a7c91c5233a466501abb2c53101520a8cb9d57638c1e4faabb0c113093144461ab9110aebf14c4826522186864882baec5352c1d5d6e18f924b27bd43c61b690f102c55d6640f882710523fec39087932e47044418c9722a3d7144c8f5575781ba498630992e6951702ac930870915155d561508376aea7064c958575180760204ba7c01301715d3608181a8ae9714d408981aaae931ba43c1835aae8f01bc1ed574583a6422a7a2c53701563d121edc3db0206058c0b286852d3d5d0e0a5921cae8301947ab573f80f2062ab9ec60f050d5cee99c8550ac730db407683172c7133760c980ab19b95ce693087249063050418f88308bd717ac20f50e78c1e439ab9bc43d261948be0a5922eae6b07bc18556978b225a5ab99c1a10d520d32773c5b90bba3b9a3f2c7490eaa08442b287e49e2b102478a8450988700b462157318732110ab97c0dd0db21494294846f09b20732b96c31b0ce6197c939572986663d5603f8f54a2a345442a757278cbe0c74939531b935a286cb948a9526365c9c4d68a1b26365cae19194b0ae5326b450d86e12e4a2a1c84d8111152e13cc339831d2e56058c0379729151a3cbc05e572b8e361bdc414868b210e195454693fd20ae0e2c8488a8eae5301bc5468f2f06524f74662572786c20004b9281d88f0b3e242f38785049d5c9633486e1244a4ff435f86b90b5210ec3508610a05740ac81e531b950e4c6c034831902221fa43f687ef0fee3fec38e87932e4706a40b180e706d94c6e19482af06c2)) (q (ReplayFast.packedGroup 6 0x21c41b0864703ad1bd641c92228c8f271c33996eb0dea0d5c6c685c911da2bcc46d88d90b1e037423a83c30c8e0552476c9c72dd61bd41ab8d8d26ee163a2e4c1110a6a5c9a2c7c6732eb234e432c944b0b1e044418f84f3055242542e4882d0f121e2c3c6813f204a3fec38e81a921ee058c05092230c3a185447788ed242136364e3831f15b62a1c9bb90cf15c6030c6db4a8d8c3a572489849c98caa17d479646f5938e0c7c33984f31392040cbc295190caa0aa437a49c9863e19ccaed49c790e226643d280690a8219cc54682a92f82270c351919113820c6c1b6878b0f1a1e3c7a887bb0e1e43bc84389cd151e271c27a932103ae156c8c290cf1392030c78b4a8d90e226643d28069151a075c6c689c326ee464486789cb1382030c18d8db78c3a5eec84a4d8d8d2e066485b8355282a0c5c602c83506161df4ac04a8d80d236ec1ab83552f6a26b2473c0bd216e4d0c66248e581562b82438ca8d10e2064c997806906ae13f40de82a92f8223944738c0515c64ccc05e92e315c1301627e932f00d212a48c88af115e64ccc29a93432b2d239e9978069151a21c415497c1037a19cc1ab88e723222bc446d88d9180a201c1e181231d3e35a63319238980b12a4997919115e614d427288d911b601a4154832d029e13f42a08aed0b9a36342af8c052a62319c0818129024647fc66f838b071a195457792390826483422191411e324ba42e18f66980b05d46b48ee3044e4dd47328c05092a16f478e8e6c9ad335141138d689b1b13f42ad8473031206348088aee91cf4cbc0348a8d10e22394154832d06ae053c27e941d09ae239c80d855b1b1a06341138db6a0370d5c7718e63044e54c408194069d3f13f4403807f08ea0ff4759804b19d6189ca4248e789fa171c2e68a8f15be156cb7d48e5855219cc0c9835706365f14ae790b32ee23dc480d8103023204240a380c50c3218542e685cb0d26201c47288e7238121c69978069151a0d5c1968871146246445178d9d863621d66ce8e9e90e319cc4388875265e01a427e93f12a52467c3fa881d0f4e1f444068a2f097a030c06280c9095228e451d93fb055244745478a350ab6201c03f8f3b0786585288ec147028a12f425985cd07b256748b9863f005a166432b911ca7f715749998475146e28d4a9590868eff1a5c3bf4a8d951a21dc439978114352a36360932f00d24fec196814f0a920c4c33782a92efe5f045468a89100e40040818a87063642543c4878b0f1a1e3c8128ffb0f761c3c87b971b24455dfe33782a92f822a248008a8706365dfc84353fb865a053c0e88a8f11fe4e14b9a831301ba48bc33f858129be4fec3188dcb8b9a372abe2c6730636576a98dd31b06f55f0e279910d194e1a2a08ad16f00d1041e0838114af7f0cacb7f57b78cf20b241875769829e5da2b89d7a522453d1e05591231e8e06a29f9c32b252d40562a784b32029422ebdb93b0a0c703749c24b05a04a1f1430e93f2951f2c1447f8a8e9e2b032415487cf097a3c520dec357037931e630e84b524452c1e18d9712896b506425a8834960b5efc586908b00d22c148588aec960b2c1c8458b0500d228d463c831b23222b7a583d7bf161a422c0348a35151e13f42af847305522c1cbe08aed20c62a340c9835701925dd40dd57c186aa563abdfd3d9151d5ece84a8317245d422e9978a8e837b1874bba80c903792a3e54789c7211601a415497b3151a30d44188b0caf6730d48458069151e271c58682a9063e5154bd957bd8c3a5eeeae487889e8318bcbb64c79884201a405e82a901563d046484a8fa11601a427d917b151e27244cc908927ca27444e580bd0c3a0aa40558c91193a0a4463c80c9270a26b2857d0af0d8d2a3e8bd84fb21162a3abdccfcb04252a3e84480bd00d25ee458982a9063e42dc4188aef203a2a3abdcc0692f7228fc154831f28aa20c4518901d14355ee603480ab0552324418f8f41992a3d041128c8f0b26326a647cc911e8208941118c9b191e30fc10997b79f964e02bdad01d1385422ebda84fb21155ed64e38a3521161b8427a8b09022634d41bd8134af67407457652fd82821f3a8d1d7852345143e97e87b10a1e28cabd8c1932e735ce486457af83ae0d8400057ad815631e2bd5d18d24f55ea62e68a8ca09306b4824963caf4f003cb0594beaf4b3d1c95857a387f212020c7c18f06a15ba6b74823caf43136c787807f1eb63d5abcfd04902c9496e01e925aaf3b41248495697805a5a5ab41c6692d055e6e0db87eb0966153abcccffb25610eb602583aca347468c5175797803a00840d38f9eaf2b045ca35579389ee414c82c83a110015e4698d8cf4af0b0444bc2531b86c200040e9931aaf1f074c80e4cdd8a6e3372bc2c11315c946e688687190e363e047fd8a3321922c649998b12a347045c0888a3a9b8b10f48dc4dc38a561a747b04da19b8636843428dc49c0b468c2fa82511c0a36a4bbe8daaaf0705840148070aefb10f405e577b8d463c12b33c4f920a557ee01d9140a347361412b95fb1afe362c10c821b189e36b46c1879d87ae00b42ff96a28acf03d42b340379f4e00dc24a879c9c0b381464b4ff1abf636ba6dfc0bd192d2e6e6cf8b9b174e08646274da380820faa5cdcb9b1b3f361412c8d7e97372e9c702821b234649f4ab18b9b1b7e36f410b86851b3d) (ReplayFast.packedGroup 6 0x21644788959070a0c7c33984f30d1619549fe911c904323c44ac9025104222fc48c941512712466351897690433e04856885911e225640a083571c1a223a3f0c7e1131642b442c88f112b22624447903d22221fac45f90251042438449c482191e250544ac47e1931242b442c88f112b22084447903d0fc21fb43f784bf1ff61eeca25867d20761734b70896d034213dc49c9159130d20864c488bf215a21640a0888f0fc342b442c88f112b20c7c1c287e1000a20844c389190206477288ec98722b2223a856d11d131623c44ac9131117e0d5c44790ad12320aa4ac79191127142b64788959223a262c89888bf06ae42b44c4838510565f14a888986a263223c856898909fa44c44c3911d131623c44ac81d1203a24e4a0a88351ea23fec29a90ef123257acab95131a23a262c856898911e225640e8901d1272505441e879306aa457478d8918a23b42b44c484fd27d142b64788959111e1fa43f59025215a24e4a0a941f131542b644786a312ee22fc8569191123142b61c2882b17de261c0818f9f89f2129a4bbc54703423e7a478c977123223c41c2911d10b2502499788bf131213ac4478531105e064cb4789870fda13e47fd90ad094d4476478909b131625dc0ad9067131224643398385002200844478131022214c42e494752352261a833c6a3070a00442c280210ae61b8435c8131282e19b24bbd16f11e3419c48c8939070a44744c484eb2262216444781990a62426c4c585510fda3fec7a8938f11e244d44c3974b2c1e027c055865521ce25da89ac5510fde1c743d584eb070a19a482984f712da5d1cb865131a23a26248338919064624e484d898b111e452c45f81cf06ee223c008801d055a23c405b80a9192d4476997885920ce246449c888f21361b844c588d7117e0dee0e9837aa1e319a49fe506792720e140088021059e43c44c3911d13121b84833511da23a426c4c58655070a44c442c84f9094e223c7fec103033214c47fe513189d619cc18e868b104e414481e888ea23b0b3c1c280110042414c25684f9026143c616784912c9a197c0088021111e04e408e8d64a1673fc46bf5067a82e502c098503b8a8e055ca1e5027870a040c0899417130d406e7fd9752a023148428d84dc89d313a48924fb9a672153a7a7c19123f93a7e37487829cf70c7492a4e6dab4a06a23adc35d0eb608fa732c67d0dc5166e16f859a869319347c58ead00420d226ddc5d92545363621e80b89a4f038c68e4cc3880e184ca374c3f8e4a4ac261dd17722492c660718c3e951f040c4044a8d8d2e48148138550938f18746e946f183ca16e437849818c3a5c3a477c5cd229923b607381a891cf184c06196f48e6b2c14833437d86fa1cd2368c69d0da121c608890f0900b100c1ff839d1f711cd68a28a3f1202240c2a0873510e25e044e8831f11ce1a8c8029377219e06845748b19018623b440288ef163a172432f84bf226523be18f84890a56101c47787190f8a114425e84bb076e4aec58648ef822223bcb9193df0f1212f47a748ef8e4a1ca43e2871d08a212f49ef48edaeb2044489a80ab163a39ec0d486550e521c74bad48e7947e2bdc0cc890312025e044e8831f02ae42543c5878d1ff61eec38e915925622c7440284f511ce2ba4088975b0d1e195482b8b0c91cf0c9433483132ab619fc46cd1552bc921c68a28a3f0e6a24044818a97032621c44e888d9095235a48c88b1d15ee14d41a982a92b2e503c04f80ab018630ec2b584131ece0f242398f19088d23668a28a97147e1cd443889d1065a2ba418d8e9b228a2a5c51f873515d220ac58e831b10e22744196814f032642543c5878d1ff61eec958856b062613f426b866f210e2a3c586855b00fe4bfa438c1930e6a4514279831f02823fcc57b919115d20444416963d0e321c6c7c08ffb036e038c0d44735a28a01a4370932f13a213cc39a8a970282064c438800109ea5c94574831d022246e2438d32f13a21b8498b8b1d226e0dec5744735a65e274427986e12e8a074c817837b09ea064457490bd16390df64e3837d063e1cd21bec73506fa19cc4e3887106c2075c3e78a8e8b1f0edc30e92f924450df64e3858f062e0c7c03486e103a60df22c7c58f00d21b840e983291b49191e32a86b68b1f271cb7586470ce6163c57687cf80de17348438825104e3db439089808b1f1f3c32389c7200a4ddc2c782a911b1163e2c78ade91b313cc2e6858f21d22b8a3e7c647138e13cc4388a350f9e2364034831f0b9a0aa4a2a90e914624ddc51c48d9836a1b840e9931b262e28bc8d181350652349a3e7ca1b138e406439ac7a500d1191e43883d1151e191c3d281d68c8f271c323887109f60f445478735145e0c74ba28069055254a45189377219e28e40618a8c8e6b1cd4ba2900500d25bac51846478c8e35a41e88a8f09f6271c43885410e6a055c80287cf2e8a01a418f96eb064a236c46c8313099e135c33f88e716023c648aa858b082a14ac2218447033e40ea473c0bd2686330a3e7c3d1151e1cd480281b50ab611dc98d8069063e0c94473473583ae5c94bd7464787a22a3c27d8673138e13cc438864700d2000437097911e5e15740a0945f08ea1cd43e7831d022252a488686550e3241b43e290db15e11f3e57087cf15c51cd633987350f761c74be1831d2eea2b8a323c3d1151e))))) (q (q (q (ReplayFast.packedGroup 6 0x109c2a4885729be11fc4ba85cd1d8d215e3f0815f0a6213ac2a787eb204a109c9c789030fda3fec0cc85490e7211f430790551a151ce627f8385070e01fc1fe4735a1362332213c6972461057e0af87e108f2109c99787350b0215ec39c863110ae264c37086730c3a517c6e981d31189215e23c883ba65e46e239cc479066e1b7a39ad1b910bd109e39c84790fc2109c41d44938ab635b2213c199002212440108739026611e419b87e10b0215ec37086df0c62109c24984fb1e5e5d1442b87351179124ea6f8493022621ac9fb91f0892735dc6bd85cd0c3a25d2213c3370dbe004424880210266124c2048c79111e109c43546df8a821b7c89a488f8a820cdc27d97452f2e2f1c348869d117e21aa41dc0110922008409984930a820cdc42086e1107622344b884fb2e8a24e443797970d22223a4b8c38529be222c9b1912a9077210400880171e5e537c445936318ed124e1c285330a6a22343708f2f29be4d8c6bb84931ddd1ce6997847882bf057c23c87e12136265c34b861d246220dc41c883b0f561f2c40987392c5e26244648971039e23fa0afc89b0b0211e43f08011004215ec431909b0c62265c34b86730c3a48c441b815f12de04cc4c781131ac5057e3d587bb09e61f8429d94df268225c461b91250d1a0edc0af87b098f314ec34b8c78978f44d4466496f89ee212e1c280110042212c25348d78a0a499a423c33129391cd644688d7130916fe37189c688f311e45e387e1108e1cd42df8e79055225bcbe08863223a265a73cc5bf0332139485e896f05525f0427d8e7910d6422436d869d22ad39e615497c1066e39e40a791a3124e0744b94496f863e54348ac45bf91360aa44b7888d0b7e0aa47718841063e5154b4d889e9dc70aa419b8e79113e0d54582861d101a18fc474c5c727e916fe15484e5066e195447488411cf2227c1aa8b050fa259b42df48e9863e538c43794551926227a39ac847178e1f84474889711360aa41c293fd066e46e43348e7910f6227c18d83550e6923a64238bc711d2263c15497c1228a264a4b7c4fb070a0e1c23b83fb07fa089c72b48e988f22f1c42387e1002213dc1c284a70042414c3348131003a42c49f48997234615ac5f381d1015602e464b456b932e2f9c2b5484788f22f1c474896f033214c43f487ed1ff606bc3fb879323da211c4c5c31f212925be44b84f72d3a227c1c28011091600841c384a720a619a4881813091d32f1c23c852d11d247b444f869d0cfa1f8429685510fda3d44835886f02ae40ec27f88412f2a566443d48e98a5a06643f491ed0fda3fec8ac81af108f027c2458387271e02ac42388e912fe42b442b48e9870a0e249614847908e240a42ac69706aa1874857484ba352414a23ccbc708f20e1442584f90952414c32a885509d623a44b785cd22425a744ba496f8d121a1c18d86732242249a474c81d104e409482894150fd2448444f485588f2212c81394df268244848fe484b978e409c23c94df10964d0423f8ec6909713ac15c87ed1ff6212c08188552ebe210242ac31f20e25d7c445484b8fde0e1425686550cd2212c18f95f10fde1c743dd975b11d2222a425c385095a19a442a884b063657c2474c11122ed11e6813898b178e3bb434e91491dea11e4a4d94df0fc20e1447485cd1dd23bcc3678ee306a625bc7de91dd11793ef69879271250125beaf9898e91d33bd423c94df0fc225c44b7896b1e1614b43f587f10f8a204c8349527097623a41558fbd1cce40841b18ee29f7b25c44b78f0b0fe2204ca9388e905563ef431c8e6b0d9e398c1a991dd11753ef6154863c9deb11e4a6f8ef5268217344b7896b1e161fc44098fbd2a4e23a415582a91cdd3ef677a85810ae618ccb548fbd1df13bb623c87e1070a16042bd86310dc63bec776861d27c1262e813838500220e2400e847f1315347e0648d1ea3fb16042bd87e1132e18c437191f18c3a3bfa8eed03b283e1402423d41f108d45de18f891f20e22452813d1770a820cdc81351b9870a004401091b8a04f1a7436d9026a373505c9fe91a98cd204c28bbcbc70fc245dc85891a3927223341a99560a2ef2f1c85894df0022005c4ba85cd22ee44ec4358c77810201bc63b517792ea1734a6f8ec70ab636b28a6c0c919f944d634e9796a26338ec73082571db94486245838709f2440a88ec48b070e42b627f91029877505c94c93fc978f2f1c61d869d0db62f1c19b8545204f44f4bcb4e798a8a1a7436d913b2f2d30ee5e38c3b283e214a61dc96509d61f8444385310a9e1fac7c08bc7220a25dc48996f711712f1e3f089690d2e1874911883b20a22f1c9c88964978f1f844b4861d0d2e488c41b87ab10721f2c409898912a220d42c0857b0c6214ec008801d110e06645f38955017210240558537178e1ed25f3c38500220e2400e847713171114221860f016d262627785cd076e30ea393c1990a6240f40548726930f13848f849778336528a4b6ce7917cd256692189969273066c0cc886e91e30324bd648bf833614cc4474427913e264c2138974911f050489048598e561efc7a2482186aa1b1e34b861d0d8d1f8642c88bf1042262c64987e090b306d4410898b0fc2150434e97971042262c8dd87e090431f84856885911e225644108719127222fcb1e9027111d24e63f0891912722084392881d215a) (q (ReplayFast.packedGroup 6 0x46ec4b486310c3a24d42ad8c9d12a233a639c81d6993b0f442e694df1de524d649a895129be4b6a49ac887002200747978955017202ac67448a78e6a152424981b503b91cd63f085810af6426c3188735114e24d427584930dbe426c44f968f0fee1c440c987e10e6a16042bd8631036a007400b80df019258944c2829d2ec60a844818c7f815203aa49ac7350b0215ec36f909b0c621a8c2498935132e4cbc44f86b9237221ac32a8089132524d63f088a78c3a3b7a39ac3750b0215ec84d8631092606d400e801701be0a7236fc15f114e252439a86df09261f843708941117f187422b48a78dbe1b7439ac15f125e1b7c24987e10e6a2504921845706ae184cb0d89488e6b24bc0de86db12911b7e249815f0dbe25040da87e1003a005c06f80c90e6a3cbc49994df0b9a348239ac011003a02e46858c7e8dbf1b7c2498549036a077445346df892606d40af87e1003a005c36f8103117e24cca6f84ef0b9a24d406f80c924ca1cd467e493582be1b7c081849312822fbc44148bf82be220c36f81030926057c3f08193117e3cbcb9c8934917f124c36f810302be2fbc4a046df82be124c3f086df128213ac441968f0fd63e043e2885721b6184c8e38948914f124c0da87e1003a005c422c0df0192340236fc15f0dbe220a39ac1d5109d1b7e00e8021092606d40d3815f070a505c49e85410fc20e24245857b265e1b7c6e1884f117e2522249c8a702be32744278883108a25048dc893d0226004401081330fc21cd464989490b0215ec318861d092634ca64ec9190e69229e39a89190e6a052c422854702be250427e943d0cfa1f840af89490c3a16042bd863109fa4cbc49781d1070a2f1c4538883282e55cc49e890b0a6a0474b964bc7829607440e348a7914e24cca6f8dca8f931f2441b858e914f45ec7818d0b1939211639a815f0fc213ac42288a72812052c0e788830a62426c4a481cb01865aec2a748d78a0e235a453c7e1114e057c48c8329109e24cc441903d0fde1eac0088017055e0204119806f0b8e13a24b8c2f105e612b2453c919114d22ee0889474914f057c45388ba918b044c8e748bb909e22ec4b7893c917713ac4b891ce914f057c42788a7127a25c40af893d1e16197c485801100420c8c09987f110261fac812815f2136252432a87e10b0215ec45d85290d7a17d4318861d0c761a146ab48bb82be426c4a485470fc20e24245852b0d2248c2453c655070a13dc82b84ab110611e449a48458e6a13ac0af8385070e24644978845109e0c7c45388bb00ca23142a787ef178e19546b1893d09ee100425585c72af1358e48c815f125e213c275831f118a153c3f7871d0fda3fec4419093027a220c42785492dbe06444474bc789d6057c18f88c50a9e1fbc3dd8547070e34e4925866f02ae3ecc49e91331105231629888829177220c18f84eb070a14c43f491510fde040c08987bb0e3a24f47f284f72b3e492a453c92f109e24cc2e6831f11064dbc3f787bb09d61a348098673022225240ab95991215211639a891902be1f844978845283e2522422c8830fd21fdc3c987ef0f761fb47a884eb0ce6211449e90ef1216229c34685c728ba459446d48a7914e195444187e90fda13ac3f787bb108a24f47a890ef12161fc440983170d0a22ec46d82a521b922ee0fd82ab2b8a0c140ba9442914f220c3f484eb0fde1eec422893d0fd640943e2900d0206201c2c78932908b19cc1c284f90952414c48586552a351cd66b188c90fc2229c4628845178e22eca6f85cd10de40f43f58dcd0f8a40940ed858f0e692f1e4628845114e1f842c0815f116a0044010857b1fc62334318861d10de25bc5e348c5914e1f846b188c902be22d44628fe3119a187433984eb10de14c42a787ef0fe21eec409868700ce18ea453c8a710dd23162e688e91175229e6b188c909d614c42a787ed1ea2057c45a88a71aee211400880210b9a22ec4b788c5026643bcbae88af0caa54526bbc8451ac6232427585310a9e1fbc3f68f5102be22d46bb884b12de22ec8388317078135de0108011108a231409990ef2eba44bc4578655062e420a453cd770fc2358c46484eb0a62153c3f888130fd640943e288a7119a1b8c339861d127222ec47490210c7e0c5cbaa48a782be22d484d88b91af6057c45a909b1172358c46484eb0a62153c3fb879328ba229c79c81911fde448445790bd118935de6bb8d6303b135ee18d8fef115d35de3f08d631192160427585310a9e1fc440987eb204a1f140af88b5003a15ec00b80df03ba426c46686310ce6187449c88bb27ea0a6c2e388a7054e18fa6b1c7e10b0215ec6b188cd1aee18c41864d779ac623343f085810af618c430e8edf0ab63b2a6b1c15f237622d25e3cbc71189124e2498d7a9a17220c055893498ef18746b64c378a5e12c425d854f24e241a25e3c133022635ea4c4d76b25a525c608988829273187491948bf822618746bd48bd892a358242fc2a7196d215e298819301924c4cb42979a88f3040c7a341bb86b206ea0afc4790fc2057c42b885f0fd64e4242fd025084e426c44f48578fc211e40af84eb033214c42a787eb0fda40947fd842710ae22f483e88bd0a620e1444781ad10be040c84d84ad0cd2249a45ed09b10d5223e29890d890bf426c4c9485788f2426c3f0815f0a6213ac2a787eb204a) (ReplayFast.packedGroup 6 0x4bea3e0d5af1ac50d4635483508f3732846f08e2504b232ea396c0ab0e5a1f0491f92b08c03165496c879b0c01453e298914f1e154bfe09a8f0305fd42a632f90a521521272811c4cf20454be63048448a5d30cccb9f52e382ae46fa7ddd3fd1f76546296dcf4b21ad4b662ca803307254b5e5ce80c915914b2e22f847aa5870b3c09c52bb84b22fca951c56d27814a0604382591f39417e0af905f0c61499629896b50351498e97781348d4f318c62c833918b91a9635286a7206e4b5a92cd68d20e1495674c94c512d936669d98d98a47307b414b52338012496290cc199257137966f482d31bc94846b6e8448a3ff1cb495851fd823a04444fb51f1801648628e7d1cf12d9477e4038a52a3bb040c81c51cf82ee0b6a8d6c5a11e7b0ca479e51a38c7239828bbc2ab28a5457e08b8a64a2af0ca4a2b514d8b461684829514782ae0c52808c0f7202144ce18e92faa20b14c4882512b8a62153288ed41f03c142ee0ed8db4a15f0b4c6b34faba6763a02677c5ab25b130e615983149867123cb8a4c2d88e6104c677918695ff04d457f4bd3985a30ca176cbf921760b3c8578bd3223a44cc0f9873d0e920bb47d58f950b6e30e285dd0bb17fa42bc8958c0d0b660b3c5e9911d226607cc39e87491f2a2fe2899d0af17e5447688e90af85da308c89990af05da0a8431a8c08a26742bc17690bb17fa13342679132a26b306c6078685184944ce2e28f92a2570bb460f910f8c6a308a606c1ed091a122c6064f9383da123424585e70b56162a606c5e7221d0bb685d8bfd05262fe41768bd3059e2fcc5e6805704be4e840f942eda1b20be417690bb17fa07b42f6912b059e0a4c6068c2517ae306c5e68bf901ea466c7c981e8a257123424585bb0b4a162a88ec25f17e5436626784d1062542ee88e831704aa0b3c85d830517e64e2439e8755185236ec35a8c1ea1774364179911d184a42ec3428c1aa23b0c946074bd3806200bc5e950d9864a42f626784d1062142ee857821b180142be11080e7176d159e1698566a15b122424795f4a13b0104aff50938e8a1e7c7d3508385c63a12833c5bb08dd3b8e1eb8ee2a0ab014c10650438ab6120281dc35716a140c601e8f02826f05d409b50278912123cad44ddd97ae05845db4cb589865282654ce5b196e09747114ca19942097c13182551bb932866508ca904a632d2650c25704c23282810c20905fd3f8e4bf8b8a985b10946164fbf89fe01fc80b44638a861334231852a9d333a649508d3705be35927ded65109013e762ee93b11f3a08f27d1c6791f7d3c0e07d813298ff0a9c63f4ef587ae0e52779c1752e9e486a25cc35709713bb635490a29dc700b4b514ea38b3a5b025f3c03917cd231627088c49cf301cca1b4dd380725dca6e6c4e72ec1347e27a96e4930f14bc4c34d0b891e347a67fc59d19fd310e0328c428d571aac6854dcb82b259fa04cc51f0131027604e951e9b93457c0af4dc383de59d26dcc3252795365627790ba9b270ca47514d7bae6a3e8a6bbc38124c5358e27291ac99bf139466f47c3854e1f0a699c53b29cd348602696589a3f1344a1a4d0b8cf2571a680c67f062933fe01c839699fb1b0c84e91d499f708b40be822e99f30aa48218369096640a2679d4c3062533c64f08113149d33a63559146993b00ec7ec4be78b3a4b2c0fb4bcb8afe15bc167866c938f07b4005801d012e10124c2c1af01522c3a4acc22b045a01f42e949358b2e4e02478c20128d2536245fcd95117e18d431b8dc8917f364c3198d90908b055ca6a47758eea0c823f0c3d1079d1d6e29890308e6b419426d905a8dbf0aacad145bf8c5e5cba2b5c62f02960374b9781cd09ae477a08dc535014e046c0d5449383f60ccc115430da32221ea0afc6df02be426c2b584930fc20c344b2956908ad0c3636f815f0ad6124c0da8735002e007406f87e1019233ec23e847f08420f4406482a9070a33e4a99861308ae5a14678889b130a1c2438c880d10c603b431f814127be043cb51415f8ad61cd424981b50fc2007400b815f06c21b8c422415f8b0215ec318856b0e6a1f840af85bf12d1057e3f087350b0215ec318830d0dbe1cd42b586a302bd185e194837682bf265c27587e109261b7c2c0857b0c6222fcb4787eb032606d40af83890916007400b80df12b2032422b8bcb19b6340430b852b081e1d6c679829d06865c2a45fc89b117e227a2b5c7350fc216042bd89350c6215ac4788887113e1b844e348f18dbe124c0da87e1003a005c478932f12d2187406f80c919fd23c60088021237204cc478916f20cd23c64b4885312ba18740898d328ad7124c3f0856b037a227a2b5c4930b0215ec3188549036a1f84008801d002e037c64e8be7017233a4478856a99d318741ab8db8993b537c8a685cd037a25d249ac7351869229e26486d68e6b1b7c2498735114e24d47f181b50db6226c0ed89859fde448448f882b131d24d62c0857b0c6224d4453873509261f8464e861d132e227c674855b130a124c0da87e1003a005ca6f89750b9a037c0648d2099d31f842498735114e24d42c0857b0c62327430e81b519d2537c4ba85cd092606d43f0801d002e037c68f4c9d836a06f44cb889f19fa156c64e8ce912e933f667e89859e5e3c544c24cfda9be4b6c4ba4935914e1cd436f8493036a1f842c0857b12ca))) (q (ReplayFast.packedGroup 6 0x40943dd8d59064619cc1578db9062619fcaf286910a5248c40e680dd16dd356681e87ef170e35542768531165204446abc31d202651fc8a84d5582ae1a8c48c81a1203a4014adf834b059235541b983130cfe3c6480f86bd0b5e46b26aac6a320da4d443364b878a922e1c558915b16522eae1918ba9855e07641bb4b87a13645bc5c38ba595ae456c5a84b878d4604d45c38aa3065204445ccc31d1aa52e1e81e87eb204a1f147c0814123e60014061891b06520abc1858295058e0b241a190d91b26431c59e858f16912dae307938923c20ab41208b459ef60a0a565c3751a85215e4f58acb0a9243844fb854903b626ec5878a172a66184c3178856961f0d5c6d34acb93d614c43938acb219e4ddc06185512d76283a565c5310a9215444dd81930fda3fec56581d91b160ab4ab589cc95970a840ec861694eb10f41454a09ae0a39824c2d6f9163925ee0c896de91c704445514857934e26ec42b8a0e8e4f426c50b437b8e4e2e1c4c28b6b11c62eac1bd8ba92d6e47b2393cb9915961c9c0e78a0914ea0dec5d4903d0fd640944c28b6b02ae238c5d586970ce61b0c3098427174a03744bcd2e528dd1c9e5cc8acb0e4e28240a5897b12f25efa393c98516d60dec5d48a75220a2d14191949d0e4e2c3a5ccc37b1752238c5d5898516d6452c53a4985973226146ab8b86930b2e646aa837b175213ac53a960f0fda3fecb5b8b9903263564504832b130935661bd8ba9028200148b78b449aaf43ac6aad01d15952616a4e898497332e645c38d57168a0c6c6aa4d57a1d640145654d5597322e1c8758acb06f62ea453a87e90fee1e4cb7c945d161d2e661bd8ba92d6e15443f7832914ea46445a28b991412076409a8111063a433c6ac90131aaa4b041ba8d570c6e35025ccc8e3175619cc1bd8ba909d65adc2a887ef0f761fb47fd8a7528122b2c0c996110b8e173402a807f1731238e4718acb20f2426c5c348e3ad520dec5d488e316d6055c53a91052b322d12471c37b1752238c50494092d6e2e1c7f78b4506f62ea46cec31b2d25238e84d815b03420decb7046838d52408a0eac1d5055a536a287c0c9028214fc278806f076e485c341850e8a171434285437b86f62b2c6ce8b870dc25ad4504968f17565a8c5cc86730f9e0c5c47156a3ad6a28241bd8acb1b3a2e1c37081412d1e2eac8a18a75174a064cbba8a3286f75a8cb5a8a09063e0c745c38b450dc20deab51d68f175619ccb5a8a090f9e2e6427d97452d455ad6b478bab265e5a8eb518b86ad1f426c34e86db170e43ac89e8acaa04706842a386d320463cc23f9c2a90fe543ae53a8d9d175241e45d5914b16d60d5c875968ea0f35aa46ce907917515aa6a0f8a089b3b3674b54507989e6050483c8b6b055229d4416968ead475a8c5658d9d85523672b51d6b51412055c18f82a928aa2dac90e96f926ee030c1be8ba52f7a51726cec8311412367415496a29b3b5ad45658357065a46446ce8b44ad6b0cb44bc897b245d5a8e5b596a306aa5aa68a28baaad470da43c49025228a50545d5568fa3222d12b46ced11be20994666450b8a16499aacdc4ef0b9a566ab3fc4ef0b9a59d6acd87c8acb301949f944b58a7a1a5c29b8427081212d2b26c4fd03a2052c0c346298c5233fab22c01f001e05dc098563da82e47f621e9224a2bf47f48af899eac4b32146b0825d1a7d585666a8edd04ba38eab07d6b70a9d57f62769150abeb37dc72f825f19a542be72f82531c713a1e8578e869cef131c26485c49ca339dc72855f38d460d3aae3ce612a2b545471d55c59afe36141298d8aa9f338eca7c8e60ab5f0e1c1c4846702bd3ea67228cc104c63a5a161c2c31f5156960488fd50bde1aeaad1c091049d567e35182c50cc65b64329558f807256062ce8e84aaf3379c71482531c8955a68f8801900164bbc25684f707d532866508b28aa57003c00f813328d9549e0c981412f3a5d2a9e4c01b2791547e72f8cd304aa38e2a8dce451a860b4c71e551584aa3352a88cc0317fe09545e04ca999525444a8a8255199d545671a951184c6095c658550d891214aaa73c5870cf2008c1658652a6332b9c5748a2f15b6452c5434f4b801e007c09c417b823a43bc7a5931882e305ecb5581709e9b047429a8f4d21dd538e18e8d9aa9b3047408889ea880b034420254a987824bc2a50c4f91bb1526e0a7830b29aa0c4c07d9284a8eb0d646d35469871a10aa6c3ce051b0d32865518b510ff62d3a0e2c03b2bf607123cdcca10f35512e06e815e99fb187467e4dd9a34a37627e4cf6f27f657f26ecd7ab20a532be07f81a6994708ac64e8fc88f371e6c65182651bb1328e651825b195d3f2611595fb052937969fb822a9aa3003407f8fc89a7735446f28d3aa86b05d4115540b815206a29fdc019001a02da9fbc175007a04c28cbc56f0ae2465c12753f58b5e3dba9f4c0a92ced39b618e811109e639b29f0c2a101ca31f2956d1f127da4ab29efc62b0cf6416a453c8a70ac1237e46f8f06a6734ce4783535580324d529e5c52925894f060698f42a767366c6bf82dd1a514e263519640a6eb149c0d18fb108914d0e1579468a64b0534b22531b8c1e5942989c60f230d1c1606786e70e094b6633984eb21a648fe28390a0866b0cd499281849c4b14c4ab58f4f2ec937863dd87ab0e3a0f6c3434cbb897a) (q (ReplayFast.packedGroup 6 0x13b478387eb0fde40943d58697084e29ec20980dd1e7649bc8668a6c8c8f2a0c51484b1a7e21fac15c84b309624672013c00506f6009c423875b283e191c298876b23da4e3c58e476b833214c430791ed0aa25a4c3f6831b1ff62d440d782ab03f61daa323c647271e01a2323d41f0c1e052c2988549172a1a5c3f487eb204a1b8c9188b8d01ba3cec0e68b7f0a52191cb865079848a529a836d2cd01a2072a80ac40724a533e605482a32b2d1d6e0028027108e507c67c4731833214c41a9873106d240540d780e30eb540563928ffb1f021fb480a4cf9833214c465091ed19f22b5a650cabd22962e52423c0272ed200140138847170f073c0a5832b12ef072cb9a80dd02be5c02423c5310a920dec42387e90fda3fec9c78b1d055a25dc1bd498b829e59745c349778c1e066482681af0206027c14588071f2e4c6a423c32b033214c434b914b09d619cc3f487eb0fda1fbc8128ffb0f76488c918861315a24e3cb148a93158a0ab42e6961115462e1c4234027800a32848369105207a1fdc3c9802712ee055c4c59599166925de0138005194241b481e87f70f261fac7c0910503320dec4c58b35157a25dc5c684130c5e51ccacc4027a0da40f43fb87930fd640940028ca10a9241e488686e322a2009c192831f1d3545465ca91118d2e48c4b648b8ca21b2b5c55e83552ae9009e29891ed004d43ae56b96eb157941e681e87eb1f02452c8238b94a0db328400281990a6215244fb8add2476153c3fb87931fde055ca2b831721293fbe4fb89bb19f30d4c67c4ca186f632840024fe982ae455a650d09b0a6215247f4903d0fda1fbc7fd87bb0f56372c65080271326264458e8323293a07640ab8d690c1e3fbc32a86bd0a52073406b95011f22542401d80809fdf26444c98d952a122e82650c5311fd240f43f68ffb1b961fbc3dd87eb204a441419b85490d2e452c65082af1fde0c8c1b0906d00020dda836c32302ae13b4307830b2a023e4418982bf007619bc0998db9298d3fbe572922324620ab4309925d16913286650832303b252745494fe9942e1a5c8a589bb271e1fa44e687eb055a409491192310c2649745074dcb833255aa6accdcb10312b7629889f723da285a4e4c3731b4d193e1ba8e52819b183ca5b402796a2441450b400586f600140668a59004e13ac15c87f70f262994154814f1126225c44888c31495009e00280cd06f629640a784eb05721fac3f787f11f021f143dd8813004e455c5414027a81228a433990db14f6009c5b5864f054e28ea013c5c70b9a009c536464f8c82272434340cd800a0dec066864f15ba2d6c0a7893d127614c415485510fda1fdc7fd87931ab22ac47128af3065a230c5948d8f8616540415f807900e65e2a6accb5b03260d5c67c464f8c9e2b76a0f8b768c9f24f449d85310aa21fac3e290250c9e2ac4b52969101ba2d942c78b6e8c9f14c42a887ef0f761fb47fd819309d619cc195814f127a24ec157830b062619fc3278f1915ba36e41bb86bd170e455457982031a57328c9b34add9652531456e9610970f36e40fd950102ea0c1256ec8070b9a2d9208cc14b1fd22b72066c005023203345c3837b26ee057c0d085490d464f44196941f283a0c2c37184cf0cfe193c16393e71e324b8c20a86b700f2162c7bd85a104612e1e2988abd232236745514b15854e5cea584c079045525ee2fa86de91870c6c1b648c18caa4e22066c119000a0dec8c8941f0a921b8cbb1832d01992256024953091231a8c15e8d01068e0934b2f4857816a3eba32cc1dd1b690466002837b0656196480094091546502446088c306c214c484d8b6b15ae2a4c05482a724ca5cec3f4811902121fac3f687f7204a3fec38881af01de14540cb80512e92481232cc32b21362dac80080cd832614c43f487ed1ff60334ab58b1c819b1fa43f888130fee1c443f787bb0fda3fec3f587c51f0213ac29880cd15ca436c05482a718fe2d248e280ef0186104c08180651e76493c59e81078b9a40fa066c673032658442e3956b21b6173458a8b09004f11c47df40058a920dec0028a59004e43844d38a65145241dc54195330c26115cae04027934e225c84d86a3150619cc01381a1200a0d2c1a68a4b058e0b2418e87cf0197364c5364027a1362a0c33989a71126225c44a88910a9228a48b78b6b149628ec18e908514da009c53d84712ce207641538d8e804f0c740a084ed0c3a4b6415c86550cba19643f587ef19d23cb481295c90e3a3c6491180cd01964bec2d98695020d001642b8b87004e0014594897b16b61fa43fb87930fde1eec18f893d127613b42a496e10a5234aca7995b29a572ddc7ae8bef8caa4eea4bdcb5b0fd21fac7c08ab1222205040c98b770d3a28ccadc4005970e009c3f487ed1ff6215c2988549022200145f781ad027a25ec5584ba592f606b2013cb870a9243845c3854906f6076c01395bd11c754cc81a85ed2b7e1a8c9ef862f02be597a013c549170e076c42b813506be40f43f58f8111c61b04a998027154605040c9862f14662d22471c35f0a921b8c4718ba486bf2cd48ad8abc804f40f43f7871d0fda3fec276853102220c6469581a902ce454488681ad06be009c09f8143118623040cb8e9e91c744444718d349aab02a40004b8790ae13b41bd909b170e055c6aa893b127a2ddc81e87eb0fde) (ReplayFast.packedGroup 6 0x40149f38135166a123c8af802317aa0e7498a4897819646ec5ca854113ee113430e80cd16fe13ec8bd847703ae055c80281a1026a2cd48af8d6d17b6463c7b04893863a56823b5c7190e3640947fd83cfa1ee48c21afc15d019627dc5c981e1203a46441af415d81962d6c1e780cb16b606644fb9145172a19cca2f8697157a05741bd85370e4e2e340ab867301ba07342938f3316fe1f3c18b831309ae11bc30986c32f3220d20aec0cb172a032c4fb867328be2af40ab895d12b6057418b831d166a35a418984c9099e135c33f850316fe03345c680dd1ecd140e78c81570a8245ec23b8b0122aa162c20a852b088607041ce8d5882bb032c4fb867328be2af43e78b7f09f611dc0ae87d31719057606589f70ce61f3c5bf853d09e6109c41a883710723fec3dd871d0e1e1a342e3815d22ca0aac09a8b3522be058c4768d4482bb01a40548dcb054e06a4077850300ca057490487b0879f032c4fb8b93207a1fac81283cf172a444465043cf81962e4c00289f7207a1fb47fd864700d2441459a895d12b653ca0ead19113b903363e487ab09e601bc8f140cb83aa032c066876b14510336065814f065607549978a81019a0dec29783cf21362a0c275854f0fe2204c3f687b70fd61f147c08893112e436c53d915114760a9cb58898dac5a540c0618cc2879f075452c81d501964cbc54080cd06f614bc275854f0fd6409484d83ce861f19e418741d5931a032c0ea9409019a0dec3518e870fd21fb47fd87b720362a4c79b81912561454615691aca03714dcab585132a053a1e066898d06f6263e891901b0fd926360658e8701964cbc0ea814f065626344c780cd0dde0dd48a891ada3c209046798b45968a3cb28a8c37b015602f442f8b1aa2574c1c1415051829a06325c3d051224507560ea8b8701950756066837b03aa032c895932f2e262dd2895c0cd06f60754065912b265e5c4c56a512ba25607540668a4b06f544ae84d80cd06f6032c0ea912b174202ac9978bb515ae59b49ca512ba65e426c5da97a5225531e6004974e987f483c38547378e6e1c3c0744a4ba7e230fa065c7a501951c9e2048c7883ab064c0cc8ab081970754351910103420d341a587271502269c80282c70592292c84d8a830ce60c7444b908501951c9e0ea91510e4e2854066837b0a6e44043f487ed0fee1fc43db871110265be44e682a70bfe58b4a818c7f26f6184c20380c328de283a8a8d151207a1fdc38891ad22014816a37847ca35b0754b7c8361203a433c0009157818631fa8a8c0cd06f6075488080ab200a04d45a7811126ee5be423e80bd191144060ec94b2a19b1494293834a9aaf0ca499e4ce38a4a1ae20ead23b019a0dec0ea852f220229644f5903d0fde338c59494d91aad338e88081d514b227ac84d8b770ce640f43f888130fee1c443f687b7127a24ec066837b0a5e2eac0ab8ce315e635a419190cc99c70dec05585ff2a0658b463f928919c6101c30980c328de2dba880c0cd06f60754297923b2202426c54186970ff619cc51491230fd640943618613246229ec886c2af24b944060cc97a5261d191e0cc958283ab2dd45408199019a0dec29b8a1503aa2d3c088831d2562412c394806528fa404a0eac1d521362ed43238157019a35a4191898f131a433667995012a125d447c84b9f8a4a149c79b40cd8f4a2e7c0668e87865652c2066c0cd084200145ba86a3173e2a045b58b1b01520a9c19586ef06ea300c6008cb71e0a1e1c6514b9f884200145cf8a811d0e04d45a791b714292e7e84d81d9019a10840028b7503422ed450a898f0ce61a8c1a6834b057a0b1c1648b4f063a1f3c6c98b9e9d0f108400280cd22de2dd25ccd3b70f910dfe0d4910101dd03363d280cd0842001458d81d517320dfc195898f131a5c04a3a8ad497330a9c1bf81cf15aa0d64327c64f1d7107560ea837fa1362ed20eaca151636191c15381d5055e362a0eacb1b054e07541b9836f1cc1075658d82a7150202a44c7898d055e391465b831d27f6328c5a787870402067c97140cd819a0754066832b08420014066949d06fe2cf6a0f8bb486ff073c56a8673233e4fc43fa84b3103a030c06482ad175e3cec5cf85cd29a2262c5a740cd819a0dfa323ca15291e2b521bfc64706fe0c8c58ec6e12679211e1ac8eb88c8f0dfc191933d293a0dfc2108005064635a4307898f2a560dd432393452a12486ca8046479ad2183c4c795091ad2183c4c7832303f6531c7c882fd0cce02d405982bf045a35ec2bb8f1c879f51e4541437f826a10840028647079e211c370837e908f28548db8a80879f191c09a83370842001442381b503b215043708f2f0c1e1afc35d8dc90a42149434f866d0ada15d49ad85af0892110cb6280b50166155c2398f8b106600541e784dd06124cf2423c847163a04446b3837317312c7650a81d31375211e54081d314511d6e74d8d671d0e0b847c58ee08c8f10840028b4f16a22774a478aa303a645ec59e86730f9e0c5ca4e400586f60014013875b283e191a3adc75b14ca269c323867d0a8a15240f082a91e0e1fac3fb87f11f021c4440990471452055cbb6902f0396184c2918527018618f407596270bea027c536844708920f841f684dc8eb7426c323c64715065a7453246478c8e1d6c4d3876b8656052c0e7889711265bfa3adc6471506)))) (q (q (ReplayFast.packedGroup 6 0x136c90e45b5aa0e1ca21b5c4350a550c66317815f206d034e18c8870805f00bc2da86cb01a60aa47f59191283a0cb4337830b058e0dac42e8aa30636230c3c4878b0f1a40947fd87bb210e2b1403f8807020604e487b804b2462545c568436b865a0c2c1639735283a19bc26b9191283e0aa427e836b06362d4448d8357037a2d24a0390410206184ca98964b28365a2a43ad4c316890dae0c9832d05520dac3c5878d1ff61eec843889306ae21d2449c4fd174201fc40392b102720dec025847707f90dae461903b06d51b2e2da80d3005e0aa43658892912f575c6c54893865a2174be0893b127a48bc558485d865a507c56b8991132648ba365d41f03260aa4365837b0a6e02ac42d8b7706ae565a42dc19306a6565a365c19305521b2c5bb8357037a2dbc3e1d04111ce503a365c19305520d4cbe0940f06d255845d880c30f1e5bd479d88130c2657b45d04699aa4a08d22dac0d3005e00142da80ab05521a643f496af0fee030c3c988c30d96433c8c88aa28d9714dc05587e90fda3fec47582a90fee1c4499a80650f26230c0a78ab116523894a808af28d330aa429b8ad50d322dd49bb90cf175e030c2048f170f861c3c58d878f2b96230c5a7469985525f0459e465d91fe12022dac02f019606d40ee941f2b790016069802f01960014154941f176a1b8cbe08b750b6a2b540a581a1039a030c06e8baf0c3a57243c48709101a230c63f863d169e25ec58d45b5819606d414dc3572225034e32e802f0196034c55e895d12b65e02069c0cb005e16d45ca865d0d320dec29b80d316b6064c27e86cb171a0a6c23a885b1e6a4a4c06184070a4e1f0c449485b88ea032c4ae895b0c4e216a14dc14f015613f44ae895b16fe173442e941d065a0a6c33f830b0186035406d82c7004601e40c58f7702060a8499190c8853714dc14d8069299a423cab5485d8a6e1a8c2a0895d12b6184c316941d065a133c44b852b10ba036c1488faf00f23dda42ed41d09ae21742344897880e149c06c88939e720df242ed41d09ae18b4313845b029e1a8c27e8541283a0cb473c84cf0cf214ac2c58faf040a01e4118818d0ab64722365ca8b2f621ade03281032a611a660698b5b0d4613f44ae895b029e1a645c684730d960e6c42e86b723ad217606d895d12b618b4148832d1eee0c2c03c82c724590e6e20996290c4e18b4a9b858b1e320e6a42dd41d1f7e19e467546cb9ece1ade26b941c8d33187406496850e1231fc1be82ab048247843078b4481a7064c339919d27e249d43fa87a70e4a20345c680d3018611ccb218f3b0c262dfc2e6916b22e519760658b93000a16d45ca84eb261e1fdc388802f0cba052c34c8b5b03425be40e6869ba2ae01a234ccb9309d64c3c3f59025084214c40cc87270d2e2e3491180dd0c2625e232ec0cb17260014275930f0fda3fecba98abc8b6b507c017435f8c265bd20ead12d035105760eb8cf481a74ac41bd40a583421a8c9e889190db6408c77686090d6d00be01780d3014a05744f591bb142e07544dd9005219e277406182a911861e243e2902526ee1b2c50741d5a376285c1af831b03a90d7e1ab885b10ba46444ee8f1b2b9e1e24259977724ae51342da8613141e030cb7a837a82bb45148588a16814b034c01780a502ba0c7c15490cf01865be41be945d01521e3c38780ea82bb0294069802f019646ec0eb82a90cba45ec1bd91bb063e05741af8831026a46dc551465d85520c7c32e867310621f3c562465d95ae1eb45d0435fab9640cc1be81910211057629b831f15ae064c084837d2b962d44088904882135614a2e40a581a600bc052815719260aa4279831f02122ddc33987cf16ca05741bd8537077e2dbc30e840906be036409a8b2906fa53641558d251a9a156c6a243bf81ba4b94799435f8c3a43a420485c701b245941be415d927a24ec23b815d026a2ca4a6c8d5c8213324c18f96eb112642544c8899306f61e3438e8109174211dc0ae813516a204446ae415d88ee13ec0ab85411ad20c946098313231e135c2814109863e1f3c25f9098814b034c01780cb063e45140528ab120322dda052cff321d500be06580d302ba00bc0528a150fd21fb43fb8ffb0f260784154901d118626ec4ee81932b06572c4e640a581a6057429b831f2d26034c01780cb02ba0784154901d15aa20c497e8bb52a822eba017c0cb02ba14dc91d835f10ba216c50a89eb0fd2066456e87eb0fda1fbc7f7869d0cfa1ebc3e28ffb0f76055c30985bf209a06bc507802f014a5664a2b8c3720d234cc4ee83170d160efc1de86990d36197408491c086bf032c069815d06be055c0f080ab05520c7c4498b751e4a4ce2449c1992a8d0d7e069815d0a6e0aa418f969316ea42d456a415d82ba034c0028a1506f6032c1af8bb50dc65d8c58d82a51062438456a435f82ba034c0028a1506f648ec06581e10552407456a8141105a238c5a7415d800a034c50a8b752dd62ed434e831f1fe62b54065815703c20aa40e58a152bae566409a8b4f0222349206cd62d288a540a069c0cb13ee05741af91bb172a19cc44987cf16fe13ec069837b015603645c693e5078611d40eb90cf200a3b9409a8b3522be322206cc0cb0a6e27dc20492fd157a433c06187c32df20df2069c4fb019625744ad8897171a11cc209917b1e760f0c0eb80d301b2) (q (ReplayFast.packedGroup 6 0x1844ec9293055202ac36889e12f823cfc4e9937713b51b4636d86d119cd0b9e3e5906881a7018418d84f521c61cb44fe4061a37213d4244854106c201848bd8f2f08ee43947f390570732075c8c291f12c16198435a844325ba1054830858b078a16f41fd406189ea0d8403081d71fde557c069831b063e485c173966a81a713d41b0806103ae557c7f780d310022d8c3d687cf0ce62a9a5b1ca9d1e4e2d02400c4f506c201840eb955f1f0a46e424485411a8a414c82c955b25ee4bc4218843d23e248cc92d960b01f2494c06f867f163234cc10b8fce81a7034c97242e7837a276a069d215237a438c502406199260b9c18f806101a6438c1d2cb23216e2d02069c4f501a60b9c0ab91b9074a195482c955b0d724bc4b0584519a0245521d2d75909e60c7c5d840d385ce044403084f3063e055c64991b909ea12242a08d4520a64164aad92f7074a496cb05819d23822004154909501a643cc3c4878b097a1f148128ffb035243dc0708451216e48c45b1445196ce2e74228907ca383104c7929252900301bc400855b18cd3516bac84f3063e19545d8d24b25b501860ab91b909ea12242a081a10d46433c35593e727a2470420a86650b16351433f85bd058e1374030978b1e124634117828d06990b9e0ab8c93237212242a082e7062e0c6cb35884905525f0418589d32382193418981a10cca19fc5d842e799260b9c87192d9aba22792173c157237213d4244854103421a8c86786ab27ce4f448e084150caa19942c58d450cfe0acc16384dd00c25e2cb7c963702064b64173954f14294b964d789db037a278296dc2a910594b6687189d6a53b25fc85b89e6a52713d496e80b923e2543a779c03b1de536360238d8ca5131ab4aac52718ada4a726fec25b1bf93bd62c88ef4914f1b6c45351d1805647426e6c5351b9929960658a64994313e46504dc5808e371204cc51901310f6e27783daa4df0084b535269ab7e5c42916d5bf2459420626a9080a4cb0cacb80523bab5e521290ec2a92f11313608b9726988f23fc23d4b19988e31340728b18a42f0c6c18f89ae9b7f4f746df5215a1c626d2907cf052ac9482618f836d0f161e347fd87bb142a329c69c436786ae19cca2d95db06ce040c3c6957f2a3147de33f9268a3c755b43c551c993de0d4c4df4f2789e6064ca6583570caa5c7479351c189ea150424492f125ee33a4aad81a302a63512786c14f1e1946f61ab831b2f8a3c6cae781030f1a12cca8c87bb2c0d438e27a90e29a83350476b51b7a29a53728d6c7bb2026329c344516b86c21cb47f151578556522a889d451289e444631c8ed6a213469461d50eb8cd25a6a85ac6db244a19a4b41843b27f9428e35184890a8219a4ad8876527f942668308bd48cd719acaad508fa29a174a820cf2f08ee410282ed2dd2c7a4fec098505b8d4656fc824c4890a823cbc1cc804f08ee461478296caa0833f9cb069184a06344ec27a884b02ae03741df94591e4240c4bd392f71f161994330858b0c4e5afc26b8314a07703749c28157077e5734818812f0ab6055281bc67d0b7d40c627a86692b9a3f4409781270aea3df4816c52925c53a761ab8e9c8f23507426b86a320460aa405584f50e1e3c5c07780c300ca39e4a98812b24591cb60558537212a1e2c3c88ffb0e5a48540d45023824a591a79fc61d284a3cfa810c6391b150756810837d015e0754a2e5021a3c23ce415992f1032240b280dc1032b993fbe0eb9088960319a49fe95cd025e1b6cb41815d07d525ee351897b1601114628284509f7f04ac0a78fbf20d9216642c92b09f7f052c092817729a93c962a1867f2c2d3bb696e918d05093b96ba690589d0f0aa4ac846238d3a1b5427c8f7d0c46198435c46a58d4a428a6b6c669298d2beeb49831715f51cd60f089890e6a0a4cb994d4d9e2656c26a2cd01031f3d7c0c7858a9a83156c7634d33aa324bdc97880f7062131166228faf218d33e68b3964103de455267ad6850e49330eb898026994304acb1b460da94e1834bd54c898632416a61bc3551b4d2f560d08bd498273f7c7ac4bdba0ba0c625ead3d1237d2ec67af91f6975f049409580d0974349c42a849eb88d2057a42bc5270482183c622885713d52d263078473188a0e6c8c38c2d016a02cc8de8b48971b13f40a581d1064e40bc9c2973501ba057cb564b6f83e2099a5b6c2ab064a540418590311a812d96193922e96a3183c4764b4f8a524eea540ca8105fd2d263339020967b02ac59e4b0384ca325a310c5230399187e9bc861f0c422c0a59ed2db03512ca621a80bc9603463c7894af383260d5c5414add813e5cf2382c103281506562898515032e06549b4870495af31fc30e95c90e112b460a58312958b33cc8a94ab1ae2e2a7a551c36121c12a4e1ab9406950733e41be4a81a2120bf253dc47323ad28a615593b4942f07ec1209778942b502c1be4a0f816602d483091be93d70a24224844708ee3e5a4eec1a11e6d273606e974293770a3471d499396da435c5b3499183225b824bdc15910663ebcab843a7874e110a4bcc4e32b291836306939a927b198ca08493b9d720d8c74d491b82524ba2475c6db11d523b6239918691d73cc414886ca91cf16a41ff48e3854a362a449cf41259a057c20248719a5236a424a8db290bb1a7436c46d78dae181484f46cb8da6) (ReplayFast.packedGroup 6 0x10ac25488ab115e1cb454f87cd100e040c3c8872b219257bc50a47cd80c212a421585f120461adc3968a9f015622bc455867309ea2a747b584ef0f22209439586870caa3b92396c4a9115e22ac15486a3091232848248a9d1ed63114550858f8c3a18fc40687c5204a163a2f8c061063617c235bc0612046053c35591bb085612a427a84890e5a248c49387cd0f8e3c9435b804f21ca200623a858b0c4e48ea35bc06109521cb48dd87cd168e20040c9892712460aa427a8b41256a13bc35b87bb0f225074395866f2192480434346b78e521c3486486b726691f3603084a923761cb449389230d46122465087cd188a2d323e6c06109521cb48dd89270d46408c491904916824ad440082a9076e032437287cd06fa184c8ab472d855246ec27a831b11861cb43c5897f1ff6410403091bb09ea0c6c396897f19420aa4461878d0f761e247c0880121c6064c21586a3091225cc4ba8c4525ae2e740db86e5249623041be4801a37610ac03084a909ea2a9c18d916b055210ac03084a9154e230c871878b15923fec82047bd8ab6335a335d7310a4e4f422f8c32d289110ae7f5806086cf45546a6410981863562030c06102120c7c1929448831f141c0d54109831e042403095cd020613d41b3842b0be219a4a7e9052894b50541aa942a88570d9c0c7810909ea018433490530716573408184a506fa0a944d197c10352279c39585ff0f7e10aa252c367031e042427a80610cd2414c1c595cd020646e42448541094a439433595b10bea18143de831702ae35a48c793830b151ef636090b7253a0aa4848870b101e4cd4320937b00ca171c75989e88cd74394093812f091219ac18b8157231e4e0c8aa466b8a5242dc42692e2894b01841b395cd024e04bc27a866920a646e47e883eb0aea40b4ad84367831e042403095cd020612941b385f186fa0a9454997c113610d9e084818f094a018433485f106ae064c27a905306c2075c7c2843b2b621a443398f23027a0d9c18b866b2b9a040c8dc84891b5e2a4c31c87bc8be30d840eb8c3713610d9e252818f021242dc1b389b0894b01843349057031e0424ae68127025e040c8dc84a5062e17c41be82a52f82213405480d102ae0dfc189881900ca58c22f8c317024e04bc30795b10a525cd497144a58d8242dc96c884d09de173415490e901a227a42398154831f4644030410980c2573408184f50cd2414c1b084a5031e20044bf8537021247244f7904d1ff61e2cab794fd06f90426030956700c25734097880109ea19a48298f2d07d60d84252818f12fe26fc0c98867237212242a081090be20df2400c36100c212940c789bf032613d4334905303ae3e14aaf843b14263cb48e49560894b0184875886709ea19a4829838b2b9a040c8dc84a513de20044bf8537209a1cac3df903b1e8a284a400c06121d6219cae68127025e040c33491b909ea12243359057140a173487182a9062e055c3de837d01520dfc03280d1062658c4bc547bd8a8233e42de87719a8236b2252c06101a713d433490532b9a04bc244854103421a8c79680d31f4a0fac4ee84a48be335a415e897a831f42d458040d38342428a030c77109e60c7c1b080d30be2057436d818f00c213d40eb93e505521f1c3398f2724122a7c5508251015643a43de85cb23e255946478c948f8f2a9c5a38f1516991dc606985f1031e01844ec89af06c2075c9f28f1513b517c60c780d300c213d42f8831f0ee2324c5d886732dd62c9415480ab2412055c1df8b2705561ef48f8956525c232442ad8cbc8f7b13d482c94170caa0e2c69c87bd1e891dc65b08ac3063e13d45d846d19ea60d322f8c18f00c213d44ec82a90be2274c39697c1192659aa2f8c18f01a6212487291b909ea12242a081a10d4614ac0ab86ab231e162c2f8834c879f19cc3e3418f86c2063c0eb83cf0da219cc154958d24111b461b080d3031e057436d831b00c220021e7c0d300c2063c1b0815d0db60c6c27a86d10e5a46f44db418f81a601843b8818f079e275a3e3c4090c3a1dac97d84bd20d2499caec87c6879f5bac08884f3063613d4154872d212a20b43c4878b027a0efc8128ffb079e2da24ebc9d709ea0c6c39649d780c2324c4bf418f8ee2044427980d30636439403091b909ea12242a081a10d46063c561831b10011dc603084f50ee2324c18d872d25391dc603084f515861b4418d872d2df20df4867937701862b5c50346d1863645aa0c7d3d102ae463c355818f05664bc432a81d58ee23d72069c6d103aa034c18f89d70d8219cc3e78b6297631cb45a34b618ce60aa4b7c920895871b6c34141d581a60c7c36889d720325bac0ea90e31555075606989d720321b44088831f00c213d45b08ac30a6e07525b0c9d70ce6034c08884f3063e0184bd391b909ea12242a085cd210e46b441288270f1a1ca441b8f6d0e42517446190f722660df4361813d097a18d41ec944f07161814ad690530d56162c35a85bd1dad275e36880d3063e018427a836103ae42248b546d181a60c7c03084f51926275cb7586d117621cb45b04bb181a60c7c87146d180c24a4c36849d7863e200627a916a8da312242a086a3034214ac27a93772df211ec04e837d1bb24d32069c0d300c2276436889af228a27841ab853703260d8494981d715060aa405582ab19211b4606989d70b9a))) (q (q (ReplayFast.packedGroup 6 0x36223dfd0b7153106368c8818c8f230e34a23418d80c20da403680a5005e04640c6879106fa0a9418b8535283a02a418584cf0cf219fc16387bf153a01fc4038103027206a4025872b2a2e3c3c4098aa10b8e43723dfc8ab115e0f442e6858f15420e9c54f8ab1288d0e9e3518f19082611cc62283a718591e46ae58241115e22ac3a3d41d055621d48f0418da322046403680a506d206341be86f328ba2a74369c78b1ff659b450a418d86d201b405288ab115e046427e8061005e1504120818d153a053c8f08f390592148c8c785f19e260e961558b44831b0aa445588af09ca19cc2e6858f1c8e2a842fa8f391e5a215c32a953f153d0466030802f00da029408c82a92f8226c445885f08233046403680a506c2075c6df81192b9601b4052836103ae01840178369026a26bc54f81130552320469282ab0179046603680a506c2075c1b4917b0232464454e411986c201b405281d722f61a8c19b8061005e139433983690b9a04641d29641031a1954b3a43a580da02941b4837d0de60c7c460418d80c200bc03680a52c82183c32a8667185a0d7c4dc4119935e485c3e740a5831a02940e884fd02960da415497c102320e9418b91710da601fc3a343a586d202940e8818d05525f0408c814b074a5ca43a3c93312622d921d2c18d014a0744360836911fe0e9208cc2a90b1e0744b4c92cd01ba035c0af8b27126e0462369cf5516451a0e18b83adae6a1b4a0c6cfeb014b063418f8061005e044c1d6818d0d060184017811305520c7c5b682a92dd60184017836901491a0e030802f031a0c7c08996f9075b0df4a2e878b1ff628520c6c3ad00c200bc29a818d02ae1a0c1be82a52f82279442684fb077e02a44f4861d15ae030c0e68f210322067cab5872b0e1e204c077863f2c5a01942e389e708ee2012341c369031a1d1c6b48157075a018401784e505525f044f2884f109a0efc4f494ff21d20c5c3414747a162274a0c6c3692df20df4802818c8d0733cca8443ad8e8e0eb4030802f0a6a0da4341837d05465f042e681570f86135c2c789e901ba3d9ca69944713cd163e2e6858e8ea752e43c446f38ce61bca1d6d0050ce60eb418f87ce8de7421c379945c8e8f0c7c281c6730f9d0eb61b482a92f82274cb7c837d031b433c9bb80c315ae276a075d1f9075a5932036d14500d902964e989050be101b6030806d005e14d427e80a501d6140c341837d0546372c7fd878b06da0c5cb9a86d3119a053c876830b1236135c33f818d11fe01fc40393ad05ea455435c95e50ab635ba0c6c06d014a03ac2818061005e14d4341837d0546372c7fd878b06da0c5cb9a86d3029e13f448d872b10261c3c0548ac90b9a5334320863f18fe03bc4bf85f50c26030c032829d053e06347c48f6524223502369d699289648ba30dc07f2a01140e0cc8061005e14d427284fd06d2248c4938aa72f6607443c5878d0abe3fec3d592b1209a2d1c08184772abe593495a8b412b4e2d32075c3690f2225144a48b65156901b6030802f0a6a02941b4868306fa0a8c33b86cb1b963fec3c5966300c200bc29a8dcb0e56204c3df87610e1e1ca43dd80a905460da44358867137e35a40ab90ed0992133c26b866f0cfe01b450283bf0a06284ca9d897e80db219443484e50b9a5334320863f0d0e03ac0778a0d0bf217f43098657018601b453d829f142608dc30d874704cd1b2e4a185f113dd1a0e15491768cef0aa43a94627a5fe531a1afc5350c4d02968dd80a486a34facadf8f12814b02947f5836923222a9a052c6a300c215041b0835f0db64f7c61a86d30daa075c26484cf0cee246405281a111d61a0c36596f90aba14ac14993d106a23c641be84351ef61e6a1afc97306fa0a944b9835f11960da41be900512e925ee46e8c9692eb0a8c3a9497386d25be4ae58aa6919726fc46585f08ea7278449085f08de31bc43a948c1935e46444d8462782260c7c31347c3a1da274a313d007097e49ca311d0fd0d1517c618f81130a6a1394879836d097e04fc0a1878b0f1a49cc7fd8f510e3a44bc32d81a91b9a058c1eb8d76885720ac01743698636018401790952aaa43ba1afc02f00c30d7c2f8842b00c212a427a848906d2064c1ab81bd05525f044858907164e0cb40a78f250c462c9429b80ab15e63e0c15580c30f86439479a88e1291a189c7d147c39eee019468f9335020630fa311c0610be210ac1af82a92f8212a41b481bd164e064c1ab87c286d30d7c2f8842b00c212a415497c11532242c483814b03a2518c424435f8be2018425483690d6e0d7c7978fe720ae1b6c09286af124641221b4c2a91182064c2f880610952188c1a983690f163fec9589145168d188e46085f1085601842548b2d1216241c59286db0c463c54593435f91820aa40c985f100c212a44b98353281e55841b480c30f1e204c8a292b5169a0d7c31f49738be210ac03084a9228a2cb2460c5f100c212a44b98061095217c4460842b0f22066489d81d10db645ec4918927168e4ac489697b29183018425485f1118225ce8a28aa6918317c403084a922761b6c5a0806103a212a42f8913b0db6249c491814b085613d487183171f7e06223c8ca990f222cb2424c14b20d91f361e58e788f231b6c89d472da41e325a35bc4f5070a057c6e490530d6a4cca215c6b71d3a17c435b80612046) (ReplayFast.packedGroup 6 0x5be459581990d2e1292402c6730296151c03090b7100a2bd44a0893f1656491c5ba848909f23efc19688072a620c2c18980790cf219fca6194ef2bd245542c582451826529a402c14b00c2068483289cd2e86057c196879106165cd40ba82c7175e46fc0248b0904620aac2e38ae72c422c6a3eac123057e47323dfcc5b01c23422274c06d09d21d84274806d283e01844cb899502961efc19387c321da0c2c26482bf12361f1eb25978a8f870c9c0a5812902462b4442480d12f16135c0ba94368f7f02a40308997132a09445a9831b2cee2ed427c878d065a33023c6c54727f64c8496e902c89d301b43c6941f0f7e1fa43f68ffb0a6213a419397350f86040c8268af712921eb23e1c14b21da132448d832706160afcb9a964b100e5e2c48194df22c913a63df87e90fee1c443c987ef0f561fb47a887eb0f8a052c2a3832d06165cd4a6a8d0b062600840ce8f2101f61324337867f01860374403953100ca1f0c0cc971312fe1f1c01390ef169a2d0427491d50c6e58e23e3d05929de480c1a447c38fd21fbc3dd87ed1ea213ac596831b21de1a2c5bb865520b11efe3f487ed1ea206844e69743283e057cb7c903312022ba43c890ef175e26123c8c32d2e6a507426489cd02be06840a59647031601e4971478d80da507c036879100c22c7c4ca89970f1a1eb6193814b1b1d1e360308b790332265c4ca8b5306364ae45da8fbf212a01845bc819916a64ae45da84f920b2198432a831b0f161e347fd87bb256225fc7f38ba309de1a2c337832d1d591e46a0f80612df22c7a3b0c7e90fda3fec0a58e248ea7094412982551afe3e3464b47478d0a3962398d5fb011a1e1c11546d387d60a2a1d3c1fb19f50e960bb965a80db1b4c1d283a70fd21fdc3c987530da601841b086c10dc60e940f0806d2a8a26b2369c6d30e621fa43fb87930e8e1d4ea2e87e90fda3fec298938f2ad606440c99217206626c23a3c7310a621b4c03689d1135a1a743d7867d0c5e41ac4e547318da601b40308a19139e26f43728a110de71a74aa846d380c20d840f086d30a621fa43f68ffb0de6055c0e381912ad51bce369853100da2bec4e846d380c20d840f0806d1432273c0ab961b03960a4447143a7874a018403689cf137a02a4151819306ae565cab785070ea50e96030806d06c20e9429887e923da1fb47fd808913862644ab543a580c20d840f0806d139e0a8cbe0901d13d901b603680610d820d840c6c6e303c20aa4abb408980c22a8a036c18d074e1fa43f583a500da1a743d7862f0c261b4c0cc815f0c4a18ac030836103b614c46ce80891b4e0d4c421965f2e2626da044c089135d1b4e4d8968513d11b2e81b815f0cfa055caee869d039641b4aeb829303fa0a0233bc6b505110e9e036869d031a01844f68199074a26f41a995612aa228421d2c06100da1a741b081e1270a0da6154889680db0634030836110d6219c03686e3137e055cb70852906d21aeca6190ec86d3018450c85312cd65a4a0c6c18d2b7e54cc35493df23c2090431782c902be555c7898f2d0cca0e920c6c06106c25be4052c1db2b79022639889d280db01844f7873114310186036808900c200bc154853522ee2bca044d145055201840178535011201b4052897f01563c5442d8b73031a11d45b385cd071a0da4a23837c831b0224052818c86d30da40368061005e14d415480ab10b62cb40c987ad2a7e25e44f78655020609a619394c6831b01b4030802f0a6a0aa44bf80ab10b6064c1b48b2d25621b2c394872b09fa053c3ea870f266a01947868103025243b44c984d71add02960528473031902960c68413014a0aa4030802f0a6a02240368193036a09a41e887ad0b9a0e9c1be8a83015255ac8e4872b029e1c3c40990ed18fe03bc26b903e874f104c3078ec70886168c6164269831a0aa4030802f0a6a0224036819304d22a0c1a995d31292251436584fb029e0e6a134c53500da183c6e488ed013e02cc05a885b128a1b2c5b3883309fa0e6a0c6c2a900c200bc29a808900da064c1b0818d2d1245dc541418d855201b43728119a2ee0df2052c2a900c200bc29a808900da064c1b48b2d06a6216cab08a83013e4c4c5a6408980c200bc29a84e500da064c154808906fa02a4ab580a50e521cac18b87d50ec2046415e9035150208dc5b7411980c200bc29a806d032602241be956b0e56204c3b0870f014a0c5c8dd82a92e6a1b940548369124e19dc5a684fd029e507426786790cfe04644bf85ff1e2e50ec13480c30c2608dc14f411988e60e6c1d34089ab9646ec1b480611246249c044966b04821d1a044d1bb06d2249c4918061005e1a8c03681b50112278427e814f23c23ce4164852302321f1c4bf8f251e263cb432a866d2a7e168447a8b408233090430783a4814b064c8f1945c811301b4a938089015619549c4897e80db1b4c18b818d023213f4030802f0a6a01b405283690a820aa4be08a99116a22cc0a78d6912361bcc1be80a9061643b415f84cf09ae19fc3c88aab00fe201c9d682f51002455455786bd264e579430e89c519a11e461be88b3116a17342c78aaf0f7e1e4455647bf9ece3c648a088ec8de7053c45988b509fa5404032807f1556163c5578b49155a43ec6b146d386d201b4052818d0f7e046485b82a90f860df4379945d0da62aaa3e1c3330556)) (q (ReplayFast.packedGroup 6 0xf72323c061265e19cc54d837d0c8e2af429a811d0cbe491c66f83170b8e17340a782ab156e201c1d28f548c8f018499788b711720df42a08647029e478479c94631f5e1b2c55b96f1061252f2365c4fd00c24cbc1af8abb0ceb036c3e646478912018499788b909fa15040a790230d563ce43128ab7009e463c82d835115725c642ad8aea8c4b12242a083d10b9a46dc6a043ad865a0eb22dfc06112ce25a4bc0450b83a2052ca31932f00c2142c0e8814b28c611340af81d110920cb4b9a450ba70a4b3406e80d702be255cbc5435f8ce618741af83b70a150db603092b120822ae21afc6730a7a17343e483b719150b9608e865f0b9a337a052c7a500c227544fd89b32df2278c0cc80a5257227da052c0612df2278c0ab80610d2e066405289f1077e27d421388351ff64ac482089f2814b13d4339806109de17340528f2125de1954343881d103e1eec8128ffb0f921b0c95889f50c265bd44f940a58186037405242a583a636d2151c4ef210e173416a868683b74b3480e8088831b19cc92340a599fa27d2044c329108901b657f80ca80c301b4044814100c21fa43f7871d1fca0c7c3fb879306da064c29887ed1ff6039c0d74061814a1a74030806d0112063418f8ff30f5e076c57a86e50c5e2dc20edd191014a1a74036808902821ebc27981db0c5e0a8c152882c8547022403086e51695076e044806100da05040c684f325b62b9a052c06100da056c1b08089036a076c0a08193031a13cc18f8ff506ae539458f80a90546549c73690f3005e2d4c08186691e5a527c64b408980da0c7c1af87e90fee1e4ca2e80a50d3a1ebc317815f011235a41af806d063e1fa43fb879306da0a843f7871d0f7614c4030815b06c20b940ed818d1146555cacc83250b1a080c09e8d7d1b0246ac8c486751dd50d7e052869d00c201b41728089031a0c7c54a88c9118e1ebc315862528ba1e2c7fd835f1566191cb2f8acc86bf029434e87af00c201b40ad836105ca076c0449035051e238a052c06100da056c1b080a505cb0224b7b835e82cf3304722825f1bcd02260c6806d063e0b943f487f70f2602242df869d0fd21fdc3c987ed1ff614c40c6806d063e056c03083610ec2059c1b6867d0f5e40dc0ab96e12bba18940af8191033e223c0d681af049e00bc081809f100a12b4a3391a50f6641c456f416780da056c03083610e690226172806d063e0224365902b02ce50bc55346cb8fd21fdc3c9806d063e1d84a2e818d00da2b6cb758ae881130b943f487f70f260634036831f011216fe0b3945d150d059e03682e50fd21fdc3c987ef031a0c7cb008111118600bc1508166811301b40ad808885cb0634036831f00c20b942df869d0d96247c48e8ae716561ebc309862528ba1e2c3c78ffb1026456401788050d7a519c2fa9655167d1b2e2df869d031a0184365876d15291b2e3d7862f02be1894309867d00da04440c6831f02b601841b081572dc257740c892b9005e201435e94670bea1b2c3b6c2a500da044418f954a8d972c2c2e694eb2ca916fe17285bf00da018436545bf8eda0d84036815b00c25b8429482a50b7d1db60c6806d00c22c7cb758af48b7f01b4279831f00c20d842df8bef0c450b960c6806d063e056c030836121c22a9454a81112f19059e279876d0e3a404c0b381630b8e04f4032822f03e2376417284c918710d9e87284f7231e0d9a426c69d0f5e18bc0af862b1e721aacadf8f13100a454a0c6c18d00c201b4155815b06c2076c421c2a91b151b2e56c96eb156516fe03684f300c212fc339882d16a506360c6815706be19f42df95dd02be53ca1afc36100c201b40ad96e10a521b8c1af8b4e831b0184036815b06c206340f086ca900b1994adb46cb82ae19f4aee806106c2586c036815b2dc20674294819121c20c7c9c286cb1126575c04f803b008e01140218315045e3e2c2e384ad005e44bc394974a831b0d84030806d02b606323e3d127005d1f0e0a8819d2dbd1e4632a8669118a00ba3b0c7e90fda3fec298806d063e056c030836111e6044409e8ba486bf425c32a835f005d189e0fd86268c3f0cb40ee90b88c371954274cb4f1e710d8e47f8ac683671ad49de952c814f24f49ef8f191e5a53c4944952c80db01b4a0f806106c2029c0ee806106c256f2053c06d09d206cc053853123da186c3f487f70f26029c388853123da052c196830b0626211426480fb1e42201c06180dd2d260c6c5918b2711a20d8cb1c461b8f5a186c3b088da814f46443f487ed1ff6052c71280a6894b01947ab8b3a814f2734b7c81a10d464f44ba180c302be1fa43f68f511ff61fac81287c50a6213ac33986c100c20d843c887c302062ebc18d8ae5119e2b8c24c900d0cae16642988f47035206b487b80a70a26187c36141b389d201b403084a5036646443d687c712811eb60a590ed0992246c19397350faa1eb23e3c2a32f8106ce252806103660c6c15197c116562734ba18b4b01862b5a0d9c4a504a21b040308361216e0cb43e181b3108a4fec66047c3865a5cd4185814b20ca2734ba18791058e1a8c0af8175175e4c7c5ea804916120a3414886e31c563abc7078de9198a4a0463044a58296018425283270faa5cd4876861b099223f448d87ad8f861f1a30dc3272e6a459430d94df0f5912960308805062e0c6c573830b0566) (ReplayFast.packedGroup 6 0x463c8aa42e9a67a2d4ca4e81570a8e247448f837524925be459586970112123c0ce8f21018603745a583dd0c3a109c59f88391e3e1f2c80a8452814b02940ea82e9014a0754088815b06520c746cd83750f1e0c2a175c15b0f150ba618e83291d350756052806100d2075459b8a9b00c22ce41748b35022614d433996f91642066434b81ad0e4a4094361861305560a7406e861d16650ba603086732df22c840cc869702ae0ba459892b10e4a4094361861305d62ccc06e90310396156c97342eb8332018425a8b3085d3055c27a84890a820184487891302b6215c59980cd165e463c3b742b58f921734a8e41d580c202941748b9703aa1cd45c941d5814a0ba40308b97157e01a41758317079e01845cb815b03c240745ae86970a7a07545c48537109e1024b648b8e83ab01845cb84f317021a5c248815b03c2257c4b181110842183c82b83990dc619546e08dd103aa42842ca83910bae0ad430c9116879f018403482eb062e056c0f0901d16ba06640ab811109e201bc0b1904b0e321bdc29b902510522e24307869712ca2584339868d0d8618cc8368d31007a3142175c31d02b607846cd42e980c2218418b82e9158204440ad806103ae1cd43398abd1f0a1f3c55b847708ea2ae41e78aba85d3018403482e92df21142174c86100c201a4b7c831705d6056cb7c84f50912055c18b854105d2463c3b7831710b613d40ab85410912463c87283170ed6066434b83bf09e6056c8dc811100c221623b5c31721ca13d40ab85410912463c0ad91b902220184495882d22aa11d41e1876b262a128c6ae476fa1ca46e43078fe720ae1dbcb0590c490b713d40ab85410912463c872815b23720444030896716be45540cc876b0caa198435a858b0ede3f8c95887290f761c74926476f873211dc91e45038c264972174c1110ede140c0ad96f9237201844a682e910ae4a4c5bd80ab12f5215e27a848902ae150430784730826461caaf844325ba0e8c8e081c102a90ba6088815b10ae0ba23b7c15b00c221945c14451805e1cd4030921916bd0bae17584f302b646e427a848902ae1504088806108a21dbc8729143231e20b40cc869710b321641e792b112ae1ca48aa87bb2c0e1daa42cc4f302b646e40308953170a455430e876b0caa4282416c06116b20f3c5ab476fa44a40c423d445189e6056c8dc84f502ae0444797933310ae058c37b88291eba195497b92f10ed6556c00f845085d71244088806116be0664416838b27fa19544248b831ba63cbc1758fe323fe1dba424c7cf097e3f6a416c061105a2e0c79791431fc621645c8482d8f9e12fc87f476b8a82056c97b819d2a1a101c8dc8015003254649fe804b29ce007c1c584f50912055c08888490ce620b40cc876b218e3c9420c858b21ca018442d87cf16f51dae9fe838b033219cc030876b10b61f3c5c2905716f921260308b5f0332101c9fe838b2a3213d4244854102b6018442d8b8b20ae21242188b8324b616f42e6806f18e5219603782e890c30c74a24485b8a6e02ac5f64857822201840378b5516fa109c3b588350a0a5812427c199022241f439287290f461c7425b92fa8ed71dac65d94189093556c8be482d8912018433987cf16aa43948c790570b162d5c20c83cf16b1208e03087190e3640947fd90f703521b0c04f80ab16ae183c47687cdad0e2d623d9c9c91d711b467af86d08f1f354c07d8d531c8a04c49fb804318be039c660436f86e20dbc6da478b819604d40898d668edb044c59e47358ce61722323c0f725dd0ba632382e90ab6313c92d8d288c8f357492d8c6685d3359c92d8c7085cb19e4164917e814b0294323873505ca2a545528ad90ce60cac1748ad50a6a047432f8cdf0b8e527402a8f3d061605d47bd8d6485d30cac0a788c9154a231c24484f9055a4cf4159830b24925354189800d024a0b2c07f84d3298642aca7784a7100e162c7ac86af20f24762159c4f9029e408c12091e11e7233cc15981a5258e3cb477682830046027c32a81f12c96040c0d4954f05d10b96a04814b039e1d84065853506565cd49379691293a2c7c5738b0b0ce60b923b0c1cf029613e4a31832b27e6072cb9a944b10451cd632380a500c201a459b8abf2df22d740cc873525722e4a39ac061172e5be45ae86970332052c4b28961091213e47df90ab29de129c32a866107161cd44038b808e6b19cc030896512c20f749b58b8f0e5220dc79292b10d864554789858b1712184c83c446188c21372323c0a500c227e44ef89bd139e5be44f681990c8e4ae4065464780c227e450c96f906da13dc323436d93da1a5c1b68a028c8f01844fc82ad0912055cb7c854710c2218c3238a0321ca463c3728a1101ba523433c8fdd05291b964f6819900c227e421388351ff64ac45058fe720ae0ca4a56464793da1a5c1b6c3dd142203747908088814b0df403080a5265e0eb454d8ac10c8e2aa40cc836d25722af21b6d32f00c22aa40cc836d0dca2adc9f2917b157612d455c46e589fa053ca318061155206641e8835f1576557c55c94bf0a6e02ac08181b10e52119e347831729350db6030932f0ce62aa40cc8489029e1a5c45b88b909fa15043658ab721ca463c1b68725204a109c3618abb0c2611d41e1948d08ce19e4af046cb829e13f431243dd8b9a13bc3398cfd0f920edc2c787ab01ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19cc41192fa867b056c27a811123c24bc432a94a4856713d498b8d290d6a4fb48c6804305110a8e0c680a500c22e5c59c81110282064c030831d1cda4bec04f87190e363e047fd91f3035a14dc5c5860f11da03245c8418d87220a8c052818d163e273c1598af506560d640c98697180a51e2159c32b029e23e447e8ae703264ae406584f920461a8c3558dd905664394027922d00264c9403a80b71af650c42bb80db203e2c5c66e8b1120ae3c649ba42b3a492423c79e418d87220a8c05282b3019606340c9882b06790cee3e090d6831b0e4415980cb05460cec18b832b143206344ef433b8722029415182b3019656fc41589df123e053c8a842b387220a8c05282b306760cac19d819309e20cf65a98b2b0ce61a5c1ac9479106a1df419e82370fea030c156829489e317c433984f106b24fc43fa877f1d1e1c9416981a90562038c2da44f1927e13c22f9c35915fa1dfa2f8c99509e30ac4233c14f09f20c2c1bc94d50626003409280ff09a642aca7784a7100e1abc1a4950d082a476219dca1913da1a5c0c9835928f220d43be833d046e0cec4ef8ffb0f663a3c23382d30a6e0ac40d48add14150ace1c880a5054613c419586a32b7e408c0a784f90566247c1568241173e478479c93bf19e606949638f2d1dda008c6e1809f0d1e592c03985770be63ddc08186131e5633d40d442b3865656fc27c82ad04820acca4e857b070e0e140af84a702ea522c7bb829508be0ff22dac64f1b150ace19582ad056513c61c882a3014a12d60da845183b25c1a1c8c2a3014a06d40ee95bc854702943d2837d072212d422882a288cf51e441b87bb106a3fec0c9919f21ea17c482642a383260184151842b16422cd433993f10a6a49d439281af16664ac404f8b5116610a8e0a784fd032601841518b210ce64fc493a872516664ac459890412abe189459742a38546053c27e867308ce13c4a2c8677211e19ac2e685b51b5919de0a7846709e251640c9806121ca11d4a4687390cf219dc958872527e224ac8aa86ca8cef254c5ab858b0fea1064a7d466b832601845bd8a4b16a916d6339819300c20f4427785cd211e53445ab92b10e521eec343865505560e9485542a38c1e3724244814f09fa150403085b50546557c239841311da5cc4221809f074618945aa894d06b2467c9f8877f238220743929153035219542f8c2d324950a8e339806116b25a249f8877f103a1c94151904116f916d6339819300c25dd430e92751466436cb4284b30f9620743928839208248c45aa90f70b9a421c170868689e3064c0308b5914962e12233c06119ba49d45ab4451829e13f41be819300c2119c2288b350be22cc430793890b6a36bc32a955f09e22cca2f8c061121e244c66e8b330482478479c82c90a463c942f845b589ca14d403081930c1e5d8c9c4855b0caa19ac599841311da110c04f838b0b6a06ba228c06106fa1a8c0a784fd0a82114433b8b310d1e458a228c6ab0912018448789130d46053c27e85410c4a2cbc228918f16621a3c78980ab11ba4faa233c19308ce4ae4017446786fa1a8c0a784fd0a820184233855f0cee1a3c64b80ab188e4f94a2c8b7b211e4bb2347c489241d19de244837d0a82183c9c4917b1b5e1994a6e8dad0c725632278c67301925dd430e8cf714665a146d884b3103a0a44810868688cf053c27e862508ce408c0a784fd09e21a3ca2c872d009e11d48a187390e6a07bc00d81eb03da559433b91ce8e6b439435588008e5b1aac351806112a225345bd8f1301564fac35e855b0cca407c66581a52ac91a3e3558489029e13f42a0806102be255c5c28b7d01564394027918f1e26407c9f5971911b913c63558489029e13f42a08061089a33740af895316f6463c1a8855b09e1119e30797632712156c23344f1819218746898ecb05220cb4159446789e219546508dc909121a8c0a784fd03260184312894d08ce19ae33980c92eea187468981b7289e5a1476584b3103a0a44343863928a512d61c8806113aa19cc0c981b500c2075c95c89f7096a278c1ac927527e21dfc4fa881d27ca0a8c4f844b59f0a13d4244854100c21a8c33584b513e519ae339938908ee11cc32a89f12cfe27d2278cdc90d4619ac2284467988a2df21c8c06113f613f40308b3903264ae45ca84f107221a3c7f18cdd25622e4439493e508ce2e0a347c4fd00c2064c95c8b950912053c2a0860f22f62e0c27785cd0e6a1cb21c8c0611672064c95c8b950912053c27e896912ce0e447f18cdd25622e4439494590d1e2e0c872918322aa19e4365d4c3227e162a347c4fd07a21a3c18b82ab1eee05d468f439180c2064c59c92b9172a12240a784fd12d2259c2a086cb170643941c884508d97018459c819325721b2c5ca472d80c22d7c244814f09fa25a44b38541036a42acb33955b02060e2c3968b91238223b404796bc8e5b064c1db83d90f4e1ea466d8ffb0a0a4132278c06103264ae45ca8489029e13f42a086a30e5a13c4351848909fa25a44b3854108a24e245c185cd0e6b561c6d6472d80c2064c95c8b950d561a8c244814f09fa25a44b385410c4a2e0c228807f231e201c7f18f1319ba1af45c88f5b2a2d13c67f184b581561cb2228d049024a3f9a1e7c5cd25150ba604f838b1029075630e92bc814b07543d280a5154a2b9c19482e88723) (q (ReplayFast.packedGroup 6 0x2a466a82a7196e332c1ba865c854b02bc075832b00da06341518aa50ce60a94a4d86a306da032c29a811d0cbe337c2e6836286db0cac46488c7029e122427c8ca120464fcc039831300463ebc27842a580da231c55280a5015203ac0a780af065659dc06584f9054a0cf61578466854b232446382510d5649241538f1927d63cb432a85f083b730449908cc081d701b40528251015203ac05e81db036a076464b41db814a094407580bd00da282c05480af137a19ac0c6853700da40744f68199270a03743938a1081d701b44ef80af031a029407581b503b2064c05492b9019612240ed947513d9076e12886a317c236d464b8f05264e1e1c1539309276503ae03689bd014a01b405489df015e03acb3b80ca81d702bc0ed848900da063405280af01d60a9c1528a110fa60db2152c58f0dca280a075c6a325e6433c86380c315ae2842057c06d2b7a02bc03681dc815f01b405280af00c22cdc9f48b92815f0294036806113f213e43718061015225944b082510ced01b60c680a504a203ac152932f0dc201b419e89d9015e4c1219ec06d0dc24cbc0c982510152335419e80cb0a6a06bc3928ecf1f021f1423990db13b501b621586e1265e01b4370932f04a20cf425ac0a919a90cf627a905c854b1b84997833d054a26ba19ec33d08571b84997825113464c1219ec6e1265e01b43708f2f265e13d4ba29333054e26d42c789b881d7063405280eb067a02a412880bd192e02a412880bd19aa156c0548251017a332a19ec33d032600bc29a8061096a13f4215890d1222244c48780a9054e19cc27281af0e4a1ca43958f810f8a1eec40990db1666053c239839b165e173484386870c8218fc190865b0cae17e430c87fe896b064c03092b913a90cf6128910909ea06d419e8ca1096a02a4153850b1f0a35fc64b8d8b087e3d947f8450b80c213d42a082b326421a8c59094f727e204f4392862520822cba25ac1b509ea0cf427a854104a202a428585611f0a325c21e84b52641142e0548251221213d42a0850b27f64c84365869f0d4658f416691dc8a171adc27a8cd5194a156c28586b52a32334c0bb82df1981142e65082512652111cb1f81ed082e3e24b239652867b01840eb82a706790d7e6f982d11d0505ee07d931e81d7063405280610b6a142c017835f01d62a6c55c811d09ca197c057817b0bfe47aa075c0a5031a16d41af850b0e1600bc29a806101d64f947f5868316622ccc59081990e4d03ae12880bd015201840758cc90d062cc41c68b2e86bf13f4285870b005e01848bd955f0e1213f4aaf806122f61a0c599835f165d1a0e3398683248d1c2e03081d115364fa455e46f79bea334412c8e368a1713f437b8251262e018438580bd0a162ae405485ff199e1ad4ad689c51f7633449f293d28e1713f437b806122f6557c285870995760d7c55b46f789fa09440e880a90dee4c140308f2f26662adc55d82a70b1d1bde27e81d100c22a6c2a0855b19961b2e6ec93fb26421a7c35186af059a473a2dac061136627542da89f722be43bc3ed872f281516d62da806109ea15841288dd913aa0dfc05482a7194a32dc19e89f30bfe333c35a95ad25564bc466982d9269d0cf68bd955f067a27c22dac25109ea01844288853015216d433bc78d19a916fe7d286108b6b02a4128855b19960dfe27a854127f64c8435792f6867b163c4fa418d814a063419e8a1916a602942da8061172e064c05482a72572032c27c85bf0caa42ac08184f900c22e5cb2c837e8b7f36d41288c971b662f842df45b580c22e5c0528251015216d405e866b99aa186e1ba885e8b6b02940308b9703262d4c95c80cb09f202a4153861b0caa414c85590570716040c5d181a909de1734394872b0b6a0dfc3d5870f10262ecc1ec8c7f08260ed481f461b814a01845cb825103262d4c95c80cb09f237641538ca10152186c7f390570206049433085f11856335481c93210d460b322f8c375180617c230dc2a7015201845cb81932572032c1288ba30b9a16d45d98543082617c466a8ee11dae450478e929b20cd17c61ba8e5f196e16fe357932089e3105c9ff433d867a4cbc27845b58326032463f87090e16336c7fd85052ad513c64f0833d0dc201b4370825109ea02a466a905d01790cf603089fb09fa018459c85410326094405492b9172a0cf498b8f85192e4c84bbe84b58d5e4ff219ec14f00c213f40c992b9172a12244b489670a8218945c190e5231e455499082b391ba33520c6c18d16a62784030932f16710636052818d00c22e5c56c8a1905475024b7e41b1839e052c83d418d8546063415980cb265e047429a89ef21de06643ed872f015206c2159c18d265e063427a9745137d0a8e0c6932f2f1e26fa0c6c06113f601842df8ac0814b02940c682a305660cf41be8ae6867b0df40888141032613cc18e8e6d0ce644cc04f87190e361c7c37b90251ff6204c41481ad21ee1a3429b86c30b9a187431b8b111616482c58b42b386fa2c7a151c0a5031a0a8c3d2815b09690a8e052818d05460acc0308b3702220184a4794a50c362d72159c14102b606d4030833d29ee0acc017813502260e460eb8d28856747841638f3904821a8c0ad92f709ea15040ad81b503ae4c5c7c282b30d6a040ca0b82ab050e10f4347433d867a44dc017433d867a04440a0831d291e) (ReplayFast.packedGroup 6 0xf442ef478b8a9217d404f825104ee38ec3418edf2582120468e83d107e2022c2efcec52366374c5f3873d0a5a3c2c3aa87ed047a1edc2ef842c8d075e8c341472f81ca1cba11ccdf91cc2167c3c5825104711e2e6e28ec50b3a15249c0873d0e92039468e92c11dbe4ec470f477f8a923b3c7308edd09020fe4888476f9d461d2a3b5d3af1a391cb663881db0a923b3c1f78ed701c23474385d2c10e151c6e2ca81db0a921c6c31980850e590dfe76f837f1c751cd6071872f8c6e1cb668e92c11dbd1cae2ee8fcd03ed1c7e9608d1d1c3e1f9439e81f68e3700cc7c783928e1f3b5c385c6331dbd1c2610d83fe8bf30cf40ed85490bf23b5c8e8873d0eaa038468e92c1051a3b7c9d38e3a8bf3076c2a4859f255617e471d46e58e021d049c045f981c211f468e845f0bf119ae6fc842504ca2f9a32ec24703b511963358cd487230a4468e433d810e021432e42478a920cf211dc5a924d508e630885e729f1076e0ed83911cc20aa43778a6683b7076c1c88e61054e0df20edc3911d9e094411d81db066e1b941f883f91d8a119466a803b0172020c1238db51c7608e43ac8741222609fc25a446584760e447308ecf0dca0fe476b847502be076c6148c2b013e038c2178d1d00b20904140803f1f5e18dc35184651dbd1b9611d81db185230ac3728cd500765dec05c46e587223984767823b03b6027c0718d1d25963b7c12082810d970884341c6371dad08ee1c88e6118e208ec05e867781ce335211dcc710cee335411d83911cc2076c0728ecf1a3a11d404680b900125be406f423b87223984767825103b60cdc0728d1d011a4c3496580b91d8a3b7c0228df903ee1cf43aa8241047638ea33bcc71072219ae0738e608cbb26ec68e4625884a3b3c1f88ec48723189415583908c4b076c15580bd0d461ae466a837d0d76169c9558e3b04b237e410b929904323a6c6b38c7102c245a44d1461b83ee3b122fccedf2502387a233c30909b90dfe1498d1c86c73b7471d85d904a2089c10c8ed70512387c98585b71f5a3472175c2510175076e0ed836306fe39846da82a9228a055c0e98c2918563b3c2ab846703820374175856b231e3d8476f44679a3a073407280e3033e31c495f8cd486ff36d40e9846701ba0a4475c8edf238e15ac2fc8a79055602f41bf8a3e8bf30d5430e8a568ad7584c534446782ae07340cf852905564fe435c94bb0b4e271414f436394b6076c1b18db50bf2299c0f0856b08ce2a122fcc39101ba0ab468e8e6101ca038c6388cd5007602e4048829486c711f476741db86c61bbc0ed45f38b9a288a25ac1f71bf10dc612c8cd486c70dc41b184b50b6a3ae22dfcfdf0a5516d6af38a5106b229a2278c0ad14f112d65108a1f145a119e1aa8eb886c745141b88a5b14560d8c5334391947a29dc05e837f815a33521b8c37121364cbc52d884715090dc69978a2a86c70d4c75c433d89023b3a175c47b1d9d076e0eb8db4815f4ff421d8f84814b271ca5d406d86e202bc036815b014a094417591f103b50bae1288d6702260dfc175833d0152335405e8fe706c50dfe0308b37067a2cd21b8c0af00da02940ad81111ace47c412881db9ad612d20c6c5ff199d02be0c6806d02b60294128806106e22d4c59b80a909e219cc05e80af054e13cc0548061166e076c08980cb1fce2cfc03785cd01de3784386437182b60dfc1b8813486ff0184370815b06e22cd40898d290ab635721b8c0a904a20dfc159c2b3192d0db67028dae854b43347c4418d80da04440ad80a5031a0a941b8813501960db42334371814a01b40ad8111031a0a94128839123e235ac1b885b50d621ad4a6492a7297616fc0ec85f19b16325c12f8d7e8b7f056c80e81a106e652a41a545b584a232a49b396730d4617ba1b8c0a500da06340ad8111054a0dc41ba94e28b1f33046f382591c510e460ad8111054a09441b68d430722358435a84ad293e4694642825f1a6d0e46128826104c6095c69b858f19090db608883751a510636088815b0dc2063409a802f07220db4233cd430b6a119c6b045b584a2098413182571a6e5a542c7d6e71a7d0e460ad839086db056c0c6802f026a04441b684678d6a197c6b2436d82b604d408882511ac20db48d2821b0432356c6af8d3d0f3a312a1b6c15b026a04446b08d3704b634fc14696f31ab90636370811102b60944884837f031a119c2c7836d26cd163e0ad81d70a1736bc5818d7e88cf13d424485410d621ad4ad693fd25ee03e43b285be86db09440ad910906fe4ca4147836c885733046f382651d2d0db6128910926520a347909385219e156c422822525490636a8c86b503190d8e0ad8b3f00de31c401d9213016d0cf612880a919aa58f405e42a584a207840548d29015e325a0edc2a7159634a20c6cd371ac2099464240eb81ba2cca057d1f11ad501b615280eb015e01b40c680a50656076c19e85f316550cf612880a909e2053c19586a30856010c01d95df0315076e15280af06c60cf40ed80ca867b064c7a641db81d6029405782a506c6076c19597350679076e195819304a21a8c7a680cb09f2528423381db017a0db4a5844f199aa186c64b44678d46094427c94a11942076c215836d192d10ae05b8091011e0d321b6ccd5194a0dd416f93670d6a57d21b1c0a901490a9607580af00da029412882a5017a))) (q (ReplayFast.packedGroup 6 0x994681470b8e163862395cdf104b638ca38fcec91bde0994665471b9bda096c717470f9c62096c6f7470b9bae096c7014703802202e2380c7bf196d1bfe4d5806f14e11b9610f83788d9739fc6f782d71ab91a0e83081cc8cef5a841cb40b18162319a1bfc37f19ed19ae022804d08910bb61768bbe8cbb387470984951a79186e30d8c4101c6312230dc0e501ce31ea233cc25182a12545eb43918eaa3b9a1bfc0e5189d0cf61e8847a826f35fc1308dae81830f441d740b181ca344a041c1612d8d000e0588083067a020c210800301820864638821b1d8a3b5cb4b8e1f2b161e5a060cdf90162000c0418421018231c409b8e3b03b63354018825906fe1c043a08c550b26089c76b40c19d9e37e40588083084210ec21f8ec519aa167409b8e3b04b21b941bf40b18106000c0588edd01823b5c1b18cd51c3e16dc70f82911a3a0a3c71d85d904ba3eb21b1c3631bf20e4410c8c708723387c7678421087a3b8c76243639c3e16dc1478e3b04b617647d683908183000c05880c11c3d04de001828f0161030676e821b1bf20a3c71d825b052234743f2873d126a0302086d3810e7a1d2482a40b18006020c21080b1021a086463881371dae387c7718ec5067b10ec76741378006086c086c0b10006020c6fc8363021a3474146861a821b37e42338ed71c3e164c0f180b11dbe000c041842100ae4e943a5879903b6335419e80310cba3a141678ecf1b6a10ec762838119fe1b9c24880f1021a359c01e81368cbb0384638446786c637e4058808308ce186e71d825903b633521b1cdf90c3638ec0588edf0bba000c041842103b60d8a30dcdf90c363b5c2c980b11dbe000c041828d1a3a387c9d2874b0e7e07dc9bf8ec50882335230dcdf90162000c04184670c350d8e66a833d06c5186e71d8edf044e31c470f9281276233543a584410e7e186a233c003044e000c1468d1d18e2119c0708cd488cf02c40ed808286c73e6c1bf40b19dbe000c76e80b108ce0d8c71d825b1bf2086c2fc4625a3023a6a2fcc70f1db90d8e76e85f904420d8a2fccedd1bf20994b6b8cd488cf3b7c76e800308ce086c1b1446798e23b7c76e8df91c3e0d8c76f8edd0162096c71d826519aa00ac2cb82510006119c68e85659d0a02441128e9b05ba35ac6b34467851a000a058cedf1dba02c41b1437f80623eda058c0030436000c76e80b10183089c63840b19bf2165c76f908b1c3d000e767837f1cc2020c21f8cd50162545400180c11dbd02c61bf8083087e335421d8ec5006610842338e3b010e02c438086ff0dd61d5411e85651f2a387a233c0031dbe0dfc041843f19aa3984060c2931a4d000e00180c10d963982001c37f010610fc21d8ec526b2119c0018edf06fe020c21f935919aa10ec76280331cc2108407180b11a3a021c2fc400386fe020c21f935919aa10ec7628033084212d439e87450e921c0c0588003273a387a1bfce611dba0dfc88845f9852638ea123c273048d0dfe060822106fd178e31a8ede86ff3b3c76e8df90bc633540188e6104c23ed439e87551b76038c31a837e8bc7020c21e83e99d8a37e401c8edd1cc2098470f8fb50e7a1d243aa86351dbe0fa471d93b900064e821f4c29327463472060c0c11cc231c47678083087e19da060cc711cc2030433b43638c663b5a060cecf01823b72123ce6112760de403440c19cc244440418e610c6a3b7c21e8ec50b7603042d28c71005a16540f58e61010610846148c2b01ca36d468e845f1c3e014c12383d11e5e0e4c3d086fd00e2056c0ec81c11eb2417a123c0c1047316ec7ba40c198e2398404180c10cee076e21f8ece81833b746fc8e6104c231c40158fb50e7a1d2482a8e1e810708e404182191d9e020c1238df90472076c2a4848107e23b1413e8cd5018209640568e3b2556169c8728ee106f636d424a8d67007a05d411192fe81830d8c11c81db0a92020c123848107e23b141f4847d04fa335419e82a10bea28dc06086130c7a2e1c40b40c19dbe178c23796bf0a4a030430845e3851a1cac71d43638472076c2a48083048e12041f88ec504fa335419e825104e238ec38f872b1dbd020e7678083048e0d8c66a85e31dae39840ed85490e69178e04182210471119e38087410969020e7678e610472091c0ed85490106335432e83f90e6a3b5a11ccecf048e08e423385ab04f618442f185f924fa425c8d245f98472119c0ed85490e5a086c5de84ff0472076c2a48db5055e0782233cecf18e237e411c824704fa33542fc82591c760a34385427d84fa02f211ccc711cc219dc11c824706c709fc05e4307860e119a11ccc711cc219dc638824703b63b3c730854904721cbc76b42479d9e1a0c1238363043237e21b1c1db0a92091cbd18ed706c6335476e82650cd60f4431283f10e363b12123c36319aa31c4123870b81c23472123cedd048e3b5c0ed85490e151cb60ed866b8a921202123c24704361a0a123c1db048e0d8c66a8edd07a21cb43358ec486c71a0c76e81db017a09bc1b180bd04f237e41378e3b04a215246388ecf126a1cf43aa876b017a094413c8df9126a1cf43aa874904de38ec9608edf1dce387a341c6830efe076a341cc711dba39840ed85491d9e18d476f92c10bbf039468e40839bf2398401d85f5013e15243c591af017638eca7c80830d063b7c4e2848126b6) (q (ReplayFast.packedGroup 6 0x46cba581650f46432432d80a1082244a21d1c3670c020cbc1578377207a1fc440987f70e222514276806102ae401447188f10992184c34a8af7120600040cc894920a60e8c46c4695854e31fc31e80c30bea454c0e646018c020d9a0cac53103291806157832f207a1fac812894502ae4014471973511e2492433786130d86145434886970d2a180415388db2e2657945774973928a0cbc4b949b186a655ba42dc08f10b51c0e00e870289c7138c88f41558f8205521d4c665075122be0e888ae935b12a4a50423b888208ea4c5c32d131518362bb860c873711c41cd49a3ad564ab24cad73519e5264e0968fbe93230c9c568475b859e1d6a4c2c0191aa125fe196949a82e300f40b8497b89ca42a24bbcc33182516162c294e692eb0cbc9a14973a98e459c07d81ef02ae5404876803d099221ac78181cd10962b124a2c6550cd225120b2d03d0fde1c743d587bb0fda3d443f584ed0a721734843969f02c923c618582bf02ae4924b9a829d052e521c435856f11e1236619181572e6a492446c486b81ba057c06846ad8d5a2be22b4d2a729764d9a1b3c56902ae0c8c92497351ad225cc156836710d63c4ca8081fb06163e440d982bf0076454c8df4367855a1fa43f787bb02ae0c8c92497350a8e13ac3398db922ca540487694c7099200f4313884b06ce423a4b9d00512e627bc9c789d092e71fa43fb87110fd6055c802895f270a07341ba8965833e258e14e91a70529257e06180dd18fe5ae44e54367891235a41b3494996262a3c8e54601a07a1fc440987ed1ea23fecaf693010bea56c406581131b9a5d2c86480a90c01251646280ca927f14c40548fb8927b104c2388f3b19c2461a041c4ff01050ea61d484ac927717342708531127524de27085cd076e24da49dce0d26da12fc49bc3d9092a3fda3eec4c9099643b20b2c483022637343ee83d302c912e61ab84b8926b226c0308964926728b40308ac0911f018452e41c5829607146b581848f133e242f791790625142655f80611455141e0a58331039e25da25cc78909723e0481285090a0e4fba013c0270332223a1edc06f07b524c629780ad1f7124767028dd0921b01bc3dd87ab0e3a2432488d25902c241fc7fb490d87b63652480c65f1cf523d631791c681070c9c0a7812900f6062a014c029010510966178c3d084a2f223c6c49100c2044c3c648f3863654e2476c061144a06f453948eb83362942471c15721d9232e0c981411195234618e861d11a10366204861d01b123760a7954880bb18b42e2405b80b601747b448d189e619cc626865f247d23362e68b989197139c89381132f3d231e0308a1e91872adc0308a22918313bc86548b596be2d5c3e6970f16b122ce0c98aa8915f13f48b848ab949e0c744d548a38ade4b7a44cc4fd252d05a62e6806f02d2421a202d2cd0809225e06196b890eb135c87645df829e5082086c02f14c9000e2ef8ecf021a1bbc001806104fa335405494768bbf39843778c71021a177c0738cd51d9e36d421f81dd01ba11f22efce610bbe31c2434c14109da47ba13ec43f04f9219e68382591a05213e4278c4090cb00b477a47e58fca2262430c2dd1d25217e2e1840290b74fec0d348599c5e34fc24a8e3890af3b1c63383d71d75213e62c825918a5211e6568ccd18823b8c664482d9c6609646f847e580c225823e0c387071227aa340c0130d01097e5f98c0104be2efa176c2ed18011efe6428cc9092a334a398cc8505a632fa380c4d103151b965fe92bb177d1b5e9ae8f190179182e6f88ccd04b238ca2f1cdeb1c5a096466345659b3e325a25ac60b0dad0fa61328cd4816302c472b43638f7e313a123c009002602da086c10d06c612d41238e6119aa038c68e8edd1cc20a4c2f142479cc23b748888edd1d9e15941f4821f048d159673082610dca37e225ac3631cc23b7471d84b519aa37f46fc80e718e2088488844b586c6398476e911106c612d414186e5021912d61b18e611dba44441b1810d1c3e3b3c6e28ec5096a34741948730896b44c471d85650fca31c439e822109690d8e157810d9dba043476b91a306c63354086800300c23b743e087011c751f0676b8edd0c660a3c76f470184ba51da1b1c10d0006018476e8363043200ec7b28df91c76096ca3b43639dae1c0413c86331dbe0d8c05e470198e23b5c70f8df90c663b7c767828f06c64b0471d87011a3915960728e60821b000c0308edd021a39842b28cd504c601a414582210f67039c6384565821a398470f8edd0c6a3b7c76785bb1b8a3b142ca83e90442087c6388f7700a600b41e880e50f650fa66e283e8821b000c0308edd043637e40868cd504ca51da086ce1f0aca26ec70f8edd043637e42cb822718e2096c0864565843637e41138c7100563b742cb8d1d0e0238ec147826f0aca3b7a380c25b0f81186e30d87009057345c12b8d0690530e647bf4823812209cc3c3437f86fe362a40bce312696332a40ac69d2589200613c87868fb70f4424047c18fca1cf449a47bf992e038467b47b39a3a117c23e842107261ea69cf87968f4b094405b478fa2ea1aea3c6d15f13a91e2e0a581cc839307840e4477f98b231ac12e8c408ed73774607472b8e563b4239acc5318d6096c62c472f8e5e378c1698d368e5f0b4416e8d4e869307bc1a4470f8e1e3b22396cd1718f6) (ReplayFast.packedGroup 6 0xc8432d86570ffd121e0898cf12296274a242d5d50a9d01ee7ab932500f648b2207cf8123a6336c519840f06ba051c0a28e9e8773040cba043498fde1c743f68ffb0fd63e040c98113028247ccb90974a832b00b40ca423d840201e434c80ea825313248764109804e15245d540eb82521802013c027283e0424013814b01d60a8c2a385310a9201845af86e303421a8c3f487ed0fee3fec38883b9172a13e4a86840706922e2cbb1823d00d111e67fb80672c390ee61518061021203ac5af87e90fda3d44877900516710d26298912301561fb43db8429071611e425341098546018429885510fee1c4408480272df21a6cba14109804e0d2415180eb00c212145ad804f0a6215443f787bb0fda19cc275814b021252342438b5701560ee432a868721a6171c18b97a0821315443f5892f12562d6408496b8890f1f4c1a4448581d60a8c03085310aa21fb47a890ef16420d24495892f0106009a1dcc4f92156414c081838b24810d2607582a300c22d5429885510fe2204c3f590250f8a19cc36085490dc617347fb89390caa2d6435f8ce301ba17d4b15965500d2184c307946e8107020c3ea814b132221acbc584d700ea50da075c0eb09d6009c298854f0fda3fecaf5880682770ee427140eb8a6213ac03082a30a9e1fbc3d587bb0fda3d447fd813b004e03ac877802f06921734af584848693009c29884eb00c20a8c2a787ed1ea204ec07590ef005e13e41968ffb03320cdc0a5854712a225349c79713209a01a45bd810320b2183ca77924906160d248aa897720f103ae19687eb204a0cdc0a5941f1672535421380eb1e41121627c928a8277009c0cc84a90276009c0a5963b1ffa009ca0f8549054613ac01386e300c214c42a787ed1ea23fec167819902b60c9ca36938f00d207ec13486551ada199c017811b092e121c240848512d25c344a844879bfe3a942ce877503f11216193814b258a49248aa43a981ba0e0a09dc10302750d9e0f781eb05fd0cfe895828a827714c40d6813b19850ac63198e6a8547009c1518507004d02869428312804f0ac434e80270a92018405081e10a62055c3d7901d205e072c0c8833f09da044481e91050fda1fbc7fd87bb0e3a4934404956b0caa2d5cb208068867f06442a480610a62278c3f488d9271e1fb4b8989f700d23fec4f9904d035e183c081809f2506117c97542b185621524050903d0fde1c743dd836700c2078401381110dc634d409a910502ae407434a831d249a19cc3e786552f262d52158c0270a92018405081e10a621fa43f68ffb203a278c37188d9209a371cb64833f13ed009e1b380a100c215240f0901d1642055c15881cb0d3a1ebc4ea903d0fde243c4898027121a2cbc4029792804f01844ea854903c204d459a80270f1a4b0469742b1814201841b38b39014201841b389d5207a1fac2a481e12d924e1444b8b3281433fa405081a10d460d2c16482c7069a0ea41948157249256fc86781a126ee0abc43580d70d5a057c2c58d93040a3ddc79e921b02d33c7474c40a181420ea41b3903d0fda05a4158832902ae49247a8854701120c2c68580190042067479080fb059603741c19795019505a681e87ed1ff60444a0587ef0e3a1eec88285310a922bdc7fc831d0ce649348098169019657f432a85c715da019482b84f7177a4a5457743a9814240f43fb871102ae018424281a10d46407486795bf06960d3406182c705924ddc79c86ad01ae0a34435815f065249246c9858b1eee019490d80e907523552242c0a1207a1fb47a88ffb02ae13b41b385470a620ca492482af0616022468580190042067479092cd059603ec06180dd0706032c08988c51b9a19541c58485165a06646e5974b10122ba404f90e7168d121681e87ed1ea237341c588c50caa044c7fd87eb09da14c403084850332372cba588090002027c87396b916851216b5c8b2687070c4c264973529de3d842c58297048a1e2219fc10325d5028605081a1067e3ca4867433f814206842988157067e1fa43f687f71ff61c4479c823d13a10cfe05090cf03423ce43f487eb0fee1c444af40a19fd2028446d89ef0da6055c298833f0322144c28a81cd26d203744f4433f8fd21fb47fd85312e2606b44f3810311e23f9c4f2423daad63d3c63f40a191b61b4c0cc85310a925c4c0508a0d0fd21fb43f78ffb1b9641340d789d10206027c3078fe72ca228141c595f105c24daa050c8db0da6240c34b86d303325c4c2988539271e1fa43f587ed0fde1dec8128ffb0f7641340d781030142416432a84eb0ce6109c9118f5d0d0e186430a82d30b960cfc24381e7047a1d643ae87fd070612143d1490383325c4c29884df0a9e1fb47fd904d09be153c3f5902509ee131c34b84272446184c47889ff243e27f2478c6732e1a0b8484248db8da620bc06548d9823a453a369d09b06ce27844e985310aa21fac3f690251ff6372c4e082ad0ce61a5c3618613084e49744ed4027884240f43f68ffb004d1a560308b39220a2d7a206c061219225521ddcf990da50ee62989277071a261c1dc83bb021610a432b865b08190d9eb7b854906ce1b8c6da83670a920782187c2c1061d1806100830488230644b89436f86de28221b3d6f706cd0e8e32a810306090d9e1d1897306cd059681e87ed1ea23fec3f585310a72120c08988c51b9a)))) (q (q (ReplayFast.packedGroup 6 0x40c0c8880a8477463496e828a809f408c0a797b70d46082411d8f2d21ca013c3028d7a8c03286415189aa8bb73ce46ab86e125e50476272865f023a4dca2e5c64f1b4d152eb9a81fb0616570c9cb43a3aa7a0e8c93b45399a6e37b424a8df68a2b01dca4c450780e64142271c30501f60bfa252c4a509b20f2c40c44a59e8611bc29386828937035406d90d089332904a3c8a1c890f0c6436c44518d3a425a208d09b00d90eee013806c84771a8cb20966721563cb411d804b0775103e17b9602877310ec53a435d89ce126a104c01d0026002c00c8195ab7e52520b2c4ed0282152a09dc4ed028241bc8cc412985e24162084c90d0fdd041e2e6907109d62442077c2631cad036603c922c80f7041c351833701de032c27085310a9e1fb47fd80d90326046c1a48f5121de1fbc3d587b70fd6426c084806100f627844938921124a103c5a3832b029e2d340558809041204ec0818ae91682591c9348f5680f7041c35180ef01961384298854f0fda3d4487787b70212009c03d82411e6e0ab48f081a3168a17d4094832b029e265400889170272201c0559469122904a62a4845080f7032c27085310a9e1fac7c087c501b2436c08386a301de0d243f68f5121de0424094832b029e06541ae91c5020652c4b23807b02c90d7605488e4832b057c46a8209122d059607780bd01961384298854f0fda3fec06c819302363d4487787ef0f561edc08485490902059446788d315c22b7c055813a82cb02a415381948253276c4ec82091381041e07780cb09c214c42a787ed01b2064c1a48f5121de426c08481072296263c5a3410781961384298854f0fda3fec08d8f5121de1fbc3d587b7121224144e98b250156202409d8103100e2c8a077c10716d6032c27085310a9e1fb406c819306923d44877909b021203bc4f08ae9065602a48e282af082103be06584e10a62153c3f58f810f8a036486d8673020e56fc35187ed1ea243bc3f888130fee1c443f787bb0212009c0b2832b029e04a41988ae301de02a4b0f433188e21ce41ae4129820e14c401380cb09c204242a787ed1ea243bc351867302ca0cac0a792492b7e1fc440987f70e221fbc3dd833111aa2b7cb86865519d2578a077cae301520a9c09480ef0b9a12920b2c5492201041e06584e10a62153c3f68f5121de426c06c8109020e0ee424382ad0326059419584108773183c27085310a9e1fb47a883b90ff110460a792491246249c270854f0fde1eac3dd87eb1f0210445a6835d256a2d041898f770cde019494686868823040c51984bf126e201c5a04165820e183c15680cb09c214c42a780d906921fb47a890ef0fde1eac3f587c51f0204248a5867321b6241c48589d3164e0cac0a7924906ba2c8c0b28ff70773471424c8655013e0e2c8ba964086bb053c28a416589c22c8c7fb85cd092a58d41ef41078842032c27085310a9e03641a487ed1ea243bc3f888130fee1c447fd909b0212009c2a493190152372c153893f238a274c07780c30192040c1958065164e56ec9278413020e2c8a06cc0cb09c214c42a787ed1ea243bc84d8109004e2a9c0b286a306ba2a7c06c8a8708223cda06cc027153e14c410480d915410d760b28b6b02ca1a8c08480cb09c214c42a787ed1ea243bc013909b154e19cc3f888130fee1c443f787bb150e0cc605482a7025251fc07741658212032c27085310a9e1fb47a890ef004e426c55386730fee1c443f787bb0fd64094241853900c22a640cc8697084e1e8c9118aa1080e176c3098165135e053c1958331078658a42378a9f018602ac40483b901d10cc691186190ce622a44568f6b09c50826298854f0fe2204c3f687b70a920a9c4c6893e821345bc084419599720dd467241298d0e5194b15410981961384298854f0fda3fec0ca81091919042e145828704123f72084d09b0b9604a44a189470196042c08184e10a62153c3f68ffb032a064c08d87f70e221fbc3d587eb1f0204241988061029e141c57b80a9054e2c5407780c7018a01943748f570f062d9c1ae893a8253040c0848331029e492423c8109029e0cc492485cb0206032c27085310a9e1fdc3888129100e1802094c14f09c214c42a781030fde1eac2e6970d092a0f7c03281288c032bb415780a9054e4f547bb45cb81961384298854f032a1fb47fd8dcb22960424283909b01961384298854f0fde1eac0a783312492040c27082af100e43b45868f770cde1734032928d1fed145627f839a832b06540848507855a032c27085310a9e1fbc3dd83311316527209dc5cd027511e6a639165100e3c720cad09b01961384298854f0fda3fec3fb87111ea204240ad82cf004e065406584e10a62153c28387f70e22042401381030a2a2ad4544867301520a9c077847900ca2aac27f8f0c8a0f032c27085310a9e1fb47fd87f70e223d44084815b059e009c36e85cb032b12641c0850711622ad454480a9054e2c5407781ab00a20652283c4e10a62153c3f787bb0fda3fec3f59025004e01840cc8dcb03562a5c9ee8697084e488c54886132c52141a2e5c0cb02061384298854f0dba1fdc3888109004e145454480a9054e03bc032814f025304a4786451589c214c42a787ef0f761fb47fd87eb204a056c167802700c2372c54b8697029e58ec283d2230c2a186433988a511425ea4271c68d0d0e) (q (ReplayFast.packedGroup 6 0x3640278f0711be1fac03296b90456015453985a50e9a0474af1416981b20226966972b01110346b9a81570546426c0278549147e227c0689337039e1d84b4881b1033e06740e580cb14e213241538335038a14b42e6940d1f424dc402585f50bfe594453c40d1a136152430082a301b2013c51f86ef054e05a41ba80d111563912068c15724925cd46b480d112ca0732102c5ed0539034651f82a7113e151c06181c126725ac404f8a791e324d9c654820104063e24929848f01a105a684d82a3009e28fc2a482a70c02036452e889f02ae4924b9a81c703960ddc29480c3051a4ce446f8d991b362e6c6cf86ff2c6622ac7bd95e4826f0dcc09b40d9a13645bc15780d906521a8c30c854906ee4bcc0ec834b02ae0b94163924902d2433cadf93770d5a21ac0af82050b1505a62a4832906ee076486780c302ae492417292f32b7e013c0b48a2f10f6266c15396b12672291c04f8f1926cd05a6351834b058e0ca40ab924905ca0ddcadf937704563cf4356815f27ee33ac0b440d98c321a8c19494090656013c4d680cb1e161fac06c87c51f02293c43d8a1d21b6292418583c10cea0b1c91680791129036678587ef0f761fb47a886a306160f04163941d0cde1384a35865f02061a1c40395312c964d8c06c432b8c320cac157804f0c7628ba195c2af0c32013c31d8a3f0656032c8f4852d0cbe040cb868807146918ee194814f2492013c1158ca31e7a01fca7a93668c330ca430ac0270a922ea403d82af06570cac0a7804f0be726b492484f9065608ac79e807f211d176e195804f135a0de411589ad09f205d478490ab0d6a152a1b7d41f147d04de09b836e8a974d9c7ec922882530bcc094450381f60c2a1f4cedd07d237e2269c06d149912be35a82fe88f31b7403644518dba1142211cf511ff65d2c2118dcc8707260430e880d0c750ab6156810b09310ab6307947b0931068e44f807b132d0476290851b0b7a4552085c01b001e02e4217404f86522c74b83804f039e176c194933d055a068cb9a830b0706459415f810b0022057ca6f886b23420552085c30b057e54040fd8157062619e49249735132a04740d9847902163bcc8a98a0e8707055c19483130cf2133c1859249055a151c84d8089298a0064010819d1e4203741c180cb095e01b45428a4d11a229f2257c06d135112668aa92f48347013cb8381cf06520ab42ed83a9034619cc0ab924909d63c1c3f587ef0f760e9487681fb22ca54046dc84c9298e2f0c97f9053211e0e64a7e43a582ae4924151854721360c2c0448c330032008407d82cb033a3c8406180dd2d720e0c52496010195068e194815724925c1c0e785db267a0ab415197352136227c1d2909b0546227c0ab92490a8e068c52743a989d60a8c84d8601133a0ae434b87eb204a109c911850313490e966b4899502160c2c87681fb22ca047415f84c908f206cc7bf90532b51068eb0080cb09120c2c044801901f60b2c0ce83a91e4104766b497350a961814a84404fae0e0764027811d0346053c194924921360e94036447983660c121d2c47902ea54020d1c329267a065403d411d809e0ab4b8381d9213604745158a5b150a467c25983a5034629321d2d19f09664fc440e898a834753442e385cd00aa01fc537411d86524cf408e80cb032b13e4254814f24925cd418594d50626008407d82cb01fe134c85594ef094e201c357858b2a1a105400691d8823b0ab4194909b2e0e04740d186731e161fbc3dd87eb204a14b427587fb032a3c2c3f787bb0fda3d44275865f28d61a1c08188070be5068e78587ef0f761fac81284eb055a063c0cac98b0931063e78587ed1ea214b432f946b2e1a040c8ef411d9e161fbc3dd87ed1ea213ac074898b149d03a6296814f0cbe51ac081880714e20c4c3378ff6809f5c1c0ec80e9009e3ce40d181910652053c3518209173e0904b9a933d055a426c08e84f9032a4b1c7968eed013e559432a941d29160a543378613018612bc30c96e32906063c039964b15a6015408196b90c2a171c1d24619870a057c22f8442831f030c04f84f906525cd4b7180732c96015408185c70c2a1a1c25981b70e661cec7fd883d031d185640e881f204a3fec0c7c18f244512be04f83292e6a265c56c96e3290601ccb258bb300aa040cb4285c7103a1c94343967b03550e963928687035612bc46b411d9e72064419491e10482572c15680cb16d62d144ca891f023a25f2027d3bf055a013a0cac14f0c31013e03d84f9029e5c1c27587e9009e1fbc1c2943d0f76599c253866f0caa470c1d240e99e72068c0c883292e0e07640a786a3041247841209735055a426c0748a2b150a226c339899507824b1c7968b451dda522c14a95652dc61954309948300e629f402a97752d0a28cc2e3881d218103a6194970703b2053c15691e11e72068c84d8195277e1a8c99e86730c2a13e4074868f258e18664ca86b5070a599a074c241055a183c9c492c70caa027c14a80c309d60ae43f787f70f761c44343947f01d118562758329029e478412095cb055a032c5b58b451e1626543f7887b111a1eec32f89870d0e23a4445419584825cd4516889f132a0f045a28eed29160a54309948308ae29fa027c07b204613e4194814f2f6e1a8c10495bf06f2013c35a8665047606546bd857704921b44143809f2c96) (ReplayFast.packedGroup 6 0x9c054818d088a11c49a085d31999063602780010152009c2c0857312fa18440c6432b81a2226a0e9c30f009e00040af80110b02008400e8573002e1b840e9978f0ac64f34239861112390c3e184830f126a24641a0832b113e221c441888b2a520d5443d921d171a2102195c30f126a0d04008802100c225741958133066a0b921a0c15f00220e24010858910d63cca19ac11300c2004400b8951010201bc625432b80c2057c1c28011003a13f40e8955f27ca02e44aa8c9912a10c3e18480110042007400b8027113e509c296802709d6221c78591ed0fde220c3dd80bd200a21ea184c69d2aa2057a05dc4210022160400e8573009e184405d86bb27d617bc157828685cb214c0308840850f32a4143800085630aa44434289887e15720e7ce051b5e36143a98d8a828f0a249948000822b12e41ab8f1a821304249b740bd8ce6429a044d249203d020e3168a7a80d318e4755400181060184034909b01060224000806c8113020c030830e80030df4044808300c201a406880bd022a2a540ab800103950456041806100d202f419181b5175102f61728083022a018403480d115ea0cd40e78a9506560b3c05e84a9056102f6041806100d203449c9867324ea2c5c06293f10e4a467c0a38145096e12cca3c88350d2e0d6429f814f02b6066447c88f711f623f429a811b0f6a1bb43bc8341161613fc1cd80bd162202ac205830919650d0619088ee866b020c030806901a202240a781cb152a045457a947506550c2608d96e88113030c08a808300c201a40688af501122a54184939306575da458f43098106018403480d1152a273ca47909b163d0226041806100d2034447c88fd24ca000404442e58106018403480d111f223f419182e524ca0004b8193848003020c030830900010b9608a82370106018403480d115ea06641918a9505ca2c5c1958b1f06b21a5c90388350efa2bf41a0432b9f1219f4a2b92a909b249fa172c08300c201a40688a9515ea0184034909b2a162c7a08ac08300c20452041c37d147a020c17280d100d2077418482b10a5a40dc9bb8a3f23da28c2172c2e5147e0cac47a808285cb0cac1be8a3d066a286c068806920ee26641968da506365a741728a30866b0df451e80d1203a01a4b4e8a3086570df451e830f06fa0cac51b808306c21b8c19a8f4114350cd61be8a3d09d64c3c3f58f81066a28c4823941f13310cd633e94af01050cae195837d147a0cd451a936f0fe2204c1b086e305521a748a495ec866b0df451e80832c52184c49e85f505524c02195c37d061e28f2041c37d147a020c187c0d100d1020e51e93910fd640941878a3f01065054518408394720c3c51f8a3d0656286c0ab93910fde1eec3f587c506c2433c78880c3010628d49bc8407283a133c9f3408382ae0d84788901d10ee21cc0418a2f0ce60c6c852830905610c3e1b08a39147a0cac50d830f223a5db2187c36102ae0aa4a0f81e1061e0a446c5432b88ae5a049218613147e0d4ca998a30861f07840e54309861228f418780d109520782187c309147a03441848a3d061e28dc2978a2f1b3a01a2187c309145e28f4068806903c20c3c518952906dd0c3e6508873219e408c435430980c2009c0348411004e0184034854709120c2427b815722de0c8c187918f15ea56d45888199004e018403488f911fa151c24480ab0a6e11447c390e50cd22c7c081812f0b16455435e8697035617847d28725038226042528b168627092c84c4309804e018403481cf139e2c2c013806100d2114458f916f15ea1a5c339890d019a20dc58b86c30c264432172d191145d0ac6065806900c228ea151c2571c6638e43428e28847b2e240308a76839b009c44241c5921e018443c41b186120d1a0cac32d0459063e0a7832d249105a60b48e67056239a20b4cef10c7218dc77b40e989d6188a06cc5771e4a107a068c3290c2a426c068818f113e22740b480d9009e152418582af29620f040ec9391029e1bbc31d87ed0fde492418981950e9a3d443d58679019603a452782f1040658eca98915514e20194af18d6314f1063e06885491752053c06c80d10362287c43f888302d20c2c15781c524920c4c33786790c7613ac9c885db0fd61fbc0658f810f8a1eec0c790db1482295c11e82bf0406520c14a82050b150716b95897e836303442a48ba9029e19cc275869702d203449c887eb0fee40949f887110d8621b443786130c3a0abc92482a7053a289c1e080c301da24c40328a2507363dda0b4c2af009e0f0406c909b01a205a403d8549038a3764115853103622bdc3f487ed0fde3fec3dd87ab15d241f482689d1020601fc1e78b0c838b5cac25481d88363013c06880d9213605a403d82af061606c454487e90fd63e043e2902521b62bc42a181cd01860a7414a81c50c263e2404d92230d2254320e6c04f055e01ecb598869027a17cc4e141b18a621a5c3fd87e90fd6409421392231522184c2a1829d052e03547c485ef195e54320b4ca3f146212c450d40d181b2013c1b082a32e6a03440b481cf036228c443b899900021a5c78387eb0fde409448682af084e488c51a83a51472184c4ba80dd094906c60ab80d9036207340cf81c5809e0abc4b141b1818605a40e780d90a920a9cb5882af01ba0ea40ab83130cf2057c1e082af0616034492497350546))) (q (q (ReplayFast.packedGroup 6 0x18ea34ad6f90001188eae580008957013c00084ab0c4502de12380b706ca02441a64683805e1734536467997fa30041298bf28cb738446318eb11d6a1e7475b4619a866216412b88bd1d7d0a8e30c964f0546193e74b86851da118eea8f94330f7e095469f84951c5d188e30680ca8c233cbc3084619ac9e1d1c72243918e920e4230ac1fb064a0bf2306d4330f7e098c6b08ebf092a3b6a300c04f0be600022ffcec91bde098472b45f39b5e35fc1308d8a811317b4158401180220222189c01106250476008811c8bd30044a744499802212622edc0112905126e008849a894b004425245cb80225b8a202c011080916fe00886d68b17004434140a78022029a2c4c01110090d460088350836700440d9458780221eb22c0c0110c1915f600889928af70044622457580225e2a2b9c01116c912d600884b48973004444844b780224b8a259c011237d12c600886a4891700447d1445180222652217c0112a5910460089080881b0044916440b8022555a1e7c0112cbd0ea600894f0874b0044a79439b802257921c6c0112a110e2600894c2870f00446c94385802249121bec01110650dd600885e886e30044929436f80224dc21b2c0111f5d0d060088cea866300448aa432b8022427a191c0111af50c3e0088f5e861b004440c430980223c62172c0111e250ac6008858a8047004401142418b464b520e6c24100010716167806c83472ae40308a24821330cc2df40e986e237e205fc0e9021202fc48781a310a20c744428027259222da0d1c0e9021202fc0e6810901d222dc05f890f110a20bc3f4895b0fda3fec0e28655283e068a0e2d5ab2155068e08480e9017e259c44287e90fde1eec2758f5d062e5cd208ac06110fd04260e281a30212018405f889d022a21b20e2c06103da07bc0e2887f034257ca0e2c0e9038a068c03095291139074e3f982b883470ac403080e9038a068c436967d03a50ac605f84eb00c203a40e2887f063640a40f7945d0507478400041d3a83e20fa05fc0bf03a5068e33e81ef228d02fe8a280be82174f2c00040bf81d2068c141810b056202fa155c2ab00010ac607481c500c20a84adf887f055b0c6c1b2428381d20a0a085c0e902160a0e4b380611139042e074810b034701b4442410b83da07bc1a3806106aa21fa05fc1a301d2161c0f681eb0aea07bc0e287e502be042c16d86b50cda0634007801b2c7a02fa085c18d03d607b40af85830aea59147a58f85087e042c30841a383a606340f581ed02be15040f78283021225b435982ad1e9613d40d19320855b07ac0f7872e850703a40e281eb03da55e400081ef034625b20e9c0e90fc902fe08580be834700440f581ed02be161c2be85750d6a0ab20c6c1ed03d610bc953800082bf0a0c914800082130714074c1ed009e00040f582af254e013c9ae40bb81921cdca51407ba7120002010c01103da494200ec2f5298a194435e4011804202ec195802101a201ec01080bb0022250400e84a9201e212a00ec4110041004601080bb0022232403d909b132e523c4318017895201b2008c07b0042426c05d804f0002057c008801d002e02dc0c682a7015201b41878cd5196e0374254837501020d8a010c07b070a008407480611172009c49a9417237207449ec812d077503a603d802110de221c0af8543070a122c1c382b1034613e425496670296042443d865509ba074418d866f01d224d20d1c88703a601ea084c2b100f6008443789191106221c0af8543070a122c1c384f90952599c0a5887b0caa137418d95290cde227c07493d91269008601081a300c201ec890807b12de46e41728951021224d20d1c02100f6221c0d181d392de46e4172888b2cc224d20d1d12100f5008601082b10042221c0d1807b070a20c417284a92cce21ec32a88f28043068c33981b500f6004401080610326074c18489350dc6452c497830d282604c417292b712250c3629884eb00c201ec0af83850b1213e4b3384a70caa040c4048ff712aa0cc44a8430980c201ec0af857b0ae61adc38193e512aa174c4a880ab0b9a326a0e9c06100f6057c1c2802103ae07742549667282e1adc9fb86550206545c20689512b361ca20d1c96900c2227a05ec43f0ac902ee41d807b817a018405d81d3061201ec49a88b912d225748a5882f125e4644489407b817a02ec0e983090196068c03d88c90326013c00080a91e9a247c191804f00020a9c800894106b2172a05ec0bb03a60c240088021003a005c44f942710de226c29684eb0ff63c2c44187ef01a21eec44380bd061902ee0af83850022008400e857b0ae6005c1a0847308ea174c05d9427111a222c9b1838d06dd02ee030815f068211d4239837d12a225ac37080ba86fb01842b9857b02be0d0423a85d308e61c0c1c285cd06de4f8c02780010dc202a4673436f9b7a156c777434183a61f04ad7829305220e241a088b900c221ba1a0c3090f8256bc148836f00c20d0444f436fab5e074c3e0829305220e24008802112ba0dbc099837c8713004400e804f00021b8405b95c686fb221c0eb82e5022634ba1b7c7c12b5e0a441c2857b0ae64cbc39c85d312a217347338ee9054e4f8c000860f1b910d061b0806106ae0ac47314335adde48a41ba90b2861f1f4c0af41d382be0e140088389003a15ec2b9830f009e00040e980b70656) (ReplayFast.packedGroup 6 0xabc02795f526a61a149ac837302cd23de31b8eca91eb17c402748f38d665432197c04f065e082a31dc281009e4c0c02680490c76032a478c0ff01f20c0245ec365012a0dbc45e81a691df2e6c64f4899959e013a437c7d30531171633f91b10b89125e3a9849690b7216c7e3486790ce1ad4157804f0cf20a0461388670aa20abc140804304a521667d296db0a731ac47e342538502527c140804f01960ecca19885904a614e2433c2af02bd02de35180b690ab0ff411383fa908b3a5c12e8cc0901b123c07c87648f7b0bc4a6246c997c62f4424a8bea8d8f0f2c06d8468814b0a3496980a480c7131c26580628ceb45ec567457b90ce31ea2a8c7a50d623c12282c5e519c6169cb6d4453838e290a1abc35729f10da621f8ace86c3071c0368a4286af44c488c95c686a7034426942c78bce5b6a0e3c061038e29348a282c6838f018416381c7143a0d4c34e867d0f5e52bc309845714910d4e03082c70d3a071c50e8361113e0d4c921955114910b1e03082c7149e071c50e83610a921b8c14d42c780c2293c0e38a1d058e06f452442c780c229340e38a1d149e0d8415482c72b22227a163c6a306d2114c30980610552071c50e8a4f06ae20c44cd832d0cea507418584d7058e29ec2068a47159e01e405688990f7a3362229c3690d46018415481c7143a293c1ab80bf0d925dc440683172c5a291c2098831133650740a797b72492133c26b83090af63d9c53d866b0522222a1b4c2a9039a018452781c7143a02fc418899b055613f433a832d283a1adc185838906ca08ec43741c780c2071c86780c306d2293c229899b1fd629349c887eb2d722734524445380c20da452781c7219e030c18f93771b6e29221b4c1c7219e068479441c786d2324c0e3836103c2507c1b4c06106c2227c52782a906d23c84a2a831710890da61b0889f00c2293c15480dd10aa29220e3c06102ae0d8480e81cb113e030c06e8a49038e293c1aa86c70c3a5ae441c87eb0f96114c8ea92bd0a0a2914523855122f629320e3c157038e14a41b481ca8de31bc410a42cb89c60b2a06cc51f01b10c4e0f6831285a70b3c92a42ad86aa0ab2014c2d300511e6e05f8330811307b404440eb866603aa142c79b05090a06953828086cf0d9c05f46adab7e0c3c1a586ad05920ac2474c1ef0c9a0ac22c0c5830b0113a602784e88ffb123c3fe45898d3a16222fdc14106ae17ecabe428ba6ce0a2a472cb7d00c229aa46fcbfd1802095c60f48db82660c0a46cc02f14b1232605a88c891af0bc43a648d59e0a1e1a469cbf3183e0984600425b97fa307c12d8bf2919f016401048c983fa0a2a165d255059625b2462cc6b18b6098462948bd81fe0c02380c60f08950d3e1b2834e8bd7130c38040898b76022222dc45b0bd522e678280b8915b3be431a8efa915722ac4568e4b1c820b4c6a448ad915a22c41698d4b0c66351a458ce490c663932456ce430c6638fa455c8ab0c6a18e46ba8e8b05a63aa2455cea711560b4c6b986371af122ae74486371d1922a60ba81e08d37151c34d445d8a8611720e9c4eb0636074a452c1250045228603089aa83e700ac0f9489f94820184590489da7c231f40708cb891372d740308a5a912f093c0d0858a912b06841a6489194e2187453546418c824d8415c44b38b8a0ac224bc7bf088509c6804849682ab055c2448405096621ac2ba852920e6454c2ad815504a217848fb863084a30a7414f878504e102de12880b68c230944308461584a2568a000c61500012236a7680008ad309442b4423b847600022f4c5e90001152e128854a9117094469545cb8b96000219fc33f00010ee61dc800084130824000404f809e00020b6c25102d9221e128935c848f094412345bf84a216fa42dc25110b5205640a8000854b0944152488384a22ca243fc251209d21ee1288d6a814b0944052435186a200020d9c1b300010e9e1d380008c4f189c00044e989d20002134c26900012136426800090f3285c00048779ada0002439ca29000112d625a800090df2d14000486da58a0002431c25123e9214e12893c890970944ad2484184a2465a41fc251254520ee12893269067094461d481984a24fd23c3c2510f0d202e1288fc8900f0944afd480584a237623ffc25127f51ff612889848f0b09443c247f384a2328a3f2c25129751f8e1288c9c8927124c000445188a200023eac2511fad1f4e12889c48f830944bbe47bf84a246923d6d0e700011e8ebb180008f1b09447b745ef84a217ba3c4d48b00011e0e128957a8ef7094493d43a5874a00023bcc25128cd1b7e36f80008eeb5404000438d871a00023b0d16500011d4e12894968e9b0944a64474784a24aba39cc25129811cde12891ae87130e240004703a886000237fc251287d1ba612891408daf094494c46d38fc60002368c2511f111b0e128874c8d6f3ce400042e585ca0002303c60700011816302800084ff09fc000427b84f600020fec1fd0001081e103800084170944105427384e6000213cc279000109de13b8000816b02d4000426d84da0002138c271000109be1378000848b0914000424984920002121c243000102ce059800083f707ec000424f84a2093a145c28b00010a16142800083ff07fc000428185020002352d6410001183e30780008d37055c8c744998932000234cc2f305e2)) (q (ReplayFast.packedGroup 6 0x8e65d68d8a82cf36bc6c58263192d015693e917b1f2d004602a80ff026e004402281ef011e008c123804e80ab0044027813702ce1ad446b949f088244642d593c50196119c42c401182ce013c09b83230f7e07bc2d586b1057a257416086b511ae12b419480cb182e0ddc22284130ea600fc00686dd0dc233a40688011070e015409e814f047211e40e289a91fda2a1223cca4d16962d4c4ef811318ed0dde7a484d100210c8e8b782c085df10dc21d87652a1a01d490642c1809e04dc15e81670d6207bc19487e500161d4c30183cf24924f142688784857b013c157813702ce1ad430b83731212544430186b10b5618ec3a982bd0eca03fc1608323012a0a5215ec04f12e21a640654137855e04dc48c81370d6a0abc30082af009e0dcc3f94137857a04dc43382ef009e25740b38489055e110421b93c30d6214aa177c2bd20a60bbc1b983c085df04dc0b382bd09aa0abc027847905de0dda23cc4410be10bbe25680fb05de3f042f842bd826e059c23c844108720af406584d5009e219c7ea834512ba2f843fe852b2b521b2223cc2bd055e23d215ec4d50dc204dc027837310ce11e415e830488f304d474c80d108f2293226ac1370d6204dc0b3895f09aa0abc02793c304be1b847a487652cce23d41b98539286a0c1229cc0cb055e013cafa80d1055e013c32f8a4d054e02a465c44d5826e257c0b384390a723f540488345196a25947e384d512c525962688963809e05b443d818706e6062a29cc16712be0abc0278c270cf214e24afc04f10ce2576294851d0a460d0c3c2488b812247ea15ed347057a1f92130c2611db504de02781371115256e1718d4284c337dc1308e5e91170abc445804e92ab024443d4951825613e42834949807e1d4a259c4cd091a12ca4a3cf250561235612a88d491d7108477148b3933e009c4fc48a5914a066445948a591d62882095c12b1149251602285a50415250e07c931e928305440a59262927f0c6c18e899e88c318c42a184610a5524f666a82631db91b2e6ae8def059e1b2c1718f8b1d990c4e0d082c306260d32142c097011a0a1249dc147050e1b5c155493981363dca205c40b06fa1934aa949378526217249ac6650cc2063c15848ad915a39ba46dc65504d121b6436860f22e9007e0f7800f003e236a498ce3904b2334a497ce4505aa38f2493cf2d003924960f581ed02bd248ea90852a92433cc482285e10655247e2ed9493004524766b482e492331ad414549178db65242483c0a9120d24560c7879a8bdf1a8c2f74913922630ca488c1df0ac9243e2948784920f02b4530490583ba1592481cd151a0a31243ce8d10879b0f34a1b4845908a38a247ec1dd0a1520660f0850a8ed73b447718ebe8e9b357470a8d131d9a37bc8418eca8e5f37c475e8ed51abe424cb6a4683851e051a2b4c5690cf2216a2f5c72f29c1145e72a8c5b1cb23b8c70344258bda17840af437b80b2008a17dc19b0d2e145ca3c42f780e6008a12ac21905f609e410d821704aa0bdc2f5425585f6086c8138255042e122403a8f97182a2edc3b58c1b07ae280217dc2fb04aa122403a8f970a3e11241bd874d1032086c212855b09121a0c5f444258912147c224842506f5206617d82550912147c03a8f9708920dec240874d97a62f1217dc4cf09a2085c13d82fb0432085c3b58217043217ac12a848911f90bee805874c84ab1224247825505f6095424480751f2e20641798466903309546198217091201d47cb81eb0a46134423385af00210cbe40c827885f70124178813885ef1b5c89a4255842e42f203ac32f04aa0bec03a85b1091a0bda17dc075091216c424681fb0cd909561978075091249f40f5851f091e130c17d82550c1e111c28a85ca84ab13342618403120601d4026848924fa147c247821900ee01fc12a80211046111c35a855d12290bee197807507e2240c268890705f63d5c03a848924fa10f423b82ed055e2412483c48900ea16c4b244903891212349ab432fa1b2087c03a804d0b624364197848924fa133426189030f7e0ccc10e89070805240e03a848924fa1484352486f89a243b217bc5cf043609547c98089122109562448bfd11be0ecc12a4075921e01d417b82f1217901d6437890300ea2b3c13c486f9206245c02280751232237c43185ab10dd24660fd890e922f01d49b24903921e0bb426184cd1206243c10c82ec921f12342449227215a243c244821d122e119c0864917838e0c6c607490f8986133420085a5091a122433690ad09a2243c7ab848908ce1dac47e49138a4614841a6490f8986133410f84009207086c200407580ea240c23b851f091e1334261890f0892244c200803f0432095403f8077043a2ff40108915920a148c268934906ed244e10d825517fa173c7c9490f80ea240c21f890f0436242a488cc1f221e3002487c903087e01d426684c308020864485c82311bd24265fe8255977e095460040758a3e01d4307844880eb07ac24784cd09a2130c2e5890900ea1004485821f1ead242e244848f03f64c7a484c04f1206241e23b890583c22f7a481c4cd09860ff411083fa91fb032c4fb8061134d23ee244964891f338cc12a8e58913334fc12c8d368d331a641404167855e013c0b388990fa60a5a44cc5ab02ce2264157828082cf52cc2f38899009e09d4b6d859f0b4e) (ReplayFast.packedGroup 6 0x31ac10c868283e705ec66780311db203841488d1682f70a14635837702f607cc10d839083e70a14635837702f6386474b805300623b641478e3503ca307c6108df3046200ac2dd82911a2e022c9d18ec90e961d446e2873f1d7e166c1c0859d1db61bb40fc85a101e20b3c16e835f1f1602fc6b0830f107505ee70c8e9700a609e46f9820d0e961cfc0f981f7059e500c16e835f1d7e3584251817a86ef08941428c6b042e37cc70c8ed106ee0e46567828518d63864210876b087a3b221bbd7b923a10a1676e82ab183e308411182270c9e3b6c0fac6af1e0a05b2018cec9050a31ac0fa8e5b01ce333c0728d170062011437481f51cb60a1463586130062039c6678273052d0a1601881f50c2608841bb41f5806207d410c8c6a83eb36bc01881f504da0a1475f8737199e0a341c842858062086c7688e1911d600c40fa82af0436085c0f586130c9e3b74a278edb208611f437185af051a0f0cb5f832b28e107d60188e351b5e0abc10b821904363a5c6358ed11c32014c0fa93b10ea21bec14283af1d7e0f5cbc1864f1ac21b5c76d43af806201342d887bf10060ebcbc18d61025a1baa142c0311c6a08646358e1927621d2c3ab81f50436085c2ee84210ed61efc21e8ccf010e0a1411f439181c2345a142c03128820bcc29c41f5806209e47ce8087199d00c676480311be607d40af828b1c3216e41428c6b0fc65cdc75f93a903ed0a1670c8daf006207d4142828b02be3b246f98c1f184200ac9d8854b0e960e4443d873f1d7e3584b6a859d1db607e416782d71d06091c2c981c1068b2b3c3ff836b068a3e2a2c9c28b273224f44458473159d152e0fa828b1d9237cc9d88fcb0a9507d66f981f518d600ac7648031051a38640a393b1011a1d2c39f854b07223afc2ce81f90b8a37cc0fa8c6b006238649d8874b0e7e3b2414681470a960e443a886fb1c6a17742dc8ebf07021e6439f80530056078c1128ed10b265b4c3b583d710ca14cc3ef80710ce231321c8c43d008e218a0fac6ad0062088c74b87411d9237cc0fa828d1c32051c107808d00760bac3a5843d0e7e185c75f41f59be6164c01882231d2e1d040fa873d051a38641c88e348e8301646f982cf06be0b7405f8d61007a03ec010837b028d17163a08e968063345c2e28e5b00620394635474185ba21ec6b046eba89e07822a5d1d103ee3b446e28ebe80633b24018803b0b8a057c0488d171be6386402b939d0e961cfc2a581f71b1a3afa2a5c54b0b8b00c468b85c504de38d47e987590dd6259a356c2271da1171630985c518d61ab411392a48d5b171463580311a2e37cc56787c10446108475f8e970072167470c93a51d0a1d2c16782dd06be1e646b0817b092233fa2e2c0311a2e37cc01586ad0ffe2b3c2108ec90b8a1f047688ebf2d2e25c43cb45c59c324e943a5873f0f3237142e28ebf1ac2167467f804303f2124496146ad84de38d47e987590e82474476881f71d7e371476445c5844a371474b8e191d7e0b74ac040319a2e333c764896d0516089c667896d12d23afc1c08df31da2164c6678031010a051c14581e30c26386402b93a51d0a1d2c16786e701e2088c74b940305ba0d7c6b08f8b007a0d0c1a285c50d5a10340398665231525a6145896912de088c63549718e92259a4b7c0e1199d25a66f98ed10b26333c018896912db0384635496b87a24f6a4b4ce971be60fc470c8e8505ba500c9ed8d6092cf4e9470c49658b4223a24b1c3310d79257e7cc927d0fe63eca1d7c3d107ae0ebc75f4947904601144a0c6e9052924f61578e5b054e013a26ac4d51db5240617a8343068a3d2247cc1dd0be123d6613867910752376048808f184e19e47e3482ba78e54323b9cbf3182a2f34611958f17f11c4e0ee95c48cef20ac6844567805a0b8470b80530ace3b542cc871302b605846af887b159e4d1c21084910cee0832389c2e11c2e159c76a80530e260bc44118e81041a1d2c3b3933b056d1c4e1708e170ace3b540298317005a0e2c1678d5f092a1dcc090939f0e251dce170830112e200ba2b3c2cf0dae0bcc6af8e81005305842b387130ee600a4030832085c3011488c894504161efc2b888dd043231a447a86e91a2900de170803691eb3af470b8053005a0e047b28e171c66022c76885d903ca4e8c3a587570dce08fc0788337059a3eaa46ec94522323b4472c8257104638ca445c1dd0be50dce1b994b290cf0504480437b807602341bd48598c9219b23fec7fd1dfe3bf431a8e7088b710d422d46ff8da21efc335844901221bfa3fecf011ce618cc31c8e748af315e42b883310d491fce2648d708e6f10f4023873687d30fa43a9c55b0a151b269f381d68d3303fc295441f86521bbc09b830a877f075c244854127fa1af434c950d1f4a1d9436493fd2a32012c35e85a9075e5b6c2a084f509120efc05f89a31282251a1dfc69527fa54640258541024e05540ab801b077e107a364d3fd2a32012c6b4923323e2161234cd3fd2a32012c9f683252a3203e41b393fd009615040eb93ed0626055231dc93d1cc118de2d083748c2f00e4b69460198125d9c6038633181514e63278eda89ab397c1318cd288f3198433282b088cf3b1c31c8e56870f500446e43779cb63b4431b8ed8864723e466642ef860602fa160c0450aa10af604d800b0a560bbc03a847f1115))))) (q (q (q (ReplayFast.packedGroup 6 0x1572144c03b007e0a2a05ec01101790a160d0878484c70a2c30a815e83bb00440ee425b817e1012123c01103ae35fa11eccd50f665142041c3c9010508160088a61004e08f20fbc0112b7907ce0f9891926b107ce10281f703e5080600881dd047107de008820503ee19a410082f90b5e063435a86e3014e1b44224844707620fbc1f88232840b00440fb8201278e571c31d86b3000630a43c28011031a0c4c125817b217507de00885af031a1dec01f81f7040a201426480030d6a1b8c3308c890dfd08163bd803f00061efc0fb85af0d6a112437f866d0c9a43320fbc35703e71ad4143401f802207ac0f6801e8023004420f41d983b236d20edd271079a04aa09bc7ff2b510346359852a809f47f441940118dde013c15789470dc2004200cc0d11d910046008916f0031032e354892080230abc19483790652004400c82870652032c1a1830a81970064351804f0f7e0d2c09b95f7019504de1e088048197013c0658f7b0c1903be131803081a303bc665401983b604dc02786ef0dba0abc06880190402081409b86ef0dba034400c8201055e013c0f981f68033006426941f783b604dc02794890d86454c37794b306e60abc10082f1057e07dc1e084ab20b234840ec420592820a1a0fbc925096d07ce37482050c2904de37783730032076c09b81f305fa426c1a941f3855e057c0278955051500660ed86ef009e0abc1b9801902be0a2c09b89550bd500661b982af127a0b3c02787bf03e6082c3bd857103ee5314166884100320a1cb2782eb0c321e0c06541f7859e07cc105856f0ef607dc30a964f125e095c71482d51c4d07de7d484d5125e0b541318cbe83e70b3c005800d008a01241438fa9049e15fc166951b04c61cc20f7ce611a4e33520edc6ef06e60046008830a82670cc418486ba81ab035400f81c50dde0dcc00884ae81ab0cac00f40bd9702009c52f401f838a07cc00f80bd0dc60354075d6f71209035600f80bd03ee1ad43048603038a07cc21f86e3278a221c1af848d0aa203ac0f08daa817b07dc0ed933103e5007e00f81c5017a1f742ae40bd803e07dc19a81f2803f07dc0f980bd03ee1ac406a86db0d6a07140f78281048e007c1118bc305fe138c144855f03a20efc099401f848e07bc0fb86b101aa1b6c35a81c5003e149c0ce84450096096c09983bf015d096e19988ae803f1b6c0fb86b503e607bc37281c5278a1ac43b283af01aa180c5e3801f064a055c92483ce848f07dc35a8253038907be0f981f70d62035435a81c5278a1ffc129883b050a074481340d584b607bc06a81f3048e4e6414f425b83e607bc37280d503ee1ac435a8603038a4f141928367079e096c20b852b012a0a7a144c4fd09ea3c0a12dc67f053e544c06f41ef83de07cc06a86db03ee180c31885c1038a0c94a6b81d70ac907be36d80d503ee180c31885c1038a21bc0f981c5278a07dc21c86b10ffe14ac7829035034d035614481f70d621ad43048603038a07cc316825b0ffe0bbc7b3829101aa19e447a90c703de0ac4acf81a685df4f1435887ff0db61ad430184c709b2135c26684611e0a20ec18181a7058a16fa12dc4730826071412d8280851311cc0fb86b1038a07ccb7a8a7b099a0f2423180d5269a4f143ff883b034e567c2df425b852211a426c887483ef07dc0e281f305121b8c34e86bd0cce198c9e2825b028e3c1417786e286bf0c6417b42ef910e1e9418c8487294e4c72144c1f703e642cc2ad870e84a70c9418241f7adde07ca0e2c289038a0d7c35d82ef03ee094c0f98377112a19621bbd3311856000c614822310763f1c69d80ff0eb50a260e2835f26a21ae435d81f704a607cc2a088fb266210fc21c82891076158c3ff84fd2d8a1b247c5435f83e607140fb86a30d3e5bbc99886b322da1ffc1664335887e4cc2177c2ef038b07dc0f9835f0d6a1ac40e28391054e377c4ad90ae838b094c0f98377039e07dc19a835f0d6a088c11283e7088210e4371832d0a9207141d787ff026a0b6c2a583ff0a71152e0fb825303ae244c9f386ca8a73215c4388a6c87ef59c427d885f0c610f9e0f9833526990ebe9fe86e2872323d4140437786be1ad419a929f03ed0d7e0f9870f066b07cc19a855b06be42ca1b0c0310e163b8c38d435f83e60cd405ec55b01790cd6129835e80bb0f2402e41f784a60cd40fb835f839e1b8a0fbc25303ee0cd612981cf0a920d820fbc1f70cb1094e12981f32662094c0ed832a84a70cac0f986b5055e1ac414088dd10f6094a195c33503e5073e84d81ce85df53e40f941cf839e0bbc14081f302be1a7446e85450ad246ec38941cf85de057c0f9869d192644f435a81f7050223d474c81cf065a0782177c69d0a8a02fc0f995d7228a3f843d7941f0c56588c48881df21661ad4184848d19d2216a0f7c1ef05dd0bde195885c850b3e14aae95a883ef114c0e38027166d07ce30782ab02bd070e8d4813282f750e417b4151995a0974701403182f6249472d893d289e00c468b80e501c631ac6d78ccf007607840ee817300e60c32018c0311db20a4c76480311db2513c960817b050e10f470c808d08be11fc210893d124a070c3b58c6b06f64e2c0a8819d00fe5b7a0e1cec900623b64a278edd258210d422f847f127a307c61085bb07ce0fdc6d781dd0382070c3668f6082f705ec0188ed903e6) (q (ReplayFast.packedGroup 6 0x103e6338e5701ce332a17cc2f9081d0b1e2cf82c69057395c31a8eca9043048c1939573057e500240ccc1b0c723002406c3d71ca9201631a86331cb11f766368ec107ae3b4a3e6cc571c260f5c70b47c39f0a01523dad17b0f674bb405e4793925e393a225c077017909ee13d844a8f170f0c05e4783a8ca1a1a3bec5c70b9a238405e476b813e21e23b4c4fb01791d76b6680bc8a730a4c1488280875f29fc0308538802300441d747598022222a3a0c01111f11cc6008890481d70044075471b802220aa364c0110d911c4e00888a48e17004449f4705802222ca37fc01127751bbe00889068ddb004440c46eb802223f2229c01108a51b8e00888a88dc3004444d41a38022068a284c0110a111b76008889e8d9700449c646ad802224ca2b5c0110ad51aa600888b48b6b00442da468380221f0a33cc0110f99187e008861e82bb00440ae46598022457a327c0111fc518ae00889888c4f004473246198022539230bc0112755183600889568b8b004444245bf802222da2c9c01112c1075e00881d683bf00440ef4573802221422b7c011171515a60088ab88ac700445c445518022254a2a5c01114c514e60088b9089ab00444fa44d380222aea25cc011171d12de00889f6896300445c944af802227ca255c01113f1121e00889fa88c700445284461802224b2222c0111251109e0088b56884700444f1441f802224aa1f5c01114cd0f9e0088a60879f00444cf43cd802229a21e0c01113a90efe00886e287230044510438d80222af21bcc01115510dde0088ac086e7004454d435f802226ca1acc01116710d5e0088b96869f00445af42c5858a0d3a1a9c01100ea4f1c3b2434b9cee3f1203ac48900ea3e5a129c1fb04a50cd6325865106010ca642b830387fe02f20ddc01114ae01845ac419b833606ea17fc5250d750b5603f80bc855b0044a0f818f0dc617a214dd17b0179081eb4d89170db6169c25841e99ad2055c19287610eea238c155845124921324144838d211e3c7431341e180225b820e4c1fb0469071e008878b039105162e680bc826f173476b40bd802204dc05e806114e2071c0a281c7065202f409b806114e24e443f58f810f8a1a743d795510c2658bc17f41c7826e02f4030914514e105164619037060504de0088673017a04dc0f083290a8205140308a53282a0aa441e82ad0f26114cbb789a109fa56240e388c3037a26c48ce82ff03f604f4aaf82ab0ec20cfc5ee859f29b9071e0f08329017a01844448572828b004409b80bd203a2c3c4614137817a071c00880bd026e3a744614137817a01840a2813714a5078605e8549038d051605e81c7028a074400880bd1d0e230a0a2c0bd00c22684b7580bc826f02f415486a303421b0405e806123264ddc44a828d0526224472e411b8db6205205ec011017a152452f81e100da004416a8011026e230c14d84a916fe139452f853509060b3c0c981e1170619cc29e894f12960d649f887f5233a51e434b82fb0e4a03140638145106a046c6e586ed0efa1d743b482072b3a07a48da42078b8e1d8209bc011017a25341038573026d081e00881e1017a15240368a5e826f004409b900516a904de00881e117061a5c09b923105fe037419a9384826f004409b81e11706297c4f880bd106a081c5bf84f5069507868a280bd802207841948a5f017a230c3f487ed1ff625341a98b830dc6452c5aa86a321862cbc4178b7f0c3e13e40c78f7d0e0a17a21a9d41f03c10cd6008869714be27c414d8ab703c204dc19a85570696109c91182ff0c2603748c9852708de135c471434b8022297c4f8829b156e055c09b8835064a49241038b7f211e19a4312420780223d447fd86970a7a066429a8206866b004434b853d0332489419a8b7f106a14d47fd8f51040f108cba58dcb1b9a2dec04f838b10d904de008829b156e07844f88a5f026e156c1038b7f090614d436d8b830a7a40145aa81990d2e0cd441a8ffb0f6a108cba58dcb080e2dec04f860f088d0cd634b842724465d5c17f420780220a6c55b81e1040e0b568c88b54840f00444a683372dee150416a413780220a6c55b81e1129a04dcae6812f080904de0088a5f13e20a6c55b894d16fe044c09b84050eea0024103921b008200ec6918c8117ce34b209bc0a91a5204dc64b429b80220a6c5aa89f114be0d2c19a8b7e869700440f086a314be27c44a680cb170619cc1a586bd0a82122427a90532a32012c1f5880d22164bdc1be84b8869700440a0865506962dfc3348b2f0222595a1a5c011066b14d4433960881971b6c48b969b0b4e032a14dc01103c227c4a4791451705078600889f114be0ca405e8531118607845aa87fb17061a7419495510f5e40f417f86132d0a1faa0f0c01113e202f4461832914be456cb0441c783c2018419481c70536294a0e3c06106aa2a34a94852d038e12a4536429b8022078419484eb0d821b8c15c87eb066a0a6c4614335939a5d0c061833483c300441a580610652294c4d081e120ee4074461434bad3a0ca219ad6b905fd0ca6008832917010cce0fd832b85560a2a194c06114dd0c0e03082ff06521fac1818a710cfa1fdc3c9941f11c6518484a432980c24e44537430380c24094b5c88210186433c52942ff8022239217ec01103c10bbe2ad8c7085ab19a4ae6812f02ab049c0aa42af8db6) (ReplayFast.packedGroup 6 0x389c12e8cbe81d7000c044800900620a3c1468063024e03ac0708cd1195a4ec43a5873f0bfa18cc666821b044a0fbc652842b00563a1416e859b190a4f6c66940eb8006022400480eb0e59049e0018089001200c4620826518a603ae3df821701d2013e179830a8007000c0448acf087a011c0048f650e1d000e567843d0112011c0f5821b0b62125c001804f01d619d42ac8fc506622352075c04f00062b3c21e85b101121efc10d81eb01d21fcc1df866306322172027c7bf1f2e013c33480e8809f3e5c00187bf159e10f404482170f861564094830a80072b3c0018f2f009e3e5a074c00901af210435f40d399a209946fa40af8b9a182a004c0890576002424482010b5202bc2a2869d01a60a4436a86d90d6a1b6c26484db20b2012c07480bf0f7e0bdc3988fa501ae06742ba40e98d3a022414886d50db612a407582fd03d606c2069c0af001208041b180d3095219a4b4d82fc81a7073c057c2bb001208042d480af06c6095c3e996db01a617943df80e9109d034e39c86cb095219a417e81d72b9a034c0258154815f022415d80090402069c2548669049a57340258127064a0d9c43581d7192e02bc5cd41b19b56126cb8f41a7852212242d480bf0f7e0714105883f2db64cc419885e51f4a1ad437f80950f7e1bdc10581c5017e12242a484f51f76546403683a106de03e4229891f01ae017c2b581a7063606c42c742d7a69a156c2b240e98af6067c07092051962156c07441cf857608042d487bf039e213c2bd87d32db6067c2f292050db64cc215dc2010b52022414692ab04af10ec0314009840216a404480091f2e0eac21d80d5051a018e633819f1a25009670182591959002610085a901120f44031843b07de20fc39c96db255657fc936927d0c160cc42f286e5109e00240058025041614ac12b8ca501c215ec6bf81c11bae037c109805308ea1d440ef86fb02b601c212bc0892556095c64280892556182c4278cad04261d2c998873f0d6a5b5449842afa40a0d8c2ad933084af182c427889904b2095c71c82618d6a4cc212bc2592daa1cf43a482131c05082e5e08bff04b22fda031c26100c6095c3588437196a08046d586cb05761d940f685e704c5018e130839d086e0804044806304160a349a6420b9b56095c358851d0a4603540f6878506ca5c2436440638b52098412b86b1073a0804031820a833f038466540638112086c10b81eb04ae1ad4478806306960e6a031c6030112067c0318514833f02240118095033e0d8c0ee84fb055e0fda031c29100c50aee1a986e50ec9098e266848d0682100a130c2010b520224955927d2699095eb6680028403011c22085a90766214c175808f012620fc198871a811b100405e404380860ca2044c61b01120da4100408984ae0234044890b0401095e1538c02811b08040448045011a2494567878710461ba4210843d1e0a09842d282570b9e0cc212bc0310402023421e82570cee039472a85950702388c2ec81e7011210841308945043e381c2d28051124a098c19a83750531098e2d286d705e2397c71e8645041a1d2c3ef85b30ba50986153851681130a9c100808d02be1cdc6ef8091118a00c47038263017a01bc406887b1a8608ac04482e305ae0984afc857f0c86193439e86151c7a1c8c19b82ba85c7505c7cf82fd0be509862d083250cd902266a18ddf04c212b4a1982e3005e350c6ef802b02be00c4afc873d0e861d2438b81212d8e50cc71e85a10c9a02249d88e5c85af16846ef82cf05ae435471e426387a200c46ef8597118a00ac100808d02be1cdc72a809111a62494567888310f6010c2108fe708ee17442e783930eb2258c3cf93e70e8a098c5e581f8892f14649e28496811b0804058808d0f0e17fa30dc2a71cad159e382835e84af316c12b8c5888cb1a14722445b917a082a1b0c5ab0bce093c3c2800b278a082a1aac27526b109361df800284030d84232840f049a0d5421983610ace186c397845b2a2208e435882011e91116e2f3809708b6093a397c55b28a61cae0738c9688b74f9c0ee8ba686ab103c1aa81670ab6186c1438097049a07cc2f786bc86ab11941b0424d8c36116c207872b049a0d5448b847d01ba07740b34355854e32dc72980a90dde4cb41aa84f0849b0934143472b8c36116c1438097081e093c1538d8b28a611f40ee89cd05f9116e22d82810bce33bcb6d445b86c2116c2b3cc0101ce2efa22dc40f0b560d8430d82752a225b6c22d8fa50ace32dc5cd945304030704100456781ce325c0e0855b0401116e13a95c686c30a9c62d4043845e1ffc5678435084209f401887c106c20a3c7b28025008609fc60e8c691836385c7698df11abe1cbc9d885970e961cfc0fc82cf05ae3a049108f8a86c31cac1b0873486db060412a8279008a116c4008823011e0db222fc5671d790db6374836d0ab6071c0ee445b887e4cfc358922a84ff18cc6368e1b0f3a3b020c0c851045e0114139827f0062060472c8e071c4616dc2ec8fad1a120234b9b885701710606428822f04fe00c4402881903d618e460e8c6901ca36b468a855b011a117c960845b08fe10f417e81dd046607fc0c081c12d860dc2428c2a710a1215e210851690a32b3c210843d0a2d21061df883b8d3a1af2402c8051cba18e4769480d98b6203472c483385fa059a417d3c30a55))) (q (ReplayFast.packedGroup 6 0x1d5c3cc823f066e0ce4015880b1cf900ae3ce88651c121ef432e402981120024014828f004900a6004800300860024014809100060224112802b18ca314c6368c5f18ae00e42ce828d18923a1416e887b189500ae044822500520024001828d006609f40168df51d8234647008e1b005601441068053279d00b6112828d006609f40188091046e027c15085d7006a37b45fb8bf117ea2fcc1338d031bce375c1c0802d0b2a1d7c02885b927621d2c3a787510de221ec38a87770df6190c69b81612f060f4c1ea8037064219c403087b101e6047a01bc09110f60b3c95080370bd500d6112828d006609f401885970056024443d803500a2014c3b98e85044a014c13e80312bf21d1437d809110f62fec69e8e0b2f060f4411288830616488445187e680a7024443d82cf1d3217ac326805305ba2f645eb803680a719346078c11006f1ffc1a28343059900d60158d111a0a343c676859d27620b749e74033812221ec01a8ebb1bde38547658d131aba16744308e8480530024012c0d5159d002601b8009004a00a401980e11a0500ce02b803300a6179c01280370012000c0148c4301120214070828f0b3a018c6828bcd179e343c68c8231041e1f543a584330e7e166c0fc8d1b05a203444ae8d0c80af014c01280370012000c044808501c202b41128d051dc63452029c0370012009401480e10af5009601b80330012000c0148089051a14e437b85e3015a014c12c80251c5e3b8c9d8882d0e96089439f858f0b3609844984053815a02a40518dd5188637b46ed8dd70702177402985b91dc64ec4416874b0ea2089438a87570f321b9c37d858f047e03c419b83391bc6015c03780710fbe0e5c32b93310d6a37da038c599071e37dc7c582f5059e048444c405787265e0c2cc8d3705ea37da01bc089006e31ec1468cb1000633240148ca50b3a078c1c08009188632b40298057199a0f5c2db829119a24ec442385dd0e961d4439f87990fbe1bec0fc886500e219c486f4057801200a46528cad00a600cc044803718f60a3429c8cd10b7208543a5873f044a33042cd826119a500de0018cc9005232942ce80330012310c04480c3033e00dc05e83d7199a167c1128cad1982015c7428cd1051e03543e940578b3e2efc5e082cf05be0b7416880bf19a6321465f864d00ae0a7c2f085bb0561015e48092aa806f02240048051000633240148ca50b3a00cc62183d1006e167c1128cad19821ea41c98395084212443a3887f19a23a1416782df0cda334a01bc009199a00dc02b8796806f00cc0448009000600a46218cc9194a333401b8cd30b4e067c06196970842533cb6d87d30bca0aba01bc59d006e07e439e80578e92084c6564037995a466c3a587990cbe2192019c0290e3e00a400480890066051c070828d0e5900ce0018029006200cc0048089006e0f44652814700620a3c65680d30ede4ec201bc03700063ef201bc02901d6051a019ccc904ca37b2014c089054207c401485f5006609ac3b187d9001232b402981e50006332401683810b56086c10b8ccd1982211c10983d70b6e1644210874b0ea25b6c3cc86fb0baa219403897830fbe14cc32b835c8067022400480290066086c0018089010e1f34001808900de028c05480ad042e03a475e80571a2a3a5471982910fba17749d8874b0eae08fc19b8fab11ae1b0c6af80371da903a60018089042e028c1eb8213010a3444748874b1c5e0a443ab87dd1d62177411f8337067239f436180cf8d0a3b0a043c217015a028c0438e131a0a385c7058291051a5a5c70d8e031c221e5c2ee8755047e0cdc19c86851c121b0c70e40878146014c04380571a2a3a5471982911da617749d8874b0ea21d5c37d823f2f063eac46b8d5e810f014c05680a304263b8c3a58751010a344474887570df638bc14897831d823ac46ad85dd11ae08fc19c8e7c8067038400440298012000c0198089006200a404380851991021e147808719a218cc6664087851a015c070879d1a090216070828d1a21015e070828d1a2900ce10d80888053022410d8003006200cc0a880090f3a00a2019ccc904ba38ba014ce3304ba3332004cc4100123164043884f0efe000c6328089015a086c6348c570b6e00cc624829118da17747ca874b0eae1e6411f833700521a9a019c0890012213c10d8c6918ae16dc0018c650b22085c62f8c41015a316404381e70efe0e04019821100ae1d2c3b387990dce0e5c0428c5d0d4e0adc07a8c6f0dae312a042c4910006319446b8c4b1f4e3dec637402991ae1b0c6258fa718dd00260018c65188200cc5dc8bb7011200a414685e7189200243ea828f18da315c10d822518ce314c62f859d1d0a0b7c16e82d118de312c4808c5c8013000c6328c690b220224620828d1892021401980ad06c6315c004874b0f320e4c1e88c710112000c1948c6918ae00243a88707051a312402b855b08fe113406781b503b900a66208003011200c40148c69051e09fa014c08904ca086c6294009851a466c624400381120024001802901d21dfc146836305de018a074c029000603a415940eb81120a341b180630ab63352074c0e101d200a40018089051a0d8c031855b1a3903a6004803104ba00a40018d87102e156cb0a402980060224004803101d6051c3bf87bf042e0b3c0a8884501d21b5c17996250052) (q (ReplayFast.packedGroup 6 0x24191951f054e1192008c025014a000c35180a3129216ac9e2801104962424885841d2db5004600180a312920094052818d005a00e413a8077004a000c0518949007e1a8c052818d005a00e418981d717be02a49e2821d087610cc0f980a7010a488435c830100224d1203bc003004a02940c680a3129200fc01686a300720c4c0eb80a9001201dc23b82a7017a17346c8407784ea028a01cc0a90006028c4a493c50b5600fc0048025014a06344848323013a173405e847700ee20fc01c40a9804a186a051c025014a4cac0528025050202a4051847d015a037406b40ad814a00943a040a38d46029401282810bce02a4b6d85a701461ae2054c009014a00949a9825f08664f9c3a084770289002601280a5031a000c2cf822104be0a042f380a92db610cc004824b27ce1d04001802508e6032c9c590f9053902a60528025000608849954009814a009400182212786097c0049358814b000c3f180030076009456780d5087e10e4110821d092e30643d282c1011e03441538e508147156c2f8409d85fa08e2043c55b02cd021612582c3004500e61b28fa5007101c60df809c804b021404380710049021e043808501c1021e04280eb00e2021a04ec1c10619021e0428087013a2b3c23e934c813b02740428acf05ad0276042933104fa3b3a042c085015e02dca67809d0c4a088c001409d81de028c04380b708f613ec04292ab0b52027413e81ed040e1504057828d051e1ac42ad80a5019e02a437780ad11da13c2067d4ab000601f45dd80e8816f028c07780af08ee02f42e68d410f69028e07780af010a0a3c05192ab0a82179c14681ed0f6a3b1c2e680bd0c2213ec28a86b1016e092c06983ff04c60d2c21b839d023d028e0f680ef0a8202bc04285e7051a0a3c04386090b52027476385cd017a028c27d94ab019e01f42ae86b101d103be042828d01ae07746d5828d010a035c0ee85e7051e07b4043847d0c120bdc0fb40d78a8e18ac0e3890f01231344310408580e2022c38f808707d211fc04286ec811702440b68002810f021c06b808b01de01f400140ef959e12040778071269903be147828d25ce036e0ee8daa8117021c006800f0016022c3b880af844e000a045c5c7070a0512043c0d701162b3c07080d70116021c56780bd107e01c4a7a80ae810f022c06b8acf01de021c9a684750e624cc481b86b10d6a1bfa043c0d701de1ce456783c30116150c12a80870b56085c23a87d32db63e94b5f80dd01b6116c0ee86b511dd03be06b8acf0116038603881468117035c2a181ed051e0a3425280e10a3e149404582a5245603bc35e80f101e63cd437540f3a4561af4078871f2086142a078c2f30ef503be070852501ae147c15284190836022c146828f04ea533c95582c70b1a16a4077846d0a8648ac001822301e2410c3d940f1800607b425280d30ef201fc1238f0320ea360c67b8db1190e3a12077c0d7255616a42c680e1299e09d42a185250a3e48ac15286d1051a0a3c1e58459081a03ec641874c81c30a3414781ed01ae150c23784cd07960f0c05e80e12556167c07486b1026d03a607a852a81c303a4146828f00e2035c567846f078651bc07087530d7d038605e929b0b9a5a3206bc543003e104cb3880ef08e603ac147828d2cde11bc26b84cd079203cc7b284a501e2047c7de80e101ad047e00f860906620dc407ac36504a103c600f86eb0c120cc4078837081e711cc2a1800b0bde431c36c80f1077e1aea078c01f06122574142865303ba558a077c41301d203ae03880d481d30a3c146846a81c33e5c33487be81a701f403f889703ad02de30486030da21f943c2809b099e02dc25940cf8986133442a40b78682173c246837081475b6c3ea88e6814321741df40878786150c04382190436257c26590168117141417f40899cb203bc666408784321c22042c07f000501c610c800280c732ac89240578206236a029c53b05ce1302028c475017900de1228036809f0aac4928289045208841fc925f0516057c1bd804f0a060524050404f8556088414583f904860aac144925f1b1a016495f804f22c207449cc404f88fe03740ee404389fe02f201cc2b1061e0b1201bc4250502057c01b82992616201c30340378afe15dc2c1815f00060b9201ac15f048a00ce145815f00661f8c462403380ca000a016c07902f500ae29691e680532014018400985020a2c3588784800700b4015808900520024001821b06520db42fc402d80120224001802904360da4194402b80060224004802904360ca401585ab087e1f4a015c089000600a410d8291051e085c01889030056316462f8c5718d21764045919b0e961d5c11f83370d4e1b0c3428c6e805702240148009042e00b43c693c511aa00ac328830a805702240048029005a1e3410b804f000600240148089043600c410b803308be00ac0148009008a07ac05b402b8006022400480290436085c018802d0f1a0a44481805115fa000c04480090052086c10b8031006600ac3cb87a10e921bf410987cd1c125e0c1788d3c806700dc74a402b88be00c401580ce805b0224004828f0052000c10d82910062240c32d82170ae216bc10182e1006a00dc0168032806f3a443ce8e0a806b38bc3ce8e02805b022c01640338052002410182e10b5e1d2c10986851c3900b601885d905c2) (ReplayFast.packedGroup 6 0x88a118c4630e262022111c54903ba088c36e915d11b2029c03982d500f220840118f0b0fda3d4400481fb04860e8c112c0d501a1088e167897e84335c4c0684215876e13bc15a421380061dd2108c5ad02b9038607084dc80571fe401586550716073a003c42d085216541c08006841f03748c9420d81d2049c253420b8f1611a2102c53f05f5080e00f837084030cb41c341f980120d420fac009074907ce004891c8057138401541f182de258a099c01f026507be00485e883db139c1a441eb801221da012c0270049079e004857883cb192c31b41e3801221b20ecc0090e01073e00487ac838f002414141c180121ada0dfc00905c906ce316967880f7002403d41b180121a520d3c0090f45042e004810a834705bc35d419f80121a920cec009111905f6004881482f70024302416f8012183a0b6c3d108fd059e1e8850082c30f441d5415d87a20ec205ec403017905661fd80bc82ab0ff405e4153874202f20a8c471017905161f780bc82530fc405e4127873202f2090c3f30179047e1f180bc82370f8405e407d80fa02f208ac5cf017903d61cf80bc81e7174405e40f187ea02f2077c3f9017903ae1f680bc81d313dc05e40e1878e02f206bc3c50179034e05f82b081a3109c0308a54819f108c030899c8197231c1bc40b789aa01844d240af9142121a056c88f069d02a6222806110f9029e08a841e814b11840308880814715fc2c0409d801206ca04dc00909d102660048450812f0f2440d40958752002425a9490804b02540c9854900121a8c355888d01321adcadf8527012e077c1df87e90f4612643f5867f1f02009423e8481291a18b4a3940998012213204ac4eb0129025e00486a3111a0ab204ac5490a62153c3f68ffb00c216fc00486a30c461adc4468373032206b408882ad06bd022e32a8531004e01843c888bb06e5022603082050345021633983b70b9a13bc3e4926723ca1eec34887828103002408d40778012183c41d404d88ee02f2009c0090662022a008c089002600442a381df17c100460f5927d1f3216c4009807705f2085c004804d0022580c23c866105ca17a427b80810109013693e804d0022580c03b8217043e004c7cc84f700ea07ac00583c51f8a423434d918f03ae0df40ac8153012e2c640108099012a23ca04bc00904e65cdc14a408980ee004c93e804d042e3e6427b807503d6002c2a080890022580c04b869b231e075c0ae815902a61ad401040978cc2002423c82e50109004693e804d0b6201dc17c80131f3213dc03a81eb00123d6c8f892330022463c198858501170b9435e40898012004c93e8f9909ee16c403a81eb011217a42b0869b03ad022693e8f99002601dc17c854109ee0202043c4670061020634793550d5e4bba03bd27d1f3201342d881eb001201dc04086610cd2173c158879b010e09cc044808b1fbe0c2a045c1eb1f3201dc04085cf001249f433085b1056217a40438273007e01d430b8f59052d02261a68c7906c9021e93e80811f3201dc2d881eb0012173c33082b105ca00fc042c245050d020603b85b11f3207ac00480810b9e0cc435e860509163e642d8927d03d600242e785e90c2e004c27b807500223d8a040c00903f501fe75388b10c6a18e47544077807e002c119405d80120e2201fc009055500e6036870a8027002c93e8f99002600e2010c28700422c6201cc4f72a6100b62a2867b09b9004e009816f24fa3d6c2d88f9909ee01d40f58009005a047435e86b90c2e0e247b1402d802605dc93e8f5b0b6200b400481eb055900b631294491a82156c3428ecc8033185ca86401391fe3e62005c00b002601fc7cc40138016006403f8da28017004c005801980820024155833e8027004c1928018804b0efc6e34019a13a368c0098669278a0f941f880091b9e0d9c1c48fb302ae075c6d040139b460f941f880410012427430280bf00261ad423c84f709121a6c91281d8802702fc004838900263eccab4837c8017010400481eb24fa3e649be83e5001607ec00983891f66055c1be801903ae3e1200cc1df1b6a1ad4ab440138a32146c28e93d717c900463239602801708640058f9926fa49f4008801300321abc91282fc80334f5c27b868e80273e64008927d0432002c27b8db50d5e2f8434740118432002c9be927d00121afc35e96030d3a00443e183be80231b8c9aa81fb25ed002e7cc80410b624df493e807503d6373c00580110d5e489417e8dc680230a1c35d84f70c2e24e41be918f08f217b40b4400b89ee07ac00486bd2c06146c19881fb026203dc8c740098006009400480110016004c03f8833010e0062009c02500120044145800304420514044401181160024012815f00060874005861700060024012815f0442237c00581f50545002e01280090d761a8c005884b2261002e00480250c75002601280a5002200b42f3824f012e07bc005802d0022179c127809b0da2002401280a500061ac4009894906c24f1413a84cf1f26017415e401384be20ba005c02d0022029400180250a82002c358878504be087486c400b8006004401685e7049e00e40058013004a02942ae803f010211dc1aa403f8006004401685e7049e00e42b0817d02ea150400480a5004a18942d386b30f0a0bb447d403989f613f4340402d814a0094ae386b5004a02941408003043a)))) (q (q (ReplayFast.packedGroup 6 0x34a40d4876b02690166001803f804a00ba01dd105207a1fbc38e87ab0fd614c40308103020e03a482c8669011602fc9f8858906b1000e01f8061000614240ad82fd007600242c98893206e36ac23e816f119100ee0ad8061000614242c980a50775000e00482ab02b606d40ef8dab02b606d40ef8d8b00c2000c03288cb096200ec64b80ab01c6158c67b8059015207f40fd8983025203a40a884a723e2037a054cd7f077218a46d4403b82b606d40ef8061000601946da8193013e02ec25c803b035e1c947c091f32566030c14a829d039a18bc30c403b8076018429b856302a2260c1df862f2cdd000e0ad81b503be05040c980610006313c1558d8b014e01bc072837f1b56039c0db97370e663fecba581a90962040c07484a6814f362c3958c4e8123048c0a4818880d7188c00040639b320d1c000405d801209bc147847d2c360efc0f1400b82b2002c05e4039809a1d72003c37d01c1000601c86e100ba4dbc3f787ab0f76001c00084ed063e421c2e691390976404c1ec8103092a57c446c405d80c606ec02e80cb000e00e437080011e0e1fac92b80ad046e586a031c0090de600e400382a90002056c02e81df05560efc6cb405d807200040ad805d03760bf4831405d807200040ad800703c214a429181570a8e1b840538f070fde1eec031806b09ba19bc69c865500ba1af2035c0390002056c0f0852900d61b8478387eb0f8a0ed422a80c305fa4e12035c6130c3a1ebc056406380721b8400084c901d22364b0088e30db9001e00380390dc2118c000802702b6016e0ef8daa800f118c003805b00721b8401380cb0a620004037813a80b7000408988d902221b7408180390dc2009c06582130a6201940b2831703d5001e01c86e108c6000401380cb10d2030c81e87ed0f6e14c427680a900b607b411b80c9018e03140dd878b02a211bc0688407046202ac082810f000d016e05680390dc2118c0008027019640f43f587c51f021c4c86d81bb02a2086201cc05b00c602b40358001012200e40dd878b01de032c2fd80cd08c503be10780dd2901033602d80390376018c3b480910abe1524000815b00da03d40eb4039800200e4066831d0dba00243b040cd80c6016c3b480910abe0004279806b015a029c0ad81d702ae319c225807d061a15d406192372d721b7440e871911a2033201cc063015a1874048805b0ed20004279806b0a92029c0ad8117103a209c3e290250e4248c4288855d01de1b7401c816b097a113a077c0090556045419280ef03f6027208bc5c700b6018c0568673000213cc0ad868d0d0e0c5c18e86550dba0024077c11501e60aac12981fb0eea256497f80f127f9024602d80090122033e3b080ef0ee902460488719103a016c02881bb000213cc031806b015a15240ad86dd11a200e4066c8d91eba329c0b1409180c602b402d805103760134068861d0ed2150405387c52d725a1483480c301960ed49c291930122055c2ad93f900ba137202dc5cd00c602b4339806b014e00040ad80cd0f9e06ec18f831d08c61b74067847301a21db446c84f5121a1c344089335299a0a840fd87750ec200dc784914d1306122c02d40cf8002018c05686730f9e0c7436e80a702b6033a07ac8e3041e037426b9480819f36ac0eb80a5801207a2035c06b11b201940018063015a000433980a508c60c7c3ba86dd11a2045c883897b037603441c5860f22c1029600180010b9208fa035c0650006029c000806b01a213d4032806f009a049c8298303022a183c91e847880d71084035846309ea01940018063015a1504053800100de0aa415588310196033c0529416819f0aac0088037019d02960ab84f520a6199417a831509ae017433f8155047607bc2ad840480d7018c0568673000213cc27a84910a9202a40ad8537014a505c82981030caa19a436e8039217e1a2c0a1813f103e3fec3db806f00d602ac8648513032e001a067c0f5091208bc115811f022a122c183847900260cc432940a58716018403180ad0842019400180a7014a02a4000815b00de03d40a982ab019e06ec33c92fd1e8a1ee43db87c5160a5ae4354880f20d20d6c072869326f60ef42fb8780819f13d424480650a8201443c58f85017a075c08a80dd066222e444e409583f600da03cc6db012a5a6a031c0a7040d00060678001283e02b2000c1f700f2118c360800100d900f62e385cd065a0aac16a82328003033c00085c70b9a1d8416a8002800300f433980cf029e07dc37084fd12360c9c053800909521dd40fd88d900ca05d403982d5060a1394000865500c606ea01ec1bd0012033c0fb86e109fa1be4ab9803d0206457446c806502460c9c053850705aa07ec0119423048608920dec07903ee118c360806c80f301e406580cf03ee0eb43704079819e088c0fb86e100f20b5403980a709fa06f415485cd03763dc418d86dd001200040ba812d2abe2364b0c80d080031d8413480010b424d7c15f81b30045088e06781f70dc2000c0de82a903761df47b8831b047d07de067854904460774a0f81f68447088c0018239047f1dd436e4239804e118c9c887ef0f7613aca0f80ad014e2c1c18d88d91eba15f488a42378c2618bc22b81ba844708dc46c8223014e15242be84f9001253bc15642378446009c2318f0b0fde1eeca0f80ad160e161c36e4223865a) (q (ReplayFast.packedGroup 6 0x71402b815100b900ce03080570c9a049c019402d8a564884657401980ae01840b78019005a11240938f7a805b006403680610b5e015c3268013017e105420b82b101ae0efc7bd802d231a0df2036c16f0a3e01d4224401980c21abc02b8013001210d400380191ef5001e05a80b3017e148c28e80ff0b96189c003405780c2004c0b780bf00ae01b4291851d0a4e042c07f8f8b034a0d0c0e2866b06ca0df431384dd079605b2036c05700c2004c03685210d461a843578f8b01fa05b47928965026d01b60d18061002601ec030801325a249c42e68965183601b203cc54703ba2f8202bc0610c9a004c02b80790cda01ee05f8589077d01e6030801300ae1abc26185af038a01b407f83431f1501b6863816c80af05bc00481a71f160054006806d0b424d6c2d7878f038a09bc02b406d8346245417e8db480c3004c02a4057845e06544c1405582de011635f802f80ee0efa009c00302de02fc2a08081009a11cc01781e700f6067c49386bf059a54642aa855b0b9a00342298013039e057402a85a30089004e0018453059a03f400a86a11866249c00480130ada18c43f083071ffe0b4c38582790b4a01fa009c00308a6002405f8013023a19fc26e85c3008a09e401440459ef23b52017c04d0a8205bc05f802f09ea1994022801d1f16505c07f80fd08625434357811d026d011601784f50912150400486a3034e442c2ad8045282e03ec02b81cd0389015e05f918d03860cb44a84045801215040b7843d0862488401ec2ab050d00ce2d6866c805f3dec2a08009038a00bc20a86a104920422017c1c508e602040b7800924e22594318832b0a8205bc004843504de18043fe92210d5e1a647c540259ef6071200bc6b5004a051c0089416800b463496e81468007000c00280bf0a92081c036400f808a02e2002c009002e000c00780050536075c15582d5092500ae16a81c8802f003c15581fb002e0b54a824017864a0aac0078017000a000c03081d706be12bc01e84d5151607ec032822a803709bc13c80d4801f0aac001800f21e2000c0078005005604b40eb8f85025e07ec1dc801a8057003cae68002801f001400b8061001e0d7c1c6802b0ad254fc02b8b3c805700140078061000616fc03c8377002e0d7c1c6816f0dbe0004389869701160f74269400f8326000c192808909fa003c019816f003e00bc0fd802b0ab6068c35f8667055608b41158173023900ae0fd80d50a6a000c2e6801f02de13f427785410aba00ac32a86af0fae0e2c0ec844304de02d4208851f082a10bc2de83a6805705bc1349279020600aa045c53500061734277847308264584015838b0206236c3eb4033864a000c03081fb011e022c15580790b9a08ac0328032811f02240c9802f2a7e015c4bc400f81120c94007403380c215bc31180330001022e00f8550801f000c27e80912aba4e1c2a095890a0e0aac045801f001d022e15581fb0046090c06a887302be0cf4049808f0d6206cc295848d037d0226001801700c215cc03c8017015e1734311821300020194019d19f27e21e9c8b940178066005c3b6802f000a018404480030066005c48687292036432200bc0030ed200cc00b808b25fa14dc002815b03ae018484483770e4e01aa045c00500c202263118712807b01446d5401780061da4002815b03ae018401e80510c1a01e400b403d8abe000a019c00502b6075c01980cf1b5500ce0ad800503ae36ac01e850f00060184044801708e600ca044c00503ae000c044862f114d02260018081067900f603784f3000a056c0eb800300c215a46d5847309a6233404086ac807720ac01840338ade523c0354017800a018426983af291e005a00dc00309ea0304155801a8057110c1748446803756b42d88033067d003e00d800f01720632013c1cd000100160ab8005064a0262002c00905560024002892503d100165c68003800a507c0014005801202243118005007a009c0448003000200ac01d83bf029e0c9c045865501321afa045cf0b0fda3d443fc953d0206010c0ee95728057018401e80270e260014015810302de007c01e8027011200240018005077e042c35f82ff0caa09c41c5844903ba0c9c8ed818500e6172a01ec06106ae02240048003000a14d424184e5011600040cc83bf007a027c2c38508813f19cc2c987f5040a567406184070caa1afc0b781f30ac6025c39384b881370b540c5408ba3220226036800509ca0024001853500c2009c78587ed0fde3d443dd90ef06e60d643fd8673000200f4a91809a804b1ad449d4003800a14d400180610956159c78581930fda3fec0048025015e1fec000862322360f02012c69d000601842b3800509563c2c3f5961b2aa2184cb4280b6802f46440004005800a018400184ab0ace12dc01280012296121c2b9869d033a1fa43f888130f5e16240fa861317b61af497885f52caa03a2002c061000a12c4a0f801680b30534070403f83620002002c00509f200ba01dc0892296193a002c005007e0002002c005005e1fa43f68ffb0a625e1a002c421000a009400087e90fda3fec2988027209a040c30f402b9e161fb47fd85310356027c0154003800640f43f68ffb004e14c4030805900021c4c0d6803b0006009c81e87ed1ff6018402c87130f8d0166004800302b6009c0ef903d0fda3fec01280590226) (ReplayFast.packedGroup 6 0x2fc0098077033e1afc96a83bf003a020c0f885a3010d0076002816f033e01dc350808721f200ea009c00308a600140b78009017e004c18b870b0636507c0c7814f003a150c20991870d8e110c2e585ad091e080c07f830a803b000c1e6800502de02fc2a5801d082a4b4422181270716085200ec63102d2168424589650621004e0b780091192001405f801325aa110c2098415082e007401d85a1081643e200ec16f010d004e009816f000a021a009c16f001223240028013043e08a406a803b052602c2009c0030b8e16b447d838b0caa114c002816f017e004c0f285bb03464d7c4148617024203c408f92d10cda1a244748649103e13747a8802d2a360aa453284e5093a1964208840e802720ac750400785fa36aa002c003003a114c0128005000e05bc00480bf0042068c34f96c5005225ac2e69175016a09bc0098031094200ba018c66d0b423b5a017c2ff0cca07bc04b862d0bb61ff407b811c802705f40d1869f0d221484012800502da004c01984f50ac20aa4a28402980060084003801d08a65b140d1869f0a420094002816f001202fc0a88013024e199425081ef22ea045406b802f016a09bc3fe82d502621704808402180120aac0018025003a114c003816f00120a2c46480b3086a0084018802901020cb417e92ce8053009400e816f006200241dc83bf08e6505c93892d10c6200f42d08028807b009400e816f00120efc026847300620ee4a0b92d124e218c49af80288063001c012801d02de0a2c00488c9016610d401086170d5e5aac295832d27d9008600186170d5e114c05f85eb2d5614ac4a180f927da37944a8401d80060094010821d044205bc002800904e6007422484130a4e146494781fd0b5e114c00380490e1600f4018804c809302fc039802302020494938866d2b2619240b8403d8006015c229402182de00140048273003a112420a852703c64a3c0fe80250b5e09b405f803d00420134021802f01a60efc32489371632162c0ee4021800a0024139826d003a078c0b78449082600840b6403d803200862ad80a6803b000c00481fd000a09cc03680250b5e09b42298655000e05bc05f838b0862007401e815d093e13bc02484730b9a0154010870b0d1220947b683df07b201bc1db80b6804305bc010855b04790156001800904da114c05f8221043a22ac74a85ed126a1c2a024c003001209cc1368049043a015402bc2fd0e16366a02ac009043a07f4139806d00e608040ee854727ce473403893110eb50126a988018807b01340758127023604a400c802103ba151c0a5885909b9008694881870292008200ec43100120014139806d004a16bc251896b1f620134075811b01ee03e400e86cd077d007600e81a2804b000c0cf869100ee001c0048055009a11cc229803305520aac01e8e5f1c7a0b646ef401985fa029a002c003000e05bc00480d50032001401280770d7e49e433581ff02ba073c13c8453077e00f60cf869100ee11cc2e6803305520c6c72c821f0f2500ce00183cd07ba152a012c0d50b5e001400c816f017e4b4493883310346009404084730ab64d7c3188033065e22fa012c0d5003216bc002800903fa05740248007007a0092024c16f00ad00f606a85af000a49c4336864911f600f41978003001203540fe80bf0662104422981a3000a0064003816f0c2e4d7c0b6836b08ba250c19688aa807b05bc06a8019000a00f42d7800903fa057405f92710662068c2aa804904f2015e224841302d901260028019034615540b384cb0992001c0b782870b9a599474a8183030100f62d7927126bd0016002800709ea13e4012400582de00240029053087a00f2002c4890032035400480bf0b5e19840028033016610f419784a7025601cc0a6804900ae4d7c30b85bc80af03540028009017e00cc059832f087a129c09580732a5d01260a6816f017e068c099851b023a076c3fe85c100bd00ce0b780090079001600180d502de0064229870b000a129c21e8287042e086c018c5cd1d2900160b7800527da04c407b84891276000c229870b0032035405f832f01aa16bc32a85cd006215041b586af023a3b5a018c00305fa362c42482a9079d006600180d5000e05bc026801901d2049c82985af0cc200cc099878f022a00bc229832f05aa08740188e610e1601a2019c3bf0c2e0094074812720a61abc06a820d091205bc00480bf05aa0494017847901461054367844900b2172a017c0d7022a023200cc01900860134003802585fa018a00cc04d01aa05bc00c804900aa16bc00e80250a8a23ec09c80f906d624ea016c0f70271009606a804d00aa16bc00e83bf0345007634f866c8033013400c802f01aa00240fe80190d5e00241558003009a006406a800702de02fc1438453003a087c10e836c803b000ca8d82a907d629948f486590822026a00cc0d502de068c91a86be800f05bc0308057000e069c00e820d004a018400381a71866015c0a8864d0027068c28d817d02de0bfc08580090cda49c42d0935b25f23d8413787fc800f015c0a88061002605bc00380e901d63dec0e2801900ba0a2a00cc00900c219340098057000e03a47bd81c50da6010c26284c30d5e02d421a802d05fa096a003c0610d5e015c009800900320714019800700f20dac0e68c3280eb07347c5403382de00cc00c828b0026))) (q (q (ReplayFast.packedGroup 6 0x51e400d8030801b001c29784092809002e0008029001201b4020818f008e00240308027007a06fc155800e800300340ad800105f9000e01780070a5e1b04b2a970d077e019a000c0070d82150400180550062102400583b5099a41a43e58839001213cc33994192446011c286805300c2050400080450039002e003800d0d82000c02a80310016005c2ab8409007a056c004808500c6075c00f9223002220e404687cb03aa112c03e80c30029005e00384090aba02143b4400b800e13cc001803108121b0402a803d001a156c2ac80850016004400b817b21f23b2a00bc6970d22171c00486730d7a1954343881d104a5ae440980c30c7e0a8401382948023001c2e3867309e626041c1881d0bea1a1c32a811501e6258a001c00d02b6004400b805103ae0374001801908dd000e0ad84d909ae19cc3e7800321da015a00bc011001a056cb6781d68023184c0038011003a007c91188370f761eac38e801700a201bc6ca83db1ac6043200bc011003a007c91188370f56037400b80198a4e083a00bc20b08d201bc1da88c0802300340ad81b503ad0036006801d0282467c003801102b6002402d802700d619cc02b90df021a4c5c27a8f8525e2018c00b8fc3282d0046003800d003a1b04017852f09da4c3c3fd8dab0fd63e04027804b00220644061954c8023012c02d85270082025c1df805e801b418c03486970d8201540188007270a030c0ea87cb0de9001e0118005800a0aa40048118800b008417e800700120aa401d800509be010c27c817f02f20ae42e6802d0fde19042428613001a0c6c02b81fb04d21954b0d9287077e1654008400d80420bf402185cd000e0aa402c40058076008417e81dd000e002415484eb27221fdc3f887111026001418d8057001a171c320863f0bea00ac0329195003100ae309814b123607ec3ca80371bf60044b0d83be802337fc63a908b1c41003601082fd03ba001418d8057001207ec18b800727221fc440987ef0f5600ec154800d002200ac05e94b50b9a0efc618910280574e443fb87110552019416a80ed296a030cb6883be80230ed4008806511820b52008c2ab0469003630995ed055600aa002c00727221fc4409803b00420bf400482a900b2171c2e682d50606004400686130c7a17d4155800480b34e443f888130fde1eec27586410c7e1a3434485f50c2619bc32a80a10d7d00ee00482ab00e2013c3c5802103ba002403182fd00860b5404685c70552001c0a593910fe2204c31f8613278213ac32085f50076074c02b403b83f6246c01d828a807f010c02c402180120aac4214007804219f442e862f009e507c0034021807e0aa4be08020807f011c01f850903ba036c027955100420efcaa24005800a0172038c0050fb5005e0028016809f001423e403b800a02e2005c005001500de002942c800300140004035800a0362016c0052d6d008e002802c803f1a5c01f401ba0c60072007c00502be003c143401580e2464a009c21300ad00160b7801b000a004c0ec8009002a051c147800c800b05bc00d8087003e001400480230b7600d404a842e806b05bc00f801b0d7a09040f84023803605bc01d401b800a00243b0801b002610fc004800503f600d400f80750046045400d843f086a002401b804f012e05b203ac005003610fc004801303f600d4239891721f21c0c027829c809b0cdc0264073866e1c4a000c923000101b6141800080c30824000405f83f2000202dc1c70001012e0e08000808f1a8c000404583420002020c2c9000100e6a0f8024806f00243ba80048047001400d843f085e011200dc00902de0ccc00240198442089c1454015802209ea006c2ab00c601b4008803724720bdc0088063052e0a743c4801b008200340398011045609dc1968018801b018c03692390f12006c0088297053a0104115800d002a1504011804700960a2c30781610242047c08a8c0d0426015c18382da8047200c0ae811503e10056008824d002a200c0ae811500720274002401580c60044023828b02de058409086b50ab90036008803700c601b491c801b002a008c006805f0182016a02fc061024d016e08a84788047006c008803700c601b414b9239053a1e240208015093e090c02d8541244a017c01180471231016e14e923900b621ac06d405b808e103a00ac01100c60a5c91c829d0f12006c020822b002a01d4a8c905909f2016c023801880b721ac02d4075809621ac6d5817703ad0056008803700c601b414b9239053a006c121800d00ea0054060812120b10056a8c801520b242ac263868323ae037a03ac0fb01ee122c18a4041808203c411488cf00c2138c165805680e70efc456405f8912122c02f401b80c6006a036c5a90b4605a2034d01d0001018e0318129028a0044155822e80c70aac031801107721f6a031c01105560ee4031805c809b013400e406380220aac1dc85a901820584006804700960a04a8c95cd1232015c03a96c480c316b410880c10cd2001202ec28b02be011c983401183f6004202cc2d50bbd004600280108007000c38540578006114a02ac0030ad5013600185b48093000c2a9403d80061712018c0030a9500be00183ea805b000c1f3402980060f3a012c003079900860018a84803b000c1c8401b9cae23dc763400580120aac00240138012006a002c00502de) (ReplayFast.packedGroup 3 0x83c29185291e4a13740df86270d75000e003800b001200bc00680310a5e15343f88813001e007406e800300e24982007c00700160024017852f2dda1532004c00700161b0400080290012074402680730092003c0dc84bf097a04f40cd80c32a1600c427e8541007a1a5c29e93f10d8a1e9c41a801100a21e2c1059535080e149420c841b006a50a4158819d02190046460954300ca004a007c00b0012000401480490e7620f4a3c4009800200a400586970d820024019803e8013001c00787d10f4e20740048001005213f42af80630ce61df4028908709de0c5c343833b0caa599c086400f800e002c34b90251302)) (q (ReplayFast.packedGroup 2 0x72c00186132cd200c2006c001004a00240da869d2aa2013c06d400b800200940059145005d002e005854905f9002e0008038801300048a280248007001c017852f1741000600386c100161a5c004802f0a5e000400e804d00e6400a000c0010052052c0058009005e003401880030f16010c2a1803d2a6a) (ReplayFast.packedGroup 0 0x280070012002c0008025001a0074bb68157206e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44608 : (runProg 6 (evenMask 217) (s44608,get4 s44608 0) p44608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4129 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4341 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 15] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h30 h40 h56 h60 h64 h72 h78 h84 h87 h91 h94 h95 h110 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u83 := (R u91 (R u87 (R u84 Z967 84) 87) 91)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s44608 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3773,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z923 84),Z5023,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1887,(R (R Z6458 u30 30) u94 94),Z1887,Z1887⟩,⟨(R Z2759 u62 62),Z7483,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R Z189 u72 72),(R Z4147 u78 78),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1142 u94 94),(R Z5178 u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R (R Z2101 u72 72) u120 120),(R Z6901 u16 16),(R (R Z2101 u72 72) u120 120),(R (R Z2101 u72 72) u120 120)⟩,⟨(R u60 Z3056 60),(R (R Z7700 u30 30) u94 94),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z455,Z4366,Z455,Z455⟩,⟨(R Z1356 u94 94),Z5468,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R Z2294 u124 124),(R (R Z7067 u16 16) u64 64),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3375,(R Z7850 u64 64),Z3375,Z3375⟩⟩,⟨⟨Z610,Z4646,Z610,Z610⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5756,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z7310 u16 16) u83 83),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1031 84),(R Z5063 u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1943,(R (R Z6588 u30 30) u94 94),Z1943,Z1943⟩,⟨Z2804,(R (R (R Z7556 u40 40) u64 64) u83 83),Z2804,Z2804⟩⟩,⟨⟨(R u8 Z249 8),Z4193,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1201,Z5240,Z1201,Z1201⟩,⟨Z2197,Z6933,Z2197,Z2197⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7755 u40 40),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z485,Z4465,Z485,Z485⟩,⟨(R (R Z1434 u20 20) u27 27),Z5598,(R (R Z1434 u20 20) u27 27),(R (R Z1434 u20 20) u27 27)⟩,⟨(R u109 Z2323 109),(R Z7166 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3437⟩,⟨⟨(R u109 Z660 109),(R Z4912 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1772,Z5806,Z1772,Z1772⟩,⟨(R u113 Z2550 113),(R (R Z7356 u16 16) u40 40),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4052 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1070 87),(R Z5116 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1988,(R (R Z6722 u30 30) u94 94),Z1988,Z1988⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),Z7639,(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4229,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u91 Z1284 91),Z5276,(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R u43 Z2225 43),(R (R Z6992 u30 30) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3211,(R (R Z7779 u30 30) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u43 Z519 43),Z4536,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1492,Z5624,Z1492,Z1492⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7228,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3491⟩,⟨⟨Z752,Z4953,Z752,Z752⟩,⟨Z1807,(R (R Z6068 u30 30) u94 94),Z1807,Z1807⟩,⟨(R u113 Z2612 113),(R (R Z7382 u16 16) u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4102,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1108,(R Z5149 u78 78),Z1108,Z1108⟩,⟨Z2034,(R Z6847 u64 64),Z2034,Z2034⟩,⟨(R u126 Z2978 126),(R (R (R Z7659 u30 30) u64 64) u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u8 Z354 8),Z4331,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1323,Z5435,Z1323,Z1323⟩,⟨(R u43 Z2243 43),(R Z7024 u40 40),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3306 126),(R (R (R Z7796 u30 30) u64 64) u94 94),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z579,Z4570,Z579,Z579⟩,⟨Z1625,Z5717,Z1625,Z1625⟩,⟨(R Z2484 u110 110),(R (R Z7261 u30 30) u94 94),(R Z2484 u110 110),(R Z2484 u110 110)⟩,Z3531⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4990,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1864,(R (R (R Z6260 u16 16) u30 30) u94 94),Z1864,Z1864⟩,⟨(R u113 Z2708 113),Z7430,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z927,Z5030,Z927,Z927⟩,⟨(R u45 Z1892 45),Z6478,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u126 Z2777 126),(R (R (R Z7513 u30 30) u83 83) u94 94),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4154 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1146 u94 94),Z5211,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6911 u40 40),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7723,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z465,Z4427,Z465,Z465⟩,⟨(R u91 Z1390 91),Z5475,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u45 Z2301 45),(R (R Z7109 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3392⟩,⟨⟨Z614,Z4656,Z614,Z614⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5763,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2520 113),(R Z7333 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3864,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1035 84),(R Z5067 u78 78),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1965 u40 40),(R (R (R Z6598 u30 30) u64 64) u94 94),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨Z2830,(R (R Z7588 u30 30) u94 94),Z2830,Z2830⟩⟩,⟨⟨(R u8 Z261 8),Z4201,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u56 (R u8 Z1221 8) 56),Z5258,(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨(R Z2204 u110 110),Z6942,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u109 Z3147 109),Z7760,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z499,Z4513,Z499,Z499⟩,⟨(R u91 (R u84 Z1444 84) 91),Z5602,(R u91 (R u84 Z1444 84) 91),(R u91 (R u84 Z1444 84) 91)⟩,⟨(R u109 Z2327 109),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3454⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4916 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1777,Z5823,Z1777,Z1777⟩,⟨(R u113 Z2554 113),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4070,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1077,(R Z5120 u78 78),Z1077,Z1077⟩,⟨(R Z1994 u110 110),(R (R Z6739 u30 30) u94 94),(R Z1994 u110 110),(R Z1994 u110 110)⟩,⟨(R u113 Z2921 113),Z7647,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z309 8),Z4236,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u91 Z1293 91),Z5284,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u107 Z2229 107),(R (R Z7002 u30 30) u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3236 u64 64),(R (R (R Z7783 u30 30) u40 40) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4552,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1514 u94 94) u95 95),Z5632,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨Z2435,Z7234,Z2435,Z2435⟩,Z3498⟩,⟨⟨(R Z774 u95 95),Z4958,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R u107 Z1827 107),(R Z6098 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7388 u16 16),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩,Z3683⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4119,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R Z1119 u30 30),(R Z5156 u78 78),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z2044,(R (R Z6851 u30 30) u94 94),Z2044,Z2044⟩,⟨(R u126 Z2991 126),(R Z7674 u40 40),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z4336,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R Z1332 u30 30),Z5442,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u43 Z2247 43),(R Z7035 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3321,(R Z7818 u40 40),Z3321,Z3321⟩⟩,⟨⟨Z589,Z4588,Z589,Z589⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5725,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2501 49),(R Z7278 u40 40),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3560⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5005,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1870,(R Z6274 u16 16),Z1870,Z1870⟩,⟨(R u113 Z2718 113),(R Z7452 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z959 u20 20) u23 23),Z5037,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1913,(R (R Z6536 u30 30) u94 94),Z1913,Z1913⟩,⟨(R Z2783 u120 120),(R (R (R (R Z7531 u30 30) u83 83) u94 94) u95 95),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4165 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1184 87),Z5215,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2155,(R Z6920 u16 16),Z2155,Z2155⟩,⟨Z3105,(R (R Z7734 u30 30) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z471,Z4431,Z471,Z471⟩,⟨(R u91 (R Z1410 u83 83) 91),Z5483,(R u91 (R Z1410 u83 83) 91),(R u91 (R Z1410 u83 83) 91)⟩,⟨(R u45 Z2309 45),(R (R Z7138 u30 30) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3399⟩,⟨⟨Z618,Z4690,Z618,Z618⟩,⟨Z1752,Z5773,Z1752,Z1752⟩,⟨(R u49 Z2525 49),(R Z7338 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 (R Z1039 u83 83) 84),(R Z5091 u78 78),(R u84 (R Z1039 u83 83) 84),(R u84 (R Z1039 u83 83) 84)⟩,⟨Z1970,(R Z6654 u40 40),Z1970,Z1970⟩,⟨(R Z2834 u120 120),(R (R (R Z7599 u30 30) u40 40) u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z272,Z4209,Z272,Z272⟩,⟨(R u84 Z1238 84),Z5262,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R u43 Z2213 43),(R (R Z6962 u30 30) u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 Z3186 126),(R (R (R Z7769 u30 30) u94 94) u95 95),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R Z506 u78 78),Z4518,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1451,Z5609,Z1451,Z1451⟩,⟨(R u45 Z2333 45),(R Z7184 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3460⟩,⟨⟨(R Z696 u30 30),Z4926,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1781,Z5842,Z1781,Z1781⟩,⟨(R u113 Z2558 113),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4082,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,(R Z5138 u78 78),Z1095,Z1095⟩,⟨(R Z2018 u40 40),(R Z6775 u16 16),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨(R u113 Z2937 113),(R Z7651 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4318,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1309,Z5292,Z1309,Z1309⟩,⟨(R u107 Z2234 107),(R (R Z7006 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3258,(R (R Z7787 u30 30) u94 94),Z3258,Z3258⟩⟩,⟨⟨(R u107 Z551 107),Z4556,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1518 u95 95),Z5642,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R Z7247 u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3505⟩,⟨⟨Z810,Z4965,Z810,Z810⟩,⟨Z1837,(R Z6170 u16 16),Z1837,Z1837⟩,⟨(R u84 Z2670 84),(R (R Z7394 u16 16) u64 64),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3707⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4129 u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1125,(R Z5164 u78 78),Z1125,Z1125⟩,⟨Z2076,(R (R (R Z6855 u30 30) u64 64) u94 94),Z2076,Z2076⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7681 u64 64),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨Z406,Z4344,Z406,Z406⟩,⟨Z1341,Z5457,Z1341,Z1341⟩,⟨(R u43 Z2251 43),(R (R Z7054 u16 16) u83 83),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3328,(R Z7833 u40 40),Z3328,Z3328⟩⟩,⟨⟨Z593,Z4604,Z593,Z593⟩,⟨Z1669,Z5733,Z1669,Z1669⟩,⟨(R u113 Z2508 113),(R (R Z7282 u40 40) u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3570⟩,⟨⟨Z883,Z5012,Z883,Z883⟩,⟨Z1876,(R (R Z6313 u30 30) u94 94),Z1876,Z1876⟩,⟨(R u113 Z2726 113),(R (R Z7456 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3835,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1027 84),Z5050,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u109 Z1930 109),(R (R (R Z6578 u30 30) u40 40) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u56 Z2792 56),(R (R (R Z7535 u30 30) u83 83) u94 94),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4170 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 (R Z1197 u83 83) 87),Z5236,(R u87 (R Z1197 u83 83) 87),(R u87 (R Z1197 u83 83) 87)⟩,⟨Z2177,(R Z6925 u16 16),Z2177,Z2177⟩,⟨(R u45 Z3124 45),(R (R Z7739 u30 30) u94 94),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z476,Z4444,Z476,Z476⟩,⟨Z1425,Z5493,Z1425,Z1425⟩,⟨(R u109 Z2319 109),(R (R Z7142 u30 30) u94 94),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3432⟩,⟨⟨(R u45 Z628 45),(R Z4906 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1768,Z5790,Z1768,Z1768⟩,⟨(R u49 Z2530 49),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1063 u23 23),(R Z5095 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1979,Z6678,Z1979,Z1979⟩,⟨(R u56 Z2853 56),(R (R Z7603 u30 30) u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4216,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R Z1278 u27 27),Z5269,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2221 43),(R Z6976 u40 40),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (R (R (R Z7775 u30 30) u64 64) u94 94) u95 95),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z510 u78 78),Z4528,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1477,Z5616,Z1477,Z1477⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7195,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3465⟩,⟨⟨(R Z747 u16 16),Z4930,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1792 43),(R (R Z5996 u30 30) u94 94),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2588 49),(R (R Z7374 u16 16) u95 95),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4096,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,(R Z5142 u78 78),Z1101,Z1101⟩,⟨Z2023,(R (R Z6809 u30 30) u94 94),Z2023,Z2023⟩,⟨(R u60 Z2950 60),(R (R Z7655 u30 30) u94 94),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z344,Z4326,Z344,Z344⟩,⟨Z1316,Z5306,Z1316,Z1316⟩,⟨(R u107 Z2239 107),(R (R Z7015 u64 64) u95 95),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z3263 u95 95),(R (R Z7791 u30 30) u94 94),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4564,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨Z1588,Z5710,Z1588,Z1588⟩,⟨Z2480,(R Z7256 u64 64),Z2480,Z2480⟩,Z3521⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4983,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R Z1858 u40 40),(R (R Z6200 u30 30) u94 94),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u49 Z2688 49),Z7411,(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3713⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4138 u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1133,(R Z5171 u78 78),Z1133,Z1133⟩,⟨(R Z2096 u120 120),(R Z6885 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R (R Z7688 u30 30) u94 94),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R u65 Z437 65),Z4350,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1348,Z5464,Z1348,Z1348⟩,⟨(R u107 Z2272 107),(R Z7061 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3352,(R (R Z7839 u40 40) u64 64),Z3352,Z3352⟩⟩,⟨⟨Z604,Z4626,Z604,Z604⟩,⟨(R (R Z1673 u94 94) u95 95),Z5746,(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u113 Z2512 113),Z7287,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3586⟩,⟨⟨(R Z907 u20 20),Z5016,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1882,(R (R (R Z6366 u30 30) u83 83) u94 94),Z1882,Z1882⟩,⟨(R u56 Z2738 56),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u56 Z2738 56),(R u56 Z2738 56)⟩,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3774,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z924 84),Z5024,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1888,(R (R Z6460 u30 30) u94 94),Z1888,Z1888⟩,⟨(R u126 Z2768 126),(R (R (R Z7492 u30 30) u83 83) u94 94),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨Z194,(R Z4148 u78 78),Z194,Z194⟩,⟨(R Z1143 u94 94),(R Z5182 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6902,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 Z3061 60),(R (R Z7701 u30 30) u94 94),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z459,Z4368,Z459,Z459⟩,⟨(R Z1358 u94 94),Z5472,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u45 Z2298 45),(R (R Z7073 u30 30) u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3378⟩,⟨⟨Z611,Z4647,Z611,Z611⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5760,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2517 113),(R (R (R (R Z7311 u16 16) u30 30) u83 83) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1032 84),(R Z5064 u78 78),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1950,(R (R Z6590 u30 30) u94 94),Z1950,Z1950⟩,⟨Z2827,(R (R Z7569 u30 30) u94 94),Z2827,Z2827⟩⟩,⟨⟨(R u8 Z250 8),Z4194,(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u8 Z1215 8),Z5241,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2201,Z6934,Z2201,Z2201⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7756 u40 40),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z488,Z4466,Z488,Z488⟩,⟨(R u91 Z1440 91),Z5599,(R u91 Z1440 91),(R u91 Z1440 91)⟩,⟨(R u109 Z2324 109),(R Z7173 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3439⟩,⟨⟨(R u109 Z663 109),(R Z4913 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1774,Z5810,Z1774,Z1774⟩,⟨(R u113 Z2551 113),(R Z7360 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4054,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1071 87),(R Z5117 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z1990 u110 110),Z6724,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2893,Z7640,Z2893,Z2893⟩⟩,⟨⟨Z300,Z4231,Z300,Z300⟩,⟨Z1286,Z5277,Z1286,Z1286⟩,⟨(R u107 Z2226 107),(R Z6995 u40 40),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3232 u64 64),(R (R Z7780 u30 30) u94 94),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u43 Z521 43),Z4549,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1509,Z5625,Z1509,Z1509⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7229 u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3493⟩,⟨⟨Z755,Z4955,Z755,Z755⟩,⟨(R u107 Z1815 107),(R Z6077 u40 40),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),(R (R Z7383 u16 16) u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3679⟩⟩,⟨⟨⟨(R Z139 u83 83),Z4104,(R Z139 u83 83),(R Z139 u83 83)⟩,⟨Z1111,(R Z5150 u78 78),Z1111,Z1111⟩,⟨Z2035,(R (R (R Z6848 u30 30) u94 94) u95 95),Z2035,Z2035⟩,⟨(R u126 Z2979 126),(R (R Z7661 u40 40) u95 95),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R u8 Z356 8),Z4332,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1327,Z5436,Z1327,Z1327⟩,⟨(R u43 Z2244 43),(R Z7025 u40 40),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3315 u120 120) u124 124),(R (R Z7803 u40 40) u95 95),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4571,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1630,Z5718,Z1630,Z1630⟩,⟨(R Z2485 u110 110),(R (R Z7262 u30 30) u94 94),(R Z2485 u110 110),(R Z2485 u110 110)⟩,Z3533⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5002,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1866,(R Z6266 u16 16),Z1866,Z1866⟩,⟨(R u113 Z2712 113),(R (R Z7435 u30 30) u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,Z5031,Z934,Z934⟩,⟨(R u45 Z1898 45),Z6482,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u126 Z2778 126),(R (R (R Z7522 u30 30) u83 83) u94 94),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4156 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1147 u94 94),Z5212,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6916 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R u60 Z3075 60) u64 64),Z7724,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z466,Z4428,Z466,Z466⟩,⟨(R (R u91 (R Z1407 u83 83) 91) u95 95),Z5476,(R (R u91 (R Z1407 u83 83) 91) u95 95),(R (R u91 (R Z1407 u83 83) 91) u95 95)⟩,⟨(R u45 Z2306 45),(R Z7112 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3393⟩,⟨⟨Z615,Z4672,Z615,Z615⟩,⟨Z1731,Z5767,Z1731,Z1731⟩,⟨(R u113 Z2521 113),(R (R (R Z7334 u16 16) u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3866,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 (R Z1036 u83 83) 84),(R Z5068 u78 78),(R u84 (R Z1036 u83 83) 84),(R u84 (R Z1036 u83 83) 84)⟩,⟨(R Z1966 u40 40),(R (R (R Z6600 u30 30) u64 64) u94 94),(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u87 Z2831 87),(R Z7596 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u8 Z262 8),Z4202,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u87 (R u84 Z1228 84) 87),Z5259,(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z2205,(R Z6945 u64 64),Z2205,Z2205⟩,⟨(R u109 Z3150 109),(R Z7762 u64 64),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z500,Z4514,Z500,Z500⟩,⟨(R u91 Z1445 91),Z5603,(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z7180 u16 16) u95 95),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3455⟩,⟨⟨(R Z693 u16 16),(R Z4920 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1778,Z5827,Z1778,Z1778⟩,⟨(R u113 Z2555 113),(R (R (R (R Z7364 u16 16) u30 30) u40 40) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4072,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1082 87),(R Z5121 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z1995 u110 110),(R (R Z6755 u30 30) u94 94),(R Z1995 u110 110),(R Z1995 u110 110)⟩,⟨(R u113 Z2924 113),Z7648,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z315,Z4249,Z315,Z315⟩,⟨(R u91 Z1296 91),Z5286,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u107 Z2230 107),(R (R (R Z7003 u30 30) u40 40) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3237,(R (R (R Z7784 u30 30) u40 40) u94 94),Z3237,Z3237⟩⟩,⟨⟨(R u107 Z545 107),Z4553,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1515 u94 94) u95 95),Z5633,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R (R Z2456 u40 40) u64 64),Z7235,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,Z3500⟩,⟨⟨(R Z775 u95 95),Z4959,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R u107 Z1828 107),(R Z6108 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u60 (R u56 Z2639 56) 60),(R Z7389 u16 16),(R u60 (R u56 Z2639 56) 60),(R u60 (R u56 Z2639 56) 60)⟩,Z3684⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4120,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R Z1121 u30 30),(R Z5158 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2046,(R (R Z6852 u30 30) u94 94),Z2046,Z2046⟩,⟨Z2992,(R Z7675 u40 40),Z2992,Z2992⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z4337,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R Z1333 u30 30),Z5454,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7036 u64 64),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3322,(R Z7819 u40 40),Z3322,Z3322⟩⟩,⟨⟨(R Z590 u16 16),Z4592,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5726,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R Z7279 u40 40),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3564⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5006,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1873,(R Z6286 u16 16),Z1873,Z1873⟩,⟨(R u113 Z2719 113),(R (R (R Z7453 u30 30) u94 94) u95 95),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z960 u20 20) u27 27),Z5041,(R (R Z960 u20 20) u27 27),(R (R Z960 u20 20) u27 27)⟩,⟨(R u109 Z1918 109),(R Z6546 u40 40),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2787,(R (R (R Z7532 u30 30) u83 83) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z227 65),(R Z4166 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1190 87),Z5216,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2173,(R Z6921 u16 16),Z2173,Z2173⟩,⟨(R u45 Z3117 45),(R (R (R Z7735 u30 30) u40 40) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z472,Z4432,Z472,Z472⟩,⟨(R (R u91 (R Z1411 u83 83) 91) u95 95),Z5487,(R (R u91 (R Z1411 u83 83) 91) u95 95),(R (R u91 (R Z1411 u83 83) 91) u95 95)⟩,⟨(R u45 Z2310 45),(R (R (R Z7139 u30 30) u40 40) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3412⟩,⟨⟨(R u45 Z622 45),Z4692,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1754,Z5774,Z1754,Z1754⟩,⟨(R u49 Z2526 49),(R Z7339 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 (R Z1040 u83 83) 84),(R Z5092 u78 78),(R u84 (R Z1040 u83 83) 84),(R u84 (R Z1040 u83 83) 84)⟩,⟨Z1972,(R Z6658 u40 40),Z1972,Z1972⟩,⟨(R u56 Z2841 56),(R (R Z7600 u30 30) u94 94),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z283,Z4210,Z283,Z283⟩,⟨Z1254,Z5263,Z1254,Z1254⟩,⟨(R u43 Z2214 43),(R Z6963 u95 95),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 Z3189 126),(R (R (R (R Z7770 u30 30) u40 40) u94 94) u95 95),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z507 u78 78),Z4520,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u84 Z1453 84),Z5610,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2334 45),(R Z7185 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3462⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4927,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1782,Z5846,Z1782,Z1782⟩,⟨Z2575,(R (R (R Z7368 u16 16) u30 30) u94 94),Z2575,Z2575⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4084,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1096,(R Z5139 u78 78),Z1096,Z1096⟩,⟨(R Z2020 u40 40),(R (R Z6784 u30 30) u94 94),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2942,(R (R (R Z7652 u30 30) u94 94) u95 95),Z2942,Z2942⟩⟩,⟨⟨Z341,Z4319,Z341,Z341⟩,⟨Z1310,Z5293,Z1310,Z1310⟩,⟨(R u107 Z2236 107),(R (R Z7007 u30 30) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3260 u95 95),(R (R Z7788 u30 30) u94 94),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4558,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨Z1575,Z5646,Z1575,Z1575⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R Z7248 u30 30) u94 94),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3506⟩,⟨⟨Z813,Z4980,Z813,Z813⟩,⟨Z1841,Z6174,Z1841,Z1841⟩,⟨(R (R Z2675 u120 120) u124 124),(R (R Z7396 u16 16) u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩,Z3708⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4130 u78 78),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1127,(R Z5165 u78 78),Z1127,Z1127⟩,⟨Z2077,(R Z6869 u40 40),Z2077,Z2077⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7684 u64 64),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4345,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1342,Z5458,Z1342,Z1342⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7055 u16 16),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨Z3335,(R Z7834 u40 40),Z3335,Z3335⟩⟩,⟨⟨Z596,Z4618,Z596,Z596⟩,⟨Z1670,Z5737,Z1670,Z1670⟩,⟨(R u113 Z2509 113),Z7283,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3581⟩,⟨⟨(R Z904 u20 20),Z5013,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1877,(R (R Z6314 u30 30) u94 94),Z1877,Z1877⟩,⟨Z2731,(R (R Z7457 u30 30) u94 94),Z2731,Z2731⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3854,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1028 84),(R Z5058 u78 78),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u109 Z1931 109),(R (R Z6582 u30 30) u94 94),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u56 Z2793 56),(R (R (R Z7536 u30 30) u83 83) u94 94),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4172 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R u87 Z1198 87) u95 95),Z5237,(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2178,(R Z6927 u16 16),Z2178,Z2178⟩,⟨(R u45 Z3125 45),(R (R (R Z7740 u30 30) u64 64) u94 94),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z477,Z4448,Z477,Z477⟩,⟨(R u60 Z1426 60),Z5494,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2320 109),(R (R Z7143 u30 30) u94 94),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3433⟩,⟨⟨(R u45 Z634 45),(R Z4908 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1769,Z5795,Z1769,Z1769⟩,⟨(R u49 Z2531 49),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3885,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1064 u23 23),(R Z5096 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1981,Z6690,Z1981,Z1981⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R (R Z7604 u30 30) u64 64) u94 94),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z296 u72 72),Z4220,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1279,Z5270,Z1279,Z1279⟩,⟨(R u43 Z2222 43),Z6978,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R (R (R Z7776 u30 30) u40 40) u94 94),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z511 u78 78),Z4530,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1489 u30 30),Z5618,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7201 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3467⟩,⟨⟨(R Z748 u16 16),Z4931,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1793 43),(R Z6038 u16 16),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2602 113),(R (R (R Z7376 u16 16) u64 64) u95 95),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4097,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1102,(R Z5143 u78 78),Z1102,Z1102⟩,⟨Z2025,(R (R Z6820 u30 30) u94 94),Z2025,Z2025⟩,⟨(R u60 Z2960 60),(R (R Z7656 u30 30) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u87 Z345 87),Z4328,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1317,Z5432,Z1317,Z1317⟩,⟨(R u107 Z2240 107),(R Z7016 u40 40),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3293 126),(R (R Z7792 u30 30) u94 94),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z565,Z4566,Z565,Z565⟩,⟨(R (R Z1593 u23 23) u27 27),Z5711,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨Z2481,(R (R Z7258 u30 30) u94 94),Z2481,Z2481⟩,Z3522⟩,⟨⟨(R Z826 u78 78),Z4984,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1859 u40 40),(R Z6210 u40 40),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u49 Z2693 49),(R (R Z7414 u30 30) u94 94),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3715⟩⟩,⟨⟨⟨Z182,(R Z4140 u78 78),Z182,Z182⟩,⟨Z1134,(R Z5172 u78 78),Z1134,Z1134⟩,⟨(R (R Z2098 u72 72) u120 120),(R (R Z6892 u30 30) u94 94),(R (R Z2098 u72 72) u120 120),(R (R Z2098 u72 72) u120 120)⟩,⟨(R u107 Z3042 107),(R Z7696 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u65 Z440 65),Z4351,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,Z5465,Z1353,Z1353⟩,⟨(R u107 Z2273 107),(R (R Z7062 u16 16) u40 40),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3357,(R (R Z7841 u40 40) u64 64),Z3357,Z3357⟩⟩,⟨⟨Z606,Z4628,Z606,Z606⟩,⟨(R (R Z1674 u94 94) u95 95),Z5753,(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u113 Z2513 113),(R Z7291 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3589⟩,⟨⟨(R u84 Z920 84),Z5020,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1884,(R (R (R Z6368 u30 30) u83 83) u94 94),Z1884,Z1884⟩,⟨(R u56 Z2746 56),(R Z7468 u40 40),(R u56 Z2746 56),(R u56 Z2746 56)⟩,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3810,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z925 84),Z5028,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1889,(R Z6470 u40 40),Z1889,Z1889⟩,⟨(R u126 Z2769 126),(R Z7502 u83 83),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4150 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1144,(R Z5186 u78 78),Z1144,Z1144⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z6908 u30 30) u94 94),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u60 Z3067 60),(R (R Z7703 u30 30) u94 94),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z460,Z4425,Z460,Z460⟩,⟨(R Z1359 u94 94),Z5473,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u45 Z2299 45),(R (R (R Z7086 u30 30) u83 83) u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3384⟩,⟨⟨Z612,Z4648,Z612,Z612⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5761,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3610⟩⟩,⟨⟨⟨Z35,Z3862,Z35,Z35⟩,⟨(R u84 Z1033 84),(R Z5065 u78 78),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1962,(R (R Z6594 u30 30) u94 94),Z1962,Z1962⟩,⟨(R u87 Z2828 87),Z7574,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z256,Z4195,Z256,Z256⟩,⟨(R u56 Z1216 56),Z5242,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2202 u110 110),(R (R Z6937 u30 30) u94 94),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u109 Z3143 109),(R (R Z7758 u40 40) u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z489,Z4467,Z489,Z489⟩,⟨(R u91 (R u84 Z1441 84) 91),Z5600,(R u91 (R u84 Z1441 84) 91),(R u91 (R u84 Z1441 84) 91)⟩,⟨(R u109 Z2325 109),(R Z7176 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3451⟩,⟨⟨(R u109 Z664 109),(R Z4914 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1775,Z5817,Z1775,Z1775⟩,⟨(R u113 Z2552 113),(R (R Z7361 u16 16) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4056,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1072 87),(R Z5118 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1991 u110 110),(R Z6730 u64 64),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u49 Z2902 49),(R (R Z7643 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u8 Z302 8),Z4232,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1287,Z5279,Z1287,Z1287⟩,⟨(R u107 Z2227 107),(R Z7000 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z3234 u64 64),(R (R (R Z7781 u30 30) u64 64) u94 94),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u43 Z525 43),Z4550,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1510,Z5626,Z1510,Z1510⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7232 u40 40),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3495⟩,⟨⟨Z772,Z4956,Z772,Z772⟩,⟨(R u107 Z1818 107),(R Z6078 u40 40),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2626 u83 83),(R (R Z7386 u16 16) u40 40),(R Z2626 u83 83),(R Z2626 u83 83)⟩,Z3680⟩⟩,⟨⟨⟨Z141,Z4117,Z141,Z141⟩,⟨Z1114,(R Z5151 u78 78),Z1114,Z1114⟩,⟨Z2038,(R (R Z6849 u30 30) u94 94),Z2038,Z2038⟩,⟨(R u126 Z2989 126),(R Z7667 u40 40),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u8 Z359 8),Z4333,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1328 u30 30),Z5437,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7026 u40 40) u64 64),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3317,(R (R Z7805 u40 40) u95 95),Z3317,Z3317⟩⟩,⟨⟨(R Z587 u16 16),Z4572,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5719,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2495 49),(R (R Z7263 u30 30) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3553⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5003,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1867,(R (R Z6270 u16 16) u40 40),Z1867,Z1867⟩,⟨(R u113 Z2713 113),(R Z7443 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3826,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z957 u20 20) u23 23) u27 27),Z5035,(R (R (R Z957 u20 20) u23 23) u27 27),(R (R (R Z957 u20 20) u23 23) u27 27)⟩,⟨(R u45 Z1899 45),(R (R Z6498 u30 30) u94 94),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2779,(R (R Z7525 u40 40) u83 83),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z221 65),(R Z4160 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u87 Z1177 87),Z5213,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R (R u60 Z3077 60) u64 64),Z7727,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z469,Z4429,Z469,Z469⟩,⟨(R (R u91 (R Z1408 u83 83) 91) u95 95),Z5480,(R (R u91 (R Z1408 u83 83) 91) u95 95),(R (R u91 (R Z1408 u83 83) 91) u95 95)⟩,⟨(R u45 Z2307 45),(R (R Z7119 u30 30) u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3394⟩,⟨⟨Z616,Z4674,Z616,Z616⟩,⟨Z1742,Z5768,Z1742,Z1742⟩,⟨Z2522,(R (R Z7335 u16 16) u95 95),Z2522,Z2522⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3868,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 (R Z1037 u83 83) 84),(R Z5072 u78 78),(R u84 (R Z1037 u83 83) 84),(R u84 (R Z1037 u83 83) 84)⟩,⟨(R Z1967 u40 40),(R Z6630 u40 40),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u87 Z2832 87),(R (R (R Z7597 u30 30) u94 94) u95 95),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u8 Z263 8),Z4203,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u87 Z1229 87),Z5260,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R Z2206 u110 110),(R (R (R Z6950 u30 30) u83 83) u94 94),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u109 Z3151 109),Z7763,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z501,Z4515,Z501,Z501⟩,⟨(R u91 (R u84 Z1447 84) 91),Z5607,(R u91 (R u84 Z1447 84) 91),(R u91 (R u84 Z1447 84) 91)⟩,⟨(R u45 Z2330 45),(R Z7181 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3456⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4922,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1779,Z5831,Z1779,Z1779⟩,⟨(R u113 Z2556 113),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4078,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1083 87),(R Z5122 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1996,(R Z6767 u16 16),Z1996,Z1996⟩,⟨(R u113 Z2928 113),Z7649,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z318,Z4252,Z318,Z318⟩,⟨Z1305,Z5287,Z1305,Z1305⟩,⟨(R u107 Z2232 107),(R (R Z7004 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3238,(R (R (R Z7785 u30 30) u40 40) u94 94),Z3238,Z3238⟩⟩,⟨⟨(R u107 Z547 107),Z4554,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R Z1516 u94 94) u95 95),Z5637,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7237 u64 64),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,Z3501⟩,⟨⟨(R Z776 u95 95),Z4960,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R u107 Z1830 107),(R (R Z6134 u30 30) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u60 (R u56 Z2645 56) 60),(R (R Z7391 u16 16) u64 64),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩,Z3686⟩⟩,⟨⟨⟨(R u8 Z154 8),(R Z4122 u78 78),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1122,(R Z5159 u78 78),Z1122,Z1122⟩,⟨Z2047,(R (R Z6853 u30 30) u94 94),Z2047,Z2047⟩,⟨(R Z2996 u124 124),(R Z7676 u40 40),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z4341,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1335,Z5455,Z1335,Z1335⟩,⟨(R u43 Z2249 43),(R (R Z7044 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3325,(R (R Z7822 u40 40) u64 64),Z3325,Z3325⟩⟩,⟨⟨(R Z591 u16 16),Z4596,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5731,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),(R Z7280 u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3566⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5007,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1874,(R (R Z6290 u16 16) u64 64),Z1874,Z1874⟩,⟨(R u113 Z2720 113),(R (R Z7454 u30 30) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z962 u23 23) u27 27),Z5042,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u109 Z1924 109),(R (R Z6574 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u56 Z2789 56),(R (R (R (R Z7533 u30 30) u40 40) u83 83) u94 94),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4167 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R u87 (R Z1195 u83 83) 87) u95 95),Z5217,(R (R u87 (R Z1195 u83 83) 87) u95 95),(R (R u87 (R Z1195 u83 83) 87) u95 95)⟩,⟨Z2175,(R Z6922 u16 16),Z2175,Z2175⟩,⟨(R u45 Z3119 45),(R (R Z7736 u30 30) u94 94),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z473,Z4436,Z473,Z473⟩,⟨(R (R u91 (R Z1412 u83 83) 91) u95 95),Z5488,(R (R u91 (R Z1412 u83 83) 91) u95 95),(R (R u91 (R Z1412 u83 83) 91) u95 95)⟩,⟨(R u45 Z2311 45),(R (R Z7140 u30 30) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3413⟩,⟨⟨(R u45 Z625 45),Z4706,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1755,Z5778,Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R Z7340 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3882,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1041 84),(R Z5093 u78 78),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1973,Z6674,Z1973,Z1973⟩,⟨(R u56 Z2844 56),(R (R Z7601 u30 30) u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z292,Z4212,Z292,Z292⟩,⟨Z1261,Z5267,Z1261,Z1261⟩,⟨(R u43 Z2216 43),Z6967,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u126 Z3195 126),(R (R (R Z7771 u30 30) u94 94) u95 95),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z508 u78 78),Z4524,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u84 Z1456 84),Z5611,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2336 45),(R (R Z7187 u16 16) u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3463⟩,⟨⟨Z724,Z4928,Z724,Z724⟩,⟨Z1784,Z5856,Z1784,Z1784⟩,⟨(R u49 Z2576 49),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4088,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1098,(R Z5140 u78 78),Z1098,Z1098⟩,⟨(R Z2021 u40 40),Z6786,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2946,(R (R Z7653 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u87 Z342 87),Z4320,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1311,Z5298,Z1311,Z1311⟩,⟨(R u107 Z2237 107),(R (R (R Z7008 u30 30) u64 64) u94 94),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3261 u95 95),(R (R Z7789 u30 30) u94 94),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u107 Z556 107),Z4560,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1576,Z5708,Z1576,Z1576⟩,⟨Z2478,(R Z7251 u40 40),Z2478,Z2478⟩,Z3517⟩,⟨⟨Z822,Z4981,Z822,Z822⟩,⟨Z1852,Z6194,Z1852,Z1852⟩,⟨Z2681,(R Z7398 u83 83),Z2681,Z2681⟩,Z3710⟩⟩,⟨⟨⟨Z176,(R Z4131 u78 78),Z176,Z176⟩,⟨Z1128,(R Z5166 u78 78),Z1128,Z1128⟩,⟨Z2080,(R (R Z6873 u40 40) u64 64),Z2080,Z2080⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7686 u64 64),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u1 Z414 1),Z4347,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1343,Z5459,Z1343,Z1343⟩,⟨(R u107 Z2269 107),(R Z7056 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3337,(R (R Z7836 u40 40) u64 64),Z3337,Z3337⟩⟩,⟨⟨Z602,Z4620,Z602,Z602⟩,⟨Z1671,Z5738,Z1671,Z1671⟩,⟨(R u113 Z2510 113),Z7284,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3582⟩,⟨⟨(R Z905 u20 20),Z5014,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1879,(R (R Z6315 u30 30) u94 94),Z1879,Z1879⟩,⟨Z2734,(R (R Z7458 u30 30) u94 94),Z2734,Z2734⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3858,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1029 84),(R Z5060 u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u109 Z1936 109),(R (R Z6584 u30 30) u94 94),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u56 Z2795 56),(R (R (R Z7537 u30 30) u83 83) u94 94),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4186 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u87 (R Z1199 u83 83) 87) u95 95),Z5238,(R (R u87 (R Z1199 u83 83) 87) u95 95),(R (R u87 (R Z1199 u83 83) 87) u95 95)⟩,⟨Z2179,(R Z6929 u16 16),Z2179,Z2179⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R Z7742 u40 40) u95 95),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z478,Z4450,Z478,Z478⟩,⟨(R u60 Z1429 60),Z5498,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2321 109),(R (R (R Z7144 u30 30) u64 64) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3434⟩,⟨⟨(R u109 Z657 109),(R Z4910 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1770,Z5801,Z1770,Z1770⟩,⟨(R u49 Z2532 49),(R (R Z7354 u16 16) u95 95),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1065 u23 23),(R Z5097 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1982,(R Z6698 u64 64),Z1982,Z1982⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R Z7634 u30 30) u94 94),(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4224,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u91 Z1281 91),Z5271,(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨(R u43 Z2223 43),(R Z6981 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R Z7777 u30 30) u94 94),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨Z512,Z4532,Z512,Z512⟩,⟨(R Z1490 u30 30),Z5619,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7206 u30 30) u83 83) u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3488⟩,⟨⟨(R Z749 u16 16),Z4932,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1801 43),(R Z6039 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2603 113),(R Z7378 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4099,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1105,(R Z5147 u78 78),Z1105,Z1105⟩,⟨Z2028,(R (R Z6830 u30 30) u94 94),Z2028,Z2028⟩,⟨(R u60 Z2961 60),(R (R Z7657 u30 30) u94 94),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u87 Z346 87),Z4329,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1321,Z5433,Z1321,Z1321⟩,⟨(R u107 Z2241 107),(R Z7021 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3294 126),(R (R (R Z7793 u30 30) u64 64) u94 94),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z567,Z4568,Z567,Z567⟩,⟨(R (R Z1594 u23 23) u27 27),Z5712,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R Z2482 u110 110),(R (R (R Z7259 u30 30) u40 40) u94 94),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3524⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4985,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R Z1862 u40 40),(R Z6246 u16 16),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u49 Z2694 49),Z7419,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3716⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4145 u78 78),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1137,(R Z5173 u78 78),Z1137,Z1137⟩,⟨(R (R Z2099 u72 72) u120 120),(R Z6895 u40 40),(R (R Z2099 u72 72) u120 120),(R (R Z2099 u72 72) u120 120)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R Z7698 u30 30) u94 94),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R u65 Z446 65),Z4352,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1354 u94 94),Z5466,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2275 107),(R Z7063 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3359,(R Z7845 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z608,Z4632,Z608,Z608⟩,⟨(R Z1676 u95 95),Z5754,(R Z1676 u95 95),(R Z1676 u95 95)⟩,⟨(R u113 Z2514 113),(R Z7297 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3591⟩,⟨⟨(R u84 Z921 84),Z5021,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1885,(R (R Z6414 u30 30) u94 94),Z1885,Z1885⟩,⟨(R u56 Z2747 56),(R Z7475 u40 40),(R u56 Z2747 56),(R u56 Z2747 56)⟩,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3813,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z926,Z5029,Z926,Z926⟩,⟨Z1890,Z6474,Z1890,Z1890⟩,⟨Z2770,(R (R (R Z7503 u30 30) u83 83) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z200 1),(R Z4152 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1145 u94 94),Z5209,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6910,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R (R Z7704 u30 30) u64 64) u94 94),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z462,Z4426,Z462,Z462⟩,⟨(R u91 Z1389 91),Z5474,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u45 Z2300 45),(R (R Z7098 u30 30) u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3388⟩,⟨⟨Z613,Z4652,Z613,Z613⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5762,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),(R Z7328 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3863,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1034 84),(R Z5066 u78 78),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1964 u40 40),(R (R Z6596 u30 30) u94 94),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u87 Z2829 87),(R (R Z7579 u30 30) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u8 Z258 8),Z4196,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5246,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R Z2203 u110 110),Z6939,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u109 Z3145 109),Z7759,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z495,Z4468,Z495,Z495⟩,⟨(R u91 Z1442 91),Z5601,(R u91 Z1442 91),(R u91 Z1442 91)⟩,⟨(R u109 Z2326 109),(R Z7178 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3452⟩,⟨⟨(R Z665 u78 78),(R Z4915 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1776,Z5822,Z1776,Z1776⟩,⟨(R u113 Z2553 113),(R (R (R (R Z7362 u16 16) u30 30) u94 94) u95 95),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4064,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,(R Z5119 u78 78),Z1076,Z1076⟩,⟨(R Z1993 u110 110),(R Z6732 u16 16),(R Z1993 u110 110),(R Z1993 u110 110)⟩,⟨Z2916,(R Z7646 u40 40),Z2916,Z2916⟩⟩,⟨⟨(R u8 Z305 8),Z4234,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u91 Z1292 91),Z5280,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u107 Z2228 107),(R (R (R Z7001 u30 30) u94 94) u95 95),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3235 u64 64),(R (R (R Z7782 u30 30) u40 40) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u43 Z530 43),Z4551,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R Z1513 u94 94) u95 95),Z5631,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7233,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3496⟩,⟨⟨(R Z773 u95 95),Z4957,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R u107 Z1819 107),Z6089,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,(R (R (R Z7387 u16 16) u40 40) u64 64),Z2628,Z2628⟩,Z3682⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4118,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R Z1116 u30 30),(R Z5152 u78 78),(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z2043,(R (R (R Z6850 u30 30) u40 40) u94 94),Z2043,Z2043⟩,⟨(R u126 Z2990 126),(R Z7673 u40 40),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u8 Z365 8),Z4335,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R Z1330 u30 30),Z5438,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2246 43),(R Z7030 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3319,(R (R Z7816 u64 64) u95 95),Z3319,Z3319⟩⟩,⟨⟨(R Z588 u16 16),Z4586,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5724,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2496 49),(R (R (R Z7264 u30 30) u64 64) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3555⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5004,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1869,(R (R Z6272 u16 16) u40 40),Z1869,Z1869⟩,⟨(R u113 Z2714 113),(R (R Z7444 u30 30) u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3827,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z958 u20 20) u23 23) u27 27),Z5036,(R (R (R Z958 u20 20) u23 23) u27 27),(R (R (R Z958 u20 20) u23 23) u27 27)⟩,⟨(R u45 Z1905 45),(R (R Z6534 u30 30) u94 94),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u126 Z2780 126),(R (R Z7530 u64 64) u83 83),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4164 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1178 87),Z5214,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6918 u16 16) u83 83),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R (R Z7733 u30 30) u94 94) u95 95),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z470,Z4430,Z470,Z470⟩,⟨(R (R u91 Z1409 91) u95 95),Z5482,(R (R u91 Z1409 91) u95 95),(R (R u91 Z1409 91) u95 95)⟩,⟨(R u45 Z2308 45),(R (R Z7128 u30 30) u94 94),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3395⟩,⟨⟨Z617,Z4676,Z617,Z617⟩,⟨Z1745,Z5769,Z1745,Z1745⟩,⟨(R u49 Z2524 49),(R (R Z7337 u16 16) u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 (R Z1038 u83 83) 84),(R Z5089 u78 78),(R u84 (R Z1038 u83 83) 84),(R u84 (R Z1038 u83 83) 84)⟩,⟨(R Z1969 u40 40),(R Z6650 u64 64),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u87 Z2833 87),(R (R Z7598 u30 30) u94 94),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z267,Z4204,Z267,Z267⟩,⟨(R u87 (R u84 Z1232 84) 87),Z5261,(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨(R u43 Z2212 43),Z6959,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3185 126),(R Z7767 u64 64),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨Z505,Z4516,Z505,Z505⟩,⟨(R u84 Z1450 84),Z5608,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2331 45),(R (R Z7182 u16 16) u40 40),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3458⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4924,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1780,Z5838,Z1780,Z1780⟩,⟨(R u113 Z2557 113),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3660⟩⟩,⟨⟨⟨Z87,Z4080,Z87,Z87⟩,⟨Z1093,(R Z5126 u78 78),Z1093,Z1093⟩,⟨(R Z2017 u40 40),(R (R (R Z6770 u16 16) u30 30) u94 94),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨(R u113 Z2934 113),Z7650,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z326 u23 23),Z4317,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1307,Z5291,Z1307,Z1307⟩,⟨(R u107 Z2233 107),(R (R Z7005 u30 30) u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3242,(R (R (R (R Z7786 u30 30) u40 40) u64 64) u94 94),Z3242,Z3242⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4555,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R Z1517 u94 94),Z5638,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7239 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3503⟩,⟨⟨Z809,Z4961,Z809,Z809⟩,⟨Z1833,(R (R Z6136 u30 30) u94 94),Z1833,Z1833⟩,⟨(R u84 Z2664 84),(R Z7392 u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3688⟩⟩,⟨⟨⟨(R u8 Z159 8),(R Z4124 u78 78),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1124,(R Z5160 u78 78),Z1124,Z1124⟩,⟨Z2048,(R (R Z6854 u30 30) u94 94),Z2048,Z2048⟩,⟨Z2999,(R (R Z7677 u40 40) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z4343,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1336,Z5456,Z1336,Z1336⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7047 u40 40),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3327,(R Z7826 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z592,Z4600,Z592,Z592⟩,⟨Z1668,Z5732,Z1668,Z1668⟩,⟨(R u113 Z2507 113),(R Z7281 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3569⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5011,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1875,(R (R Z6292 u16 16) u64 64),Z1875,Z1875⟩,⟨(R u113 Z2725 113),(R (R (R Z7455 u30 30) u40 40) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1026 84),Z5046,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u109 Z1925 109),(R (R Z6576 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u56 Z2790 56),(R (R (R Z7534 u30 30) u83 83) u94 94),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4168 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u87 (R Z1196 u83 83) 87) u95 95),Z5221,(R (R u87 (R Z1196 u83 83) 87) u95 95),(R (R u87 (R Z1196 u83 83) 87) u95 95)⟩,⟨Z2176,(R (R (R Z6923 u16 16) u30 30) u94 94),Z2176,Z2176⟩,⟨(R u45 Z3121 45),(R (R Z7737 u30 30) u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z475,Z4440,Z475,Z475⟩,⟨Z1413,Z5489,Z1413,Z1413⟩,⟨(R u45 Z2312 45),(R (R Z7141 u30 30) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3417⟩,⟨⟨(R u45 Z627 45),Z4708,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1756,Z5782,Z1756,Z1756⟩,⟨(R u49 Z2529 49),(R (R Z7342 u16 16) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3883,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1042,(R Z5094 u78 78),Z1042,Z1042⟩,⟨Z1975,Z6677,Z1975,Z1975⟩,⟨(R u56 Z2847 56),(R (R Z7602 u30 30) u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4214,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1276 u27 27),Z5268,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u43 Z2218 43),(R (R Z6973 u30 30) u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R (R (R Z7772 u30 30) u94 94) u95 95),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z509,Z4526,Z509,Z509⟩,⟨Z1466,Z5612,Z1466,Z1466⟩,⟨(R u45 Z2338 45),(R (R Z7193 u30 30) u94 94),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3464⟩,⟨⟨(R Z746 u16 16),Z4929,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z5994 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2579 49),(R (R Z7372 u16 16) u95 95),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4092,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1099,(R Z5141 u78 78),Z1099,Z1099⟩,⟨Z2022,(R (R (R Z6797 u30 30) u83 83) u94 94),Z2022,Z2022⟩,⟨(R u60 Z2949 60),(R (R (R Z7654 u30 30) u40 40) u94 94),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u87 Z343 87),Z4325,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1315,Z5302,Z1315,Z1315⟩,⟨(R u107 Z2238 107),(R (R Z7010 u40 40) u95 95),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3262 u95 95),(R (R (R Z7790 u30 30) u64 64) u94 94),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4562,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1582,Z5709,Z1582,Z1582⟩,⟨Z2479,Z7254,Z2479,Z2479⟩,Z3519⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4982,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1853,(R (R Z6198 u30 30) u94 94),Z1853,Z1853⟩,⟨(R u49 Z2682 49),(R (R (R Z7402 u30 30) u83 83) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3712⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4132 u78 78),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1131,(R Z5167 u78 78),Z1131,Z1131⟩,⟨Z2086,(R Z6877 u64 64),Z2086,Z2086⟩,⟨(R u107 Z3037 107),(R Z7687 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u65 Z434 65),Z4349,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,Z5463,Z1347,Z1347⟩,⟨(R u107 Z2270 107),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3339,(R Z7837 u40 40),Z3339,Z3339⟩⟩,⟨⟨Z603,Z4624,Z603,Z603⟩,⟨(R (R Z1672 u94 94) u95 95),Z5742,(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u113 Z2511 113),(R Z7286 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3585⟩,⟨⟨(R Z906 u20 20),Z5015,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1880,(R (R Z6316 u30 30) u94 94),Z1880,Z1880⟩,⟨(R u56 Z2737 56),(R (R Z7459 u30 30) u94 94),(R u56 Z2737 56),(R u56 Z2737 56)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1030 84),(R Z5062 u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1939,(R (R Z6586 u30 30) u94 94),Z1939,Z1939⟩,⟨Z2801,(R (R (R (R Z7538 u30 30) u64 64) u83 83) u94 94),Z2801,Z2801⟩⟩,⟨⟨Z247,(R Z4188 u78 78),Z247,Z247⟩,⟨(R (R u87 (R Z1200 u83 83) 87) u95 95),Z5239,(R (R u87 (R Z1200 u83 83) 87) u95 95),(R (R u87 (R Z1200 u83 83) 87) u95 95)⟩,⟨Z2195,(R (R Z6931 u16 16) u64 64),Z2195,Z2195⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R Z7747 u64 64) u95 95),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z480,Z4452,Z480,Z480⟩,⟨(R u60 Z1432 60),Z5502,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2322 109),(R Z7158 u40 40),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3436⟩,⟨⟨(R u109 Z659 109),(R Z4911 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1771,Z5802,Z1771,Z1771⟩,⟨(R u113 Z2549 113),(R Z7355 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4050 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1068 u23 23),(R Z5101 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1985,(R Z6715 u16 16),Z1985,Z1985⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),Z7638,(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩⟩,⟨⟨(R Z298 u78 78),Z4228,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u91 Z1283 91),Z5272,(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u43 Z2224 43),(R (R Z6983 u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7778 u30 30) u94 94),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u43 Z516 43),Z4534,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1491 u30 30),Z5620,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7218 u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3489⟩,⟨⟨Z751,Z4936,Z751,Z751⟩,⟨(R u43 Z1802 43),(R (R Z6066 u30 30) u94 94),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2604 113),(R Z7381 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4100,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1107,(R Z5148 u78 78),Z1107,Z1107⟩,⟨Z2032,(R (R Z6839 u30 30) u94 94),Z2032,Z2032⟩,⟨(R u60 Z2962 60),(R (R Z7658 u30 30) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z348 u72 72),Z4330,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1322,Z5434,Z1322,Z1322⟩,⟨Z2242,(R Z7022 u40 40),Z2242,Z2242⟩,⟨Z3300,(R (R (R Z7795 u30 30) u64 64) u94 94),Z3300,Z3300⟩⟩,⟨⟨Z573,Z4569,Z573,Z573⟩,⟨(R (R Z1598 u23 23) u27 27),Z5716,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R Z2483 u110 110),(R (R Z7260 u30 30) u94 94),(R Z2483 u110 110),(R Z2483 u110 110)⟩,Z3530⟩,⟨⟨(R Z828 u72 72),Z4986,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1863 u40 40),(R (R (R Z6258 u16 16) u30 30) u94 94),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u49 Z2700 49),(R (R Z7425 u30 30) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3719⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4146 u78 78),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1140,(R Z5177 u78 78),Z1140,Z1140⟩,⟨(R (R Z2100 u72 72) u120 120),(R Z6900 u64 64),(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R (R Z7699 u30 30) u40 40) u94 94),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R u65 Z449 65),Z4365,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1355 u94 94),Z5467,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2277 107),(R Z7065 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3372,(R Z7847 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z609,Z4645,Z609,Z609⟩,⟨(R Z1677 u94 94),Z5755,(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u113 Z2515 113),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3595⟩,⟨⟨(R u84 Z922 84),Z5022,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1886,(R (R Z6416 u30 30) u94 94),Z1886,Z1886⟩,⟨(R u56 Z2750 56),(R (R Z7478 u40 40) u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3771⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44608 ok44608)
