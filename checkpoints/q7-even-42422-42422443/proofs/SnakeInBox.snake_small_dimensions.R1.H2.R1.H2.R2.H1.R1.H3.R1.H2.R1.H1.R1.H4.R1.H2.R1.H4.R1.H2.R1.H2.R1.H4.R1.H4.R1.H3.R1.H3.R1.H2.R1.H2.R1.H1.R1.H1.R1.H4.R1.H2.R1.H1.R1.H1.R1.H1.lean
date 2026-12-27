import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s26365 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12483354682) (lf 90117) (lf 90117)) (node (lf 12416589993) (lf 9298194935630231552044) (lf 12416589993) (lf 12416589993)) (node (lf 15638012103) (lf 1022420481854636088) (lf 15638012103) (lf 15638012103)) (node (lf 17114718439) (lf 7305739412282139934768) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812062219) (lf 927843786745823290) (lf 1812062219) (lf 1812062219)) (node (lf 11879678096) (lf 9298122883533751631926) (lf 11879678096) (lf 11879678096)) (node (lf 62127843434573) (lf 6124994650483552600078) (lf 62127843434573) (lf 62127843434573)) (node (lf 1153060609606975724) (lf 1153025970828460092) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12013756563) (lf 100067101294636) (lf 12013756563) (lf 12013756563)) (node (lf 466997) (lf 963883575726997582) (lf 466997) (lf 466997)) (node (lf 52233044189259) (lf 7305703368091958116372) (lf 52233044189259) (lf 52233044189259)) (lf 3178789)) (node (node (lf 12684894349) (lf 16912449620) (lf 12684894349) (lf 12684894349)) (node (lf 139650796044470) (lf 1022405085873045518) (lf 139650796044470) (lf 139650796044470)) (node (lf 9076870068535266394310) (lf 1044939577489866778) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473755))) (node (node (node (lf 1597575) (lf 16912449543) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 837768494254080052) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 124808529150032) (lf 13758980235) (lf 13758980235)) (node (lf 2007267) (lf 1044939578966261808) (lf 2007267) (lf 2007267))) (node (node (lf 9887797105876965343236) (lf 963882479503720524) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282388627) (lf 9371864826031473524794) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 6789194530728616263694) (lf 6107619411) (lf 6107619411)) (node (lf 9445881521099734106302) (lf 1153040264614051902) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10256777044238822162438) (lf 117659824472116) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 94905178124558541550600218) (lf 1135026961187029076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725718556749) (lf 855765299235373076) (lf 68725718556749) (lf 68725718556749)) (lf 3375413)) (node (node (lf 12013854883) (lf 15435956326) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 127558583746580) (lf 4765294659) (lf 4765294659)) (node (lf 909411) (lf 7674674284960909033504) (lf 909411) (lf 909411)) (lf 3359079))) (node (node (node (lf 122887) (lf 1135001673023848492) (lf 122887) (lf 122887)) (node (lf 97318390243469) (lf 1135006070466052148) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 1152999579327774732) (lf 114912724082829) (lf 114912724082829)) (node (lf 974935) (lf 127555160752176) (lf 974935) (lf 974935))) (node (node (lf 1140973581) (lf 117656804573268) (lf 1140973581) (lf 1140973581)) (node (lf 6936804533563976614036) (lf 981886980865081402) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544200349672429731908) (lf 1153029266276384782) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 3260681) (lf 1153035867104346182) (lf 3260681) (lf 3260681))) (node (node (lf 5972959257) (lf 139650191573046) (lf 5972959257) (lf 5972959257)) (node (lf 68723570860077) (lf 1026940569324912730) (lf 68723570860077) (lf 68723570860077)) (node (lf 17181638816) (lf 6494001593950499291158) (lf 17181638816) (lf 17181638816)) (lf 3440961)) (node (node (lf 125906229502117) (lf 8043600165833586163756) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 1022413883174158368) (lf 125907840344261) (lf 125907840344261)) (node (lf 1859755) (lf 1153025968949411872) (lf 1859755) (lf 1859755)) (lf 3391859))) (node (node (node (lf 1384583) (lf 837769595174993974) (lf 1384583) (lf 1384583)) (node (lf 2886000655) (lf 8412553067204515938358) (lf 2886000655) (lf 2886000655)) (node (lf 52232104501263) (lf 855760901323079692) (lf 52232104501263) (lf 52232104501263)) (node (lf 25233653816) (lf 882806688208945208) (lf 25233653816) (lf 25233653816))) (node (node (lf 14026940557) (lf 119855693824090) (lf 14026940557) (lf 14026940557)) (node (lf 135802102669463) (lf 1035940071327039564) (lf 135802102669463) (lf 135802102669463)) (node (lf 118211661586583) (lf 5903633724897170210836) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293461) (lf 140753059315792) (lf 3293461) (lf 3293461))) (node (node (lf 1270064576834265106) (lf 13691125836) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 1564735) (lf 1022398488668962828) (lf 1564735) (lf 1564735)) (node (lf 130307766132933) (lf 1153035863883120662) (lf 130307766132933) (lf 130307766132933)) (lf 3178833)) (node (node (lf 1035927981128999046) (lf 9371864818334892130348) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 127008023109831) (lf 846773493613166640) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906676941) (lf 1153018272636338212) (lf 15906676941) (lf 15906676941)) (lf 3416479)))) (node (node (node (node (lf 548871) (lf 1089620) (lf 548871) (lf 548871)) (node (lf 368683) (lf 6863008549512073887796) (lf 368683) (lf 368683)) (node (lf 14564335817) (lf 140749837197368) (lf 14564335817) (lf 14564335817)) (node (lf 1657386792662171728) (lf 1044936280431329328) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10403029131) (lf 963872583899070522) (lf 10403029131) (lf 10403029131)) (node (lf 3691421747) (lf 9371927874227233570870) (lf 3691421747) (lf 3691421747)) (node (lf 12396716465226405969936) (lf 1153006176531857422) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1139548161054703804) (lf 1153035866433257532) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 10182836929063844724740) (lf 117659287601196) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107974313) (lf 9371909873022863589454) (lf 101717107974313) (lf 101717107974313)) (node (lf 104576584825608357357961290) (lf 1153018271562596372) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3309861)) (node (node (lf 103364831690892) (lf 14362214486) (lf 103364831690892) (lf 103364831690892)) (node (lf 4228325425) (lf 1022425976594284558) (lf 4228325425) (lf 4228325425)) (node (lf 128108608659625) (lf 1153011675298037792) (lf 128108608659625) (lf 128108608659625)) (lf 3162463))) (node (node (node (lf 1335443) (lf 17046757502) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 918833285667848244) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504387) (lf 124809066037336) (lf 14698504387) (lf 14698504387)) (node (lf 2023635) (lf 882802290162434096) (lf 2023635) (lf 2023635))) (node (node (lf 13758472331) (lf 112159246647372) (lf 13758472331) (lf 13758472331)) (node (lf 33538930286629) (lf 9298086856935755857978) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569923) (lf 792711606051405838) (lf 14698569923) (lf 14698569923)) (node (lf 17249067261) (lf 140753059168318) (lf 17249067261) (lf 17249067261))) (node (node (lf 963853893275631750) (lf 12080513076) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105015911211163) (lf 1135033558256894036) (lf 105015911211163) (lf 105015911211163)) (node (lf 52232909938767) (lf 1044949472692011028) (lf 52232909938767) (lf 52232909938767)) (lf 3522869)) (node (node (lf 88253503491431971867082756) (lf 17046683760) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14161584323) (lf 1022425977131155478) (lf 14161584323) (lf 14161584323)) (node (lf 811051) (lf 1044936279357587488) (lf 811051) (lf 811051)) (lf 3539303))) (node (node (node (lf 1171591) (lf 918833288956182580) (lf 1171591) (lf 1171591)) (node (lf 130304812884133) (lf 8412697181293080428596) (lf 130304812884133) (lf 130304812884133)) (node (lf 1062963875027697860) (lf 6493974566855176880140) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523800631) (lf 7674692312553558081592) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214731789) (lf 8926396500) (lf 2214731789) (lf 2214731789)) (node (lf 9002857884217955877012) (lf 9298185936127558189114) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1153030365788028942) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 127556637130822) (lf 3195149) (lf 3195149))) (node (node (lf 12416393367) (lf 119859250413626) (lf 12416393367) (lf 12416393367)) (node (lf 68723570810925) (lf 9371981937213971415130) (lf 68723570810925) (lf 68723570810925)) (node (lf 827491) (lf 1153018271696814102) (lf 827491) (lf 827491)) (lf 3195205)) (node (node (lf 8412526040113556504708) (lf 837764094328520748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 1022431475360464928) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1941613) (lf 936836689597956128) (lf 1941613) (lf 1941613)) (lf 3539315))) (node (node (node (lf 1384581) (lf 100064484294710) (lf 1384581) (lf 1384581)) (node (lf 11142328850567661961230) (lf 7896125297933001785398) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 114912858300559) (lf 891789698342109196) (lf 114912858300559) (lf 114912858300559)) (node (lf 1007675) (lf 891813887597920312) (lf 1007675) (lf 1007675))) (node (node (lf 1204243) (lf 1144034161046044762) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 9298122895628379537484) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108004270019068054) (lf 6789077440436839301140) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227927) (lf 17181769820) (lf 3227927) (lf 3227927))) (node (node (lf 12550627467) (lf 117661569302606) (lf 12550627467) (lf 12550627467)) (node (lf 516151) (lf 1022413881831981068) (lf 516151) (lf 516151)) (node (lf 134705543946405) (lf 6493974574551758274586) (lf 134705543946405) (lf 134705543946405)) (lf 3391829)) (node (node (lf 3288670247) (lf 94565516869676) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489772093574) (lf 1022424879364341808) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15906480301) (lf 1153024869706203172) (lf 15906480301) (lf 15906480301)) (lf 3539325)))) (node (node (node (node (lf 548883) (lf 14630821978) (lf 548883) (lf 548883)) (node (lf 352267) (lf 8043600170231632674868) (lf 352267) (lf 352267)) (node (lf 5302231115) (lf 124807186989116) (lf 5302231115) (lf 5302231115)) (node (lf 1657386792527724592) (lf 7969840213335401267248) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 11476787339) (lf 1026922978682372154) (lf 11476787339) (lf 11476787339)) (node (lf 3959840803) (lf 1135007169977909302) (lf 3959840803) (lf 3959840803)) (node (lf 14027432137) (lf 7010483402019495477262) (lf 14027432137) (lf 14027432137)) (node (lf 14093884496544902398014) (lf 140750105591868) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12147925139) (lf 11543642156) (lf 12147925139) (lf 12147925139)) (node (lf 833265998702641304) (lf 9298194954321929224270) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 137453652033738) (lf 7305739396888977145876) (lf 137453652033738) (lf 137453652033738)) (lf 3440941)) (node (node (lf 158331889188880) (lf 126458467762266) (lf 158331889188880) (lf 158331889188880)) (node (lf 4094107681) (lf 124804099981326) (lf 4094107681) (lf 4094107681)) (node (lf 1049465172316979368) (lf 7010555469509138186272) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342687))) (node (node (node (lf 106501) (lf 837764097616855084) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651620) (lf 9371864822732938641460) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 51132727140427) (lf 17180680284) (lf 51132727140427) (lf 51132727140427)) (node (lf 1728691) (lf 1153030368069730352) (lf 1728691) (lf 1728691))) (node (node (lf 7527046280383705464964) (lf 113258623828046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11363464596172608782372) (lf 1144016568389894202) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 48933972369477) (lf 7674674275065304383502) (lf 48933972369477) (lf 48933972369477)) (node (lf 3260675) (lf 1153035866970128452) (lf 3260675) (lf 3260675))) (node (node (lf 1677910037) (lf 113261912113206) (lf 1677910037) (lf 1677910037)) (node (lf 9224218816401005428890) (lf 9298140915524447191126) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1576312102422495310) (lf 127553281703956) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3359035)) (node (node (lf 99517145063587) (lf 7600869300864496861228) (lf 99517145063587) (lf 99517145063587)) (node (lf 8338874188302428700867) (lf 127558583762966) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1958125) (lf 846764697050382368) (lf 1958125) (lf 1958125)) (lf 3285391))) (node (node (node (lf 204807) (lf 963869285364187188) (lf 204807) (lf 204807)) (node (lf 8707709976289488486564) (lf 9371927873127721943092) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1062962225558880396) (lf 6789194529629104635916) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114783959) (lf 1153024871048380472) (lf 17114783959) (lf 17114783959))) (node (node (lf 5436088337) (lf 139646903238740) (lf 5436088337) (lf 5436088337)) (node (lf 93696104730989123407855654) (lf 9372080998813587701818) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232641372183) (lf 1153035863346249742) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 140753059233862) (lf 3162383) (lf 3162383))) (node (node (lf 14563877013) (lf 138550948364346) (lf 14563877013) (lf 14563877013)) (node (lf 12685107373) (lf 1035953266137808996) (lf 12685107373) (lf 12685107373)) (node (lf 1876195) (lf 1044936278686498838) (lf 1876195) (lf 1876195)) (lf 3162439)) (node (node (lf 6912663591) (lf 9297996777246626889772) (lf 6912663591) (lf 6912663591)) (node (lf 56630151012419) (lf 127558583844896) (lf 56630151012419) (lf 56630151012419)) (node (lf 7584194605) (lf 127554086993952) (lf 7584194605) (lf 7584194605)) (lf 3424633))) (node (node (node (lf 1646737) (lf 981884783385329718) (lf 1646737) (lf 1646737)) (node (lf 401449) (lf 927841586313281590) (lf 401449) (lf 401449)) (node (lf 113813078204559) (lf 127552744816652) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056379) (lf 972878680756518968) (lf 2056379) (lf 2056379))) (node (node (lf 3422773267) (lf 1135033558861054054) (lf 3422773267) (lf 3422773267)) (node (lf 9076626847213796245654) (lf 1026932872743518284) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777753) (lf 7231844334202947633172) (lf 1777753) (lf 1777753)) (lf 3195163)) (node (node (lf 10805797013) (lf 13825343566) (lf 10805797013) (lf 10805797013)) (node (lf 8523341883) (lf 1022435872064864268) (lf 8523341883) (lf 8523341883)) (node (lf 9003074083391570215076) (lf 6936768489915630878746) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178841)) (node (node (lf 3825606697) (lf 9298122878036193493036) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 96763667775536) (lf 5436416071) (lf 5436416071)) (node (lf 7584211023) (lf 1044936279760240678) (lf 7584211023) (lf 7584211023)) (lf 3441023)))) (node (node (node (node (lf 1335429) (lf 917511) (lf 1335429) (lf 1335429)) (node (lf 12550774955) (lf 7527109350565335220276) (lf 12550774955) (lf 12550774955)) (node (lf 6107521091) (lf 1022435875957178438) (lf 6107521091) (lf 6107521091)) (node (lf 811059) (lf 1153024870511509552) (lf 811059) (lf 811059))) (node (node (lf 7453250302387237781643) (lf 1135009369000722439) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12148170915) (lf 8043699252721969889338) (lf 12148170915) (lf 12148170915)) (node (lf 5839167571) (lf 1153009475066789902) (lf 5839167571) (lf 5839167571)) (node (lf 141304358953151) (lf 1153030369009254462) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10256632912558071889926) (lf 102266661453876) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 33539064487963) (lf 117655261069396) (lf 33539064487963) (lf 33539064487963)) (node (lf 1126020317460381850) (lf 1044936278552281108) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3408175)) (node (node (lf 2885984291) (lf 126459138850916) (lf 2885984291) (lf 2885984291)) (node (lf 1441185969646010400) (lf 1022405086275698708) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 893027) (lf 1044931881311010848) (lf 893027) (lf 893027)) (lf 3424613))) (node (node (node (lf 1155205) (lf 94567060373548) (lf 1155205) (lf 1155205)) (node (lf 103915460059301) (lf 9298086853637220974644) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132727140365) (lf 17181769955) (lf 51132727140365) (lf 51132727140365)) (node (lf 16443547829) (lf 1153040263674527792) (lf 16443547829) (lf 16443547829))) (node (node (lf 927820697673220230) (lf 981897977524863054) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915996995733) (lf 9298122885732774887482) (lf 103915996995733) (lf 103915996995733)) (node (lf 51133264076869) (lf 1153024868229808142) (lf 51133264076869) (lf 51133264076869)) (node (lf 3383707) (lf 140753059217476) (lf 3383707) (lf 3383707))) (node (node (lf 2214797333) (lf 125356540198966) (lf 2214797333) (lf 2214797333)) (node (lf 4094124077) (lf 9298194958719975735382) (lf 4094124077) (lf 4094124077)) (node (lf 17248755873) (lf 6789095455934860443670) (lf 17248755873) (lf 17248755873)) (lf 3522875)) (node (node (lf 125906229436579) (lf 9297969755648862617644) (lf 125906229436579) (lf 125906229436579)) (node (lf 55531042086981) (lf 1022420479841370138) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958115) (lf 7305766425083811184672) (lf 1958115) (lf 1958115)) (lf 3457393))) (node (node (node (lf 598041) (lf 1135006071070359604) (lf 598041) (lf 598041)) (node (lf 8707709976289488437388) (lf 9372080995515052818484) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232238784583) (lf 1153018271025725452) (lf 52232238784583) (lf 52232238784583)) (node (lf 16577650871) (lf 855785090578890808) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879456911) (lf 1135024762902249558) (lf 11879456911) (lf 11879456911)) (node (lf 105015777091751) (lf 927853680941187148) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441748119) (lf 140747018567694) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178773) (lf 127557308219472) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 117661435084876) (lf 1269787) (lf 1269787)) (node (lf 139100905971885) (lf 9372081021903331885156) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876069) (lf 855766398881218582) (lf 1876069) (lf 1876069)) (lf 3391821)) (node (node (lf 127005875298467) (lf 8043699245025388494892) (lf 127005875298467) (lf 127005875298467)) (node (lf 118211393167559) (lf 127558583894054) (lf 118211393167559) (lf 118211393167559)) (node (lf 8389501005) (lf 140753058922528) (lf 8389501005) (lf 8389501005)) (lf 3187075))) (node (node (node (lf 7379454317793767374980) (lf 1135007170581987382) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7583703057) (lf 1144014369366638646) (lf 7583703057) (lf 7583703057)) (node (lf 1071971074416656526) (lf 7010429358823966933006) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1711436586065559612) (lf 140749837140024) (lf 1711436586065559612) (lf 1711436586065559612))) (node (node (lf 14161191059) (lf 138547525812336) (lf 14161191059) (lf 14161191059)) (node (lf 3825655861) (lf 9371981929517390020684) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 6789194534027151147028) (lf 14564384969) (lf 14564384969)) (lf 3211553)) (node (node (lf 12684845205) (lf 14630469716) (lf 12684845205) (lf 12684845205)) (node (lf 139650796044470) (lf 140746884407308) (lf 139650796044470) (lf 139650796044470)) (node (lf 108203214782563297027211302) (lf 1153018271965249562) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342681)) (node (node (lf 15637749927) (lf 9371927868729675431980) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 124806381682736) (lf 5973352521) (lf 5973352521)) (node (lf 909415) (lf 140753058971686) (lf 909415) (lf 909415)) (lf 11543814188))))) (node (node (node (node (node (lf 155653) (lf 13691314252) (lf 155653) (lf 155653)) (node (lf 15637815465) (lf 1135001672419770412) (lf 15637815465) (lf 15637815465)) (node (lf 14027399365) (lf 101161714286648) (lf 14027399365) (lf 14027399365)) (node (lf 16040911055) (lf 7674674293757002055728) (lf 16040911055) (lf 16040911055))) (node (node (lf 2885902347) (lf 102263507550266) (lf 2885902347) (lf 2885902347)) (node (lf 11879645328) (lf 8486484158687564480566) (lf 11879645328) (lf 11879645328)) (node (lf 62127843418185) (lf 7305586271203111387150) (lf 62127843418185) (lf 62127843418185)) (node (lf 9445872513900345131196) (lf 882808887232200764) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161240211) (lf 102266124582956) (lf 14161240211) (lf 14161240211)) (node (lf 3825639465) (lf 981897974504915022) (lf 3825639465) (lf 3825639465)) (node (lf 52233044189211) (lf 7674638249566820237332) (lf 52233044189211) (lf 52233044189211)) (lf 3195173)) (node (node (lf 12684796045) (lf 17046683732) (lf 12684796045) (lf 12684796045)) (node (lf 4228358201) (lf 1022407284896333838) (lf 4228358201) (lf 4228358201)) (node (lf 9076870068535266394278) (lf 1044949473094664218) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490139))) (node (node (node (lf 1204363) (lf 16912539772) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 9297996781644673400884) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198019) (lf 124808529166416) (lf 13893198019) (lf 13893198019)) (node (lf 2007251) (lf 1153025970023153712) (lf 2007251) (lf 2007251))) (node (node (lf 9887797121270128132100) (lf 981896877879017548) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12550824099) (lf 927843783457488954) (lf 12550824099) (lf 12550824099)) (node (lf 14698602707) (lf 7010555459613533536270) (lf 14698602707) (lf 14698602707)) (node (lf 1153061709118619838) (lf 104459913625662) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 118209782161559) (lf 119858847760436) (lf 118209782161559) (lf 118209782161559)) (node (lf 94905178124557991190806554) (lf 125351842578516) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1567303803656110156) (lf 855765299369590804) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3391797)) (node (node (lf 8338730055520019054755) (lf 138553901154406) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 1022405086409916438) (lf 5033730115) (lf 5033730115)) (node (lf 909387) (lf 7969822190140798730272) (lf 909387) (lf 909387)) (lf 3408231))) (node (node (node (lf 188423) (lf 1135001673158066220) (lf 188423) (lf 188423)) (node (lf 103915728511117) (lf 1144013269855010868) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323589) (lf 7231790286609372577804) (lf 130306155323589) (lf 130306155323589)) (node (lf 974903) (lf 140749300285488) (lf 974903) (lf 974903))) (node (node (lf 2214731791) (lf 119855693643860) (lf 2214731791) (lf 2214731791)) (node (lf 9002857885867424759972) (lf 9298140900131284402234) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544200349672429731860) (lf 891790797719519246) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 3293449) (lf 972886377472131142) (lf 3293449) (lf 3293449))) (node (node (lf 5973155865) (lf 112162668904506) (lf 5973155865) (lf 5973155865)) (node (lf 4094074925) (lf 9371972930014716657754) (lf 4094074925) (lf 4094074925)) (node (lf 17181573280) (lf 7305658333195195957270) (lf 17181573280) (lf 17181573280)) (lf 3473729)) (node (node (lf 6641602578041397330052) (lf 819749697698054188) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 918844288368394372) (lf 1022418281220735008) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2056395) (lf 1044942876427452448) (lf 2056395) (lf 2056395)) (lf 3424627))) (node (node (node (lf 1646727) (lf 918834388467810358) (lf 1646727) (lf 1646727)) (node (lf 4228177935) (lf 8486340043499488362550) (lf 4228177935) (lf 4228177935)) (node (lf 100949364644900102929465414) (lf 882782499087351820) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1024123) (lf 1153029269094957112) (lf 1024123) (lf 1024123))) (node (node (lf 11879587985) (lf 119854284357639) (lf 11879587985) (lf 11879587985)) (node (lf 105015642841239) (lf 112157702914124) (lf 105015642841239) (lf 105015642841239)) (node (lf 135804116066455) (lf 6051207677487115059220) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326229) (lf 140751984623704) (lf 3326229) (lf 3326229))) (node (node (lf 1270064576834265098) (lf 138552156323916) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 4228341815) (lf 1022399588180606988) (lf 4228341815) (lf 4228341815)) (node (lf 134705812644037) (lf 82469681070102) (lf 134705812644037) (lf 134705812644037)) (lf 3211601)) (node (node (lf 1035927981061849222) (lf 927836086876094508) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7896134315035445444742) (lf 1022420481317765168) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906676909) (lf 6936804524210208047140) (lf 15906676909) (lf 15906676909)) (lf 3441021)))) (node (node (node (node (lf 155659) (lf 688135) (lf 155659) (lf 155659)) (node (lf 3959791659) (lf 7600878312461798129716) (lf 3959791659) (lf 3959791659)) (node (lf 15638077641) (lf 140749837393976) (lf 15638077641) (lf 15638077641)) (node (lf 1657386792662171696) (lf 1153022671488221232) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 11476770955) (lf 981886982274367546) (lf 11476770955) (lf 11476770955)) (node (lf 3959857203) (lf 9371972910223507357750) (lf 3959857203) (lf 3959857203)) (node (lf 14027448525) (lf 6125039686479826386958) (lf 14027448525) (lf 14027448525)) (node (lf 2089087) (lf 1153040264479834172) (lf 2089087) (lf 2089087))) (node (node (lf 10182981044251920580612) (lf 119858310889516) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 833265998702641304) (lf 981897975981359182) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 104576584825608357357961242) (lf 6936804515414115024916) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162407)) (node (node (lf 103364428988556) (lf 138552827412566) (lf 103364428988556) (lf 103364428988556)) (node (lf 4228325409) (lf 1022431474152505358) (lf 4228325409) (lf 4228325409)) (node (lf 128108541542600) (lf 1153012774809681952) (lf 128108541542600) (lf 128108541542600)) (lf 3244383))) (node (node (node (lf 1597587) (lf 810742499852582956) (lf 1597587) (lf 1597587)) (node (lf 33538393350157) (lf 8043699249423435006004) (lf 33538393350157) (lf 33538393350157)) (node (lf 14698504331) (lf 127558584303704) (lf 14698504331) (lf 14698504331)) (node (lf 2023603) (lf 1153029268558086192) (lf 2023603) (lf 2023603))) (node (node (lf 11611021453) (lf 1135019265344110668) (lf 11611021453) (lf 11611021453)) (node (lf 33538930286613) (lf 9371873833230728282170) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569875) (lf 1044931880103051278) (lf 14698569875) (lf 14698569875)) (node (lf 17249059068) (lf 1044943978355015748) (lf 17249059068) (lf 17249059068))) (node (node (lf 7896026202252887867526) (lf 138550545711156) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029098) (lf 138546787516500) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451415) (lf 1153035863748902932) (lf 69825364451415) (lf 69825364451415)) (lf 3408183)) (node (node (lf 88255274378863047984037892) (lf 139654889193596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624729795) (lf 1022431474689376278) (lf 13624729795) (lf 13624729795)) (node (lf 1007659) (lf 1153022670414479392) (lf 1007659) (lf 1007659)) (lf 3359083))) (node (node (node (lf 1237127) (lf 918833289090400308) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 8486484157588052852788) (lf 130303739076749) (lf 130303739076749)) (node (lf 936861435992506508) (lf 7674566187574735667212) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986798679) (lf 846777891189915704) (lf 7986798679) (lf 7986798679))) (node (node (lf 3288473613) (lf 9060614228) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424645268) (lf 9371972912422530613306) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232775721031) (lf 936826793993306126) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244301) (lf 140750776664134) (lf 3244301) (lf 3244301))) (node (node (lf 14563877015) (lf 125356808634426) (lf 14563877015) (lf 14563877015)) (node (lf 103916399665325) (lf 1135026961187209306) (lf 103916399665325) (lf 103916399665325)) (node (lf 843875) (lf 7305739397988488773654) (lf 843875) (lf 843875)) (lf 3227973)) (node (node (lf 8412526040113757855876) (lf 7896044227642150830124) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1026932878649892996) (lf 1022435873407041568) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7584194661) (lf 936836689732173856) (lf 7584194661) (lf 7584194661)) (lf 3252619))) (node (node (node (lf 1646725) (lf 100064618512438) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 8043699250522946633782) (lf 1450033) (lf 1450033)) (node (lf 131405666967751) (lf 936825694615896076) (lf 131405666967751) (lf 131405666967751)) (node (lf 2072827) (lf 936849883871707192) (lf 2072827) (lf 2072827))) (node (node (lf 1543675923) (lf 1144034161180262490) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 8412697194487219961932) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076770979996205891734) (lf 6493947549655459119124) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277079) (lf 17181769822) (lf 3277079) (lf 3277079))) (node (node (lf 14698111115) (lf 119860592590926) (lf 14698111115) (lf 14698111115)) (node (lf 8523341879) (lf 1022424876948422668) (lf 8523341879) (lf 8523341879)) (node (lf 9003074085041039229124) (lf 7674566195271317061658) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3424597)) (node (node (lf 3825541159) (lf 1135001672419541036) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489704943750) (lf 1022425978875985968) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1957999) (lf 792724800056721446) (lf 1957999) (lf 1957999)) (lf 3359103)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14630838362) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959775267) (lf 819754095744565300) (lf 3959775267) (lf 3959775267)) (node (lf 6107537483) (lf 140754334220348) (lf 6107537483) (lf 6107537483)) (node (lf 974947) (lf 846773493143404592) (lf 974947) (lf 974947))) (node (node (lf 13624270987) (lf 102263507779642) (lf 13624270987) (lf 13624270987)) (node (lf 3959840787) (lf 7600977394952135344186) (lf 3959840787) (lf 3959840787)) (node (lf 14027432081) (lf 7674566188674247294990) (lf 14027432081) (lf 14027432081)) (node (lf 14093884496544365527102) (lf 140753059151932) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12147957909) (lf 138550008840236) (lf 12147957909) (lf 12147957909)) (node (lf 101717040758936) (lf 1135020364117442638) (lf 101717040758936) (lf 101717040758936)) (node (lf 137453652033690) (lf 7969822183543728963604) (lf 137453652033690) (lf 137453652033690)) (lf 3457325)) (node (node (lf 1319065) (lf 14630649946) (lf 1319065) (lf 1319065)) (node (lf 4094042145) (lf 127558583697422) (lf 4094042145) (lf 4094042145)) (node (lf 128108541313192) (lf 7674638256163890004000) (lf 128108541313192) (lf 128108541313192)) (lf 3514795))) (node (node (node (lf 172037) (lf 837764097751072812) (lf 172037) (lf 172037)) (node (lf 90673421238059478307651596) (lf 8043708256622689763380) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 44535388921869) (lf 17181728860) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224480056518695862450) (lf 936845485825196080) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1171471) (lf 113258758045774) (lf 1171471) (lf 1171471)) (node (lf 11363464596172608782356) (lf 8043744288718243676218) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 48933972369429) (lf 828740403070435342) (lf 48933972369429) (lf 48933972369429)) (node (lf 3416479) (lf 1044953873959813188) (lf 3416479) (lf 3416479))) (node (node (lf 2214797335) (lf 12214501430) (lf 2214797335) (lf 2214797335)) (node (lf 9224227823600260169882) (lf 9371927891819419615318) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1576329145188302926) (lf 140753058824212) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3391803)) (node (node (lf 125905424130211) (lf 810742496564248620) (lf 125905424130211) (lf 125905424130211)) (node (lf 1613893) (lf 1022405086678351898) (lf 1613893) (lf 1613893)) (node (lf 1941731) (lf 846764697184600096) (lf 1941731) (lf 1941731)) (lf 3375473))) (node (node (node (lf 598023) (lf 1026919680013271092) (lf 598023) (lf 598023)) (node (lf 8707655931444491223180) (lf 9371972909123995729972) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062963875027648652) (lf 7231916387398939181068) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114783927) (lf 7231979461982978293816) (lf 17114783927) (lf 17114783927))) (node (node (lf 5436219409) (lf 139647037456468) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730989123407855638) (lf 927853679062138956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038939215151174) (lf 972855591146553358) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 972891875030270032) (lf 3211535) (lf 3211535))) (node (node (lf 12416458905) (lf 139650460008506) (lf 12416458905) (lf 12416458905)) (node (lf 139100906021037) (lf 9298194966416557129828) (lf 139100906021037) (lf 139100906021037)) (node (lf 1892579) (lf 1153022669743390742) (lf 1892579) (lf 1892579)) (lf 3227975)) (node (node (lf 88859811120682653817520134) (lf 9371783753541599313964) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687948871) (lf 140752723378208) (lf 56630687948871) (lf 56630687948871)) (node (lf 8389501029) (lf 140748226527264) (lf 8389501029) (lf 8389501029)) (lf 3449251))) (node (node (node (lf 1384601) (lf 1026920779524898870) (lf 1384601) (lf 1384601)) (node (lf 401425) (lf 981884780365381686) (lf 401425) (lf 401425)) (node (lf 1071971074416656582) (lf 140746884349964) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2072701) (lf 972878680890736696) (lf 2072701) (lf 2072701))) (node (node (lf 10134659219) (lf 1135033558995271782) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 9298185946023162839116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973401685) (lf 7969714097152671875092) (lf 5973401685) (lf 5973401685)) (lf 3244315)) (node (node (lf 10805797005) (lf 138552290541646) (lf 10805797005) (lf 10805797005)) (node (lf 8523341879) (lf 124803965747212) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 7674638252865355120666) (lf 1892455) (lf 1892455)) (lf 3211609)) (node (node (lf 11342766245) (lf 9371909854331165917228) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 124806381666352) (lf 5973286983) (lf 5973286983)) (node (lf 925807) (lf 1153024869840420902) (lf 925807) (lf 925807)) (lf 3473791)))) (node (node (node (node (lf 1138823) (lf 1106032) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 7600896326860307644468) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 124807858077766) (lf 13893214411) (lf 13893214411)) (node (lf 679987) (lf 7969849220534656024624) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 1135009369739460666) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 8412634134196832010298) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 1153011674090078222) (lf 6107603027) (lf 6107603027)) (node (lf 141304358887615) (lf 936853182406590526) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10256777027746147745798) (lf 112162266251316) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 32439015923739) (lf 1135024762163740756) (lf 32439015923739) (lf 32439015923739)) (node (lf 51133398294605) (lf 1153024868632461332) (lf 51133398294605) (lf 51133398294605)) (lf 3440943)) (node (node (lf 3422855203) (lf 15301738596) (lf 3422855203) (lf 3422855203)) (node (lf 1441185969645944864) (lf 1022413882368851988) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1007725) (lf 1153018272367902752) (lf 1007725) (lf 1007725)) (lf 3457381))) (node (node (node (lf 1220741) (lf 1026915281966759980) (lf 1220741) (lf 1220741)) (node (lf 95119232770189) (lf 981883680853753908) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458639373) (lf 5903597691702104670220) (lf 51132458639373) (lf 51132458639373)) (node (lf 138554908639412) (lf 96763332231216) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 113259362508934) (lf 113258624057422) (lf 113259362508934) (lf 113259362508934)) (node (lf 103916265447573) (lf 9371909862027747311674) (lf 103916265447573) (lf 103916265447573)) (node (lf 51133264076821) (lf 855762000700489742) (lf 51133264076821) (lf 51133264076821)) (node (lf 3178761) (lf 936857580318883910) (lf 3178761) (lf 3178761))) (node (node (lf 3825410069) (lf 126456051843126) (lf 3825410069) (lf 3825410069)) (node (lf 8389107771) (lf 1135024762163953750) (lf 8389107771) (lf 8389107771)) (node (lf 17248690337) (lf 6789122477532624715798) (lf 17248690337) (lf 17248690337)) (lf 3350935)) (node (node (lf 99517413531813) (lf 9371756731943835041836) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926090784102505085681668) (lf 1022431474957811738) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958091) (lf 7674701306558673305632) (lf 1958091) (lf 1958091)) (lf 3482023))) (node (node (node (lf 79791760605869320014184452) (lf 1135006071204577332) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 4228259879) (lf 7527109351664846848054) (lf 4228259879) (lf 4228259879)) (node (lf 44535523106831) (lf 1153022669072302092) (lf 44535523106831) (lf 44535523106831)) (node (lf 25233899608) (lf 1044939579503132728) (lf 25233899608) (lf 25233899608))) (node (node (lf 14026940559) (lf 1144031961552699399) (lf 14026940559) (lf 14026940559)) (node (lf 105015777091735) (lf 9298086866831360507980) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804250415303) (lf 127552879050766) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195157) (lf 140751447752784) (lf 3195157) (lf 3195157))) (node (node (lf 50031738707987) (lf 119860458373196) (lf 50031738707987) (lf 50031738707987)) (node (lf 16980091061) (lf 1135033558256975974) (lf 16980091061) (lf 16980091061)) (node (lf 1603340847750594628) (lf 891795195900248086) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3490125)) (node (node (lf 819747502366670982) (lf 8412634126500250615852) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 127007486189767) (lf 828759095103651888) (lf 127007486189767) (lf 127007486189767)) (node (lf 8389500973) (lf 1153012775078117412) (lf 8389500973) (lf 8389500973)) (lf 3219847))) (node (node (node (lf 1138699) (lf 1144014369366392839) (lf 1138699) (lf 1138699)) (node (lf 97318323159184) (lf 8043744286519220420662) (lf 97318323159184) (lf 97318323159184)) (node (lf 1071971074416623758) (lf 666610816484802574) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 14020088513050138345532) (lf 140749837156408) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10403111059) (lf 1144052852743716988) (lf 10403111059) (lf 10403111059)) (node (lf 31339772813353) (lf 1135019264605814860) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564384921) (lf 6936768486617095995412) (lf 14564384921) (lf 14564384921)) (lf 3244321)) (node (node (lf 12684845197) (lf 15301640276) (lf 12684845197) (lf 12684845197)) (node (lf 139650796044470) (lf 140752723214348) (lf 139650796044470) (lf 139650796044470)) (node (lf 128108608413863) (lf 1044936278954934298) (lf 128108608413863) (lf 128108608413863)) (lf 3359067)) (node (node (lf 11879653541) (lf 1026915280557473836) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 127558583975984) (lf 13490512069) (lf 13490512069)) (node (lf 8523735119) (lf 6936804530807277813808) (lf 8523735119) (lf 8523735119)) (lf 11543830572))))) (node (node (node (node (node (lf 90119) (lf 13825531982) (lf 90119) (lf 90119)) (node (lf 15637881001) (lf 1144008871808729132) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 124806918537272) (lf 14564270277) (lf 14564270277)) (node (lf 17114718415) (lf 828759094633889840) (lf 17114718415) (lf 17114718415))) (node (node (lf 5033385995) (lf 102263641767994) (lf 5033385995) (lf 5033385995)) (node (lf 97318323159184) (lf 981884781841825846) (lf 97318323159184) (lf 97318323159184)) (node (lf 62127843418129) (lf 675618015739559950) (lf 62127843418129) (lf 62127843418129)) (node (lf 1153060609606975676) (lf 1153029269363392572) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 7748434236364146507923) (lf 113261241024556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466985) (lf 1135020364117213262) (lf 466985) (lf 466985)) (node (lf 51133398212635) (lf 792714904452071444) (lf 51133398212635) (lf 51133398212635)) (lf 3227941)) (node (node (lf 87971266199692) (lf 119861129461846) (lf 87971266199692) (lf 87971266199692)) (node (lf 4228358193) (lf 1022413881966198798) (lf 4228358193) (lf 4228358193)) (node (lf 9076843046387410583718) (lf 140747823874074) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195229))) (node (node (node (lf 1335435) (lf 17046741118) (lf 1335435) (lf 1335435)) (node (lf 33538124898341) (lf 9371783757939645825076) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698537163) (lf 127558584238160) (lf 14698537163) (lf 14698537163)) (node (lf 2007219) (lf 7674728336952530599984) (lf 2007219) (lf 2007219))) (node (node (lf 9887797121270329483268) (lf 981896878013235276) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12550824083) (lf 8043708259921224646714) (lf 12550824083) (lf 12550824083)) (node (lf 14430134467) (lf 7674638246268285353998) (lf 14430134467) (lf 14430134467)) (node (lf 1153061709118554302) (lf 140750239793214) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 118209782145171) (lf 125356405981236) (lf 118209782145171) (lf 118209782145171)) (node (lf 105016045559963) (lf 1135032458745249876) (lf 105016045559963) (lf 105016045559963)) (node (lf 1567320846287716436) (lf 891794096388620308) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 3424565)) (node (node (lf 1351717) (lf 139653412798566) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 1022413882503069718) (lf 13356277955) (lf 13356277955)) (node (lf 909355) (lf 828750298540867616) (lf 909355) (lf 909355)) (lf 3424615))) (node (node (node (lf 319495) (lf 837768495663366196) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 8486466143189543338036) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724033677) (lf 666609716973174796) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800679) (lf 140753059053616) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473615) (lf 119855827861588) (lf 3288473615) (lf 3288473615)) (node (lf 9002857885867424759956) (lf 9371927876426256826426) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544182333624451366932) (lf 891790797853736974) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326217) (lf 1153040265150922822) (lf 3326217) (lf 3326217))) (node (node (lf 10268893333) (lf 113262180548666) (lf 10268893333) (lf 10268893333)) (node (lf 8389107765) (lf 1035947768579670106) (lf 8389107765) (lf 8389107765)) (node (lf 140751985574048) (lf 6789194535126662774806) (lf 140751985574048) (lf 140751985574048)) (lf 3522881)) (node (node (lf 8412490009117514285188) (lf 9371765739143089799212) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 1022420480244023328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1663147) (lf 891800693458386976) (lf 1663147) (lf 1663147)) (lf 3473779))) (node (node (node (lf 1187973) (lf 918834388602028086) (lf 1187973) (lf 1187973)) (node (lf 11142112670088564097038) (lf 837769593765707830) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 100949364644899552838074382) (lf 1044942875085275148) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1040507) (lf 7674737348549831868472) (lf 1040507) (lf 1040507))) (node (node (lf 14027071633) (lf 119855828041818) (lf 14027071633) (lf 14027071633)) (node (lf 100617327796375) (lf 1135019264605585484) (lf 100617327796375) (lf 100617327796375)) (node (lf 1108004270019068102) (lf 6124994653782087483412) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3162391) (lf 140751984640088) (lf 3162391) (lf 3162391))) (node (node (lf 12550627475) (lf 139651667968076) (lf 12550627475) (lf 12550627475)) (node (lf 516155) (lf 1022401787203895308) (lf 516155) (lf 516155)) (node (lf 134705812644005) (lf 140747555438614) (lf 134705812644005) (lf 134705812644005)) (lf 3244369)) (node (node (lf 1384489) (lf 8043708252224643252268) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 855780692867924016) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484301) (lf 1044936279626022948) (lf 16980484301) (lf 16980484301)) (lf 3473789)))) (node (node (node (node (lf 548875) (lf 1106004) (lf 548875) (lf 548875)) (node (lf 352291) (lf 819754093865517108) (lf 352291) (lf 352291)) (node (lf 15638143177) (lf 1022435875286089788) (lf 15638143177) (lf 15638143177)) (node (lf 13577312605488510795824) (lf 7231970450385677025328) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 13624254603) (lf 981886982408585274) (lf 13624254603) (lf 13624254603)) (node (lf 3959873587) (lf 1035927977370370102) (lf 3959873587) (lf 3959873587)) (node (lf 14027448521) (lf 6493974567954688507918) (lf 14027448521) (lf 14027448521)) (node (lf 14093884496544902529118) (lf 127555966042172) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 83418980840614172431630340) (lf 125355869110316) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101717040857256) (lf 9298140911126400680014) (lf 101717040857256) (lf 101717040857256)) (node (lf 104576584816600607743361050) (lf 7010591491709087449108) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3375405)) (node (node (lf 103364831641740) (lf 139652339056726) (lf 103364831641740) (lf 103364831641740)) (node (lf 4228259873) (lf 1022435872199081998) (lf 4228259873) (lf 4228259873)) (node (lf 128108541542568) (lf 6789194540624220913696) (lf 128108541542568) (lf 128108541542568)) (lf 3277151))) (node (node (node (lf 1597603) (lf 819749699107340332) (lf 1597603) (lf 1597603)) (node (lf 33538124849165) (lf 8486421107193269551156) (lf 33538124849165) (lf 33538124849165)) (node (lf 8043708269824413548682) (lf 16845095004) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 7674737344151785357360) (lf 1859795) (lf 1859795))) (node (node (lf 13758505101) (lf 1144026464464650316) (lf 13758505101) (lf 13758505101)) (node (lf 31339638464533) (lf 102262098264122) (lf 31339638464533) (lf 31339638464533)) (node (lf 981902380672499858) (lf 1153018271159943182) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3162371) (lf 936856480941473860) (lf 3162371) (lf 3162371))) (node (node (lf 963870386017198214) (lf 139650057355316) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 9224227824150620029082) (lf 139646433362004) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825364451407) (lf 127553281687572) (lf 69825364451407) (lf 69825364451407)) (lf 3424567)) (node (node (lf 88255274414891845003001860) (lf 6862999537914772619308) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14161600707) (lf 1022435872735952918) (lf 14161600707) (lf 14161600707)) (node (lf 614443) (lf 7010609512704666730528) (lf 614443) (lf 614443)) (lf 3391851))) (node (node (node (lf 1368199) (lf 98961684070407) (lf 1368199) (lf 1368199)) (node (lf 130304812884109) (lf 981883682330198068) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707800064226900869260) (lf 1044923083875680268) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986798647) (lf 846777891324133432) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957261) (lf 138547391594580) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 1135009369001164858) (lf 1499191) (lf 1499191)) (node (lf 52232775720983) (lf 936826794127523854) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260685) (lf 127556637147206) (lf 3260685) (lf 3260685))) (node (node (lf 10805780629) (lf 126456320278586) (lf 10805780629) (lf 10805780629)) (node (lf 12685107381) (lf 1144034160576168026) (lf 12685107381) (lf 12685107381)) (node (lf 811075) (lf 7969822184643240591382) (lf 811075) (lf 811075)) (lf 3260741)) (node (node (lf 1368103) (lf 8043618180232095678508) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 124805307924512) (lf 1630279) (lf 1630279)) (node (lf 8389533805) (lf 1044949473497317408) (lf 8389533805) (lf 8389533805)) (lf 3375481))) (node (node (node (lf 1253521) (lf 963870384741597238) (lf 1253521) (lf 1253521)) (node (lf 401453) (lf 918834387058524214) (lf 401453) (lf 401453)) (node (lf 114912858267791) (lf 1153035863212032012) (lf 114912858267791) (lf 114912858267791)) (node (lf 2089211) (lf 1044949475107930168) (lf 2089211) (lf 2089211))) (node (node (lf 1812111379) (lf 1135032459349426276) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 981896876469731404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108004270018969750) (lf 6789095454835348815892) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3326231)) (node (node (lf 14698373275) (lf 125358150811726) (lf 14698373275) (lf 14698373275)) (node (lf 1040447) (lf 1022425976460066828) (lf 1040447) (lf 1040447)) (node (lf 9003074085041039229092) (lf 1044923084815204378) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3490133)) (node (node (lf 3288670245) (lf 1144008871808499756) (lf 3288670245) (lf 3288670245)) (node (lf 1646665) (lf 1022431476434206768) (lf 1646665) (lf 1646665)) (node (lf 7584211047) (lf 1044931881713664038) (lf 7584211047) (lf 7584211047)) (lf 3383707)))) (node (node (node (node (lf 1138821) (lf 917509) (lf 1138821) (lf 1138821)) (node (lf 3959775243) (lf 9297978767246163886132) (lf 3959775243) (lf 3959775243)) (node (lf 6107553867) (lf 127558584139844) (lf 6107553867) (lf 6107553867)) (node (lf 974931) (lf 846773493277622320) (lf 974931) (lf 974931))) (node (node (lf 11476885643) (lf 1135009369000722437) (lf 11476885643) (lf 11476885643)) (node (lf 12282405043) (lf 918836584202731578) (lf 12282405043) (lf 12282405043)) (node (lf 941365585509941392) (lf 720654012013346830) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 115457101795695841518534718) (lf 891817185998585918) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 810731505810817156) (lf 139649520484396) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 101716906541208) (lf 9372081009808703979598) (lf 101716906541208) (lf 101716906541208)) (node (lf 137453651968154) (lf 828743701471100948) (lf 137453651968154) (lf 137453651968154)) (lf 3522861)) (node (node (lf 1319057) (lf 138553095848026) (lf 1319057) (lf 1319057)) (node (lf 3825606689) (lf 140752723230734) (lf 3825606689) (lf 3825606689)) (node (lf 128108407095464) (lf 792721501521838112) (lf 128108407095464) (lf 128108407095464)) (lf 3375461))) (node (node (node (lf 303109) (lf 918828890909671468) (lf 303109) (lf 303109)) (node (lf 90673421238059478307602444) (lf 8486430114392524308532) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132727140421) (lf 15571116126) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980549861) (lf 1044949474571059248) (lf 16980549861) (lf 16980549861))) (node (node (lf 9961593089371192508422) (lf 963883579015348302) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11363446580124630417428) (lf 8486466146488078221370) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 51132995625029) (lf 1153022669206519822) (lf 51132995625029) (lf 51132995625029)) (node (lf 3514795) (lf 107758448508996) (lf 3514795) (lf 3514795))) (node (node (lf 3825410071) (lf 117659958689846) (lf 3825410071) (lf 3825410071)) (node (lf 1548349) (lf 8486529212276024311894) (lf 1548349) (lf 1548349)) (node (lf 17248755921) (lf 6051225692985136201750) (lf 17248755921) (lf 17248755921)) (lf 3440955)) (node (node (lf 99517413499043) (lf 8043591158634331406380) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042021443) (lf 792718203456716826) (lf 55531042021443) (lf 55531042021443)) (node (lf 1941707) (lf 1044938478380875808) (lf 1941707) (lf 1941707)) (lf 3408241))) (node (node (node (lf 204817) (lf 98964972896308) (lf 204817) (lf 204817)) (node (lf 8707709976289488486540) (lf 9298194940028278063156) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 7674638245168773726220) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 7674701319752812838968) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956877) (lf 981902375571374166) (lf 9731956877) (lf 9731956877)) (node (lf 105015777091763) (lf 8043708269816829296716) (lf 105015777091763) (lf 105015777091763)) (node (lf 103367511432038939215151126) (lf 1153040261392826382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244303) (lf 1044953874765119568) (lf 3244303) (lf 3244303))) (node (node (lf 14563942553) (lf 113263388508236) (lf 14563942553) (lf 14563942553)) (node (lf 16980091067) (lf 1135032458745348196) (lf 16980091067) (lf 16980091067)) (node (lf 1859779) (lf 1153024868766679062) (lf 1859779) (lf 1859779)) (lf 3260743)) (node (node (lf 100616656707747) (lf 7600977387255553949740) (lf 100616656707747) (lf 100616656707747)) (node (lf 98530627489893313900199942) (lf 124805576359972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315693645) (lf 127554087010336) (lf 7315693645) (lf 7315693645)) (lf 3473785))) (node (node (node (lf 1646745) (lf 1035927978779656246) (lf 1646745) (lf 1646745)) (node (lf 925745) (lf 100063075008566) (lf 925745) (lf 925745)) (node (lf 936862535504150670) (lf 140753058758668) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1711436586065690716) (lf 1153040264211398712) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 10403094675) (lf 1144040757645852679) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 9371972922318135263308) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 1044923084412551188) (lf 5973385241) (lf 5973385241)) (lf 3277083)) (node (node (lf 12684894363) (lf 139651802185806) (lf 12684894363) (lf 12684894363)) (node (lf 140200551866551) (lf 124803965763596) (lf 140200551866551) (lf 140200551866551)) (node (lf 13208400242012121219142) (lf 792718202986954778) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3227993)) (node (node (lf 11879653543) (lf 8412697176895033917484) (lf 11879653543) (lf 11879653543)) (node (lf 5436416069) (lf 96765278388272) (lf 5436416069) (lf 5436416069)) (node (lf 8523735143) (lf 1153025969352065062) (lf 8523735143) (lf 8523735143)) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 16912449541) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 837768492375031860) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 127558584156230) (lf 13758980291) (lf 13758980291)) (node (lf 13651140118577370775602) (lf 855780692398161968) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 42334217707533) (lf 112159112200268) (lf 42334217707533) (lf 42334217707533)) (node (lf 12550856883) (lf 918836586081779770) (lf 12550856883) (lf 12550856883)) (node (lf 5704933443) (lf 7305658328797149446158) (lf 5704933443) (lf 5704933443)) (node (lf 140204310388927) (lf 1153035866567475262) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 84023517546404981246148614) (lf 113261777895476) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665770) (lf 1144031961552699476) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718605909) (lf 7305766418486741418004) (lf 68725718605909) (lf 68725718605909)) (lf 3457327)) (node (node (lf 11208532131) (lf 138553766936676) (lf 11208532131) (lf 11208532131)) (node (lf 1441185969377509408) (lf 1022435872601735188) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 893003) (lf 6936804522011184791584) (lf 893003) (lf 893003)) (lf 3506533))) (node (node (node (lf 1351813) (lf 94566926385196) (lf 1351813) (lf 1351813)) (node (lf 103915460059277) (lf 1026919677798547508) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939107644646129676) (lf 6493893502061884063756) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1040503) (lf 127555160735792) (lf 1040503) (lf 1040503))) (node (node (lf 113259295359110) (lf 113258758275150) (lf 113259295359110) (lf 113259295359110)) (node (lf 101716973625493) (lf 8412697184591615311930) (lf 101716973625493) (lf 101716973625493)) (node (lf 48933972254741) (lf 855762000834707470) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211529) (lf 936857580453101638) (lf 3211529) (lf 3211529))) (node (node (lf 5972893717) (lf 12214730806) (lf 5972893717) (lf 5972893717)) (node (lf 33539064504365) (lf 9372081014206750490710) (lf 33539064504365) (lf 33539064504365)) (node (lf 17181638864) (lf 1044923084546768918) (lf 17181638864) (lf 17181638864)) (lf 3375425)) (node (node (lf 125905692598437) (lf 6863008545114027376684) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115941660810297348) (lf 127558583795738) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958059) (lf 855771896305139744) (lf 1958059) (lf 1958059)) (lf 3539313))) (node (node (node (lf 1187975) (lf 1144013270325116980) (lf 1187975) (lf 1187975)) (node (lf 3288653839) (lf 7896044233139708969014) (lf 3288653839) (lf 3288653839)) (node (lf 52232238784527) (lf 1153024868095590412) (lf 52232238784527) (lf 52232238784527)) (node (lf 25233899576) (lf 1153025970560024632) (lf 25233899576) (lf 25233899576))) (node (node (lf 10805715085) (lf 1026940570734198874) (lf 10805715085) (lf 10805715085)) (node (lf 135802505339063) (lf 963882476215369804) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311441649815) (lf 140747018584078) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227925) (lf 127557308235856) (lf 3227925) (lf 3227925))) (node (node (lf 50031738707979) (lf 125358016593996) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091053) (lf 1144052852273938544) (lf 16980091053) (lf 16980091053)) (node (lf 1603340847750594596) (lf 1044943975268007958) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3408207)) (node (node (lf 1035920284480454790) (lf 918828889500385324) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 118211393151171) (lf 1022418282294476848) (lf 118211393151171) (lf 118211393151171)) (node (lf 7315497005) (lf 6936768495413189017636) (lf 7315497005) (lf 7315497005)) (lf 3375485))) (node (node (node (lf 1006739467) (lf 918836587491065914) (lf 1006739467) (lf 1006739467)) (node (lf 11879678120) (lf 8486466144289054965814) (lf 11879678120) (lf 11879678120)) (node (lf 1071970524325265550) (lf 1044916486940033038) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 14020088513050138345532) (lf 140753059119160) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12013723795) (lf 1144052852877934716) (lf 12013723795) (lf 12013723795)) (node (lf 3825655861) (lf 1144026463994773580) (lf 3825655861) (lf 3825655861)) (node (lf 119311374549144) (lf 7010555462912068419604) (lf 119311374549144) (lf 119311374549144)) (lf 3277089)) (node (node (lf 10805747853) (lf 15435874388) (lf 10805747853) (lf 10805747853)) (node (lf 17047216314) (lf 1022398488803180558) (lf 17047216314) (lf 17047216314)) (node (lf 131407143297191) (lf 1153022670011826202) (lf 131407143297191) (lf 131407143297191)) (lf 3391835)) (node (node (lf 12416524453) (lf 9298185928430976794668) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 140754334122032) (lf 14027399367) (lf 14027399367)) (node (lf 1040495) (lf 7010591507102250238000) (lf 1040495) (lf 1040495)) (lf 12080685108))))) (node (node (node (node (node (lf 155655) (lf 688133) (lf 155655) (lf 155655)) (node (lf 1400875) (lf 9372080991117006307372) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 127558584041528) (lf 15638012101) (lf 15638012101)) (node (lf 139654017630414) (lf 828759094768107568) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 9597722763) (lf 963872583764852794) (lf 9597722763) (lf 9597722763)) (node (lf 1466419) (lf 9298140897932261146678) (lf 1466419) (lf 1466419)) (node (lf 12396576851988690042896) (lf 1153003977508569102) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1153060609606910140) (lf 1153030368875036732) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1220629) (lf 11543412780) (lf 1220629) (lf 1220629)) (node (lf 466969) (lf 9298122896727891165262) (lf 466969) (lf 466969)) (node (lf 52232909840411) (lf 792714904586289172) (lf 52232909840411) (lf 52232909840411)) (lf 3260709)) (node (node (lf 103364831690900) (lf 125358687682646) (lf 103364831690900) (lf 103364831690900)) (node (lf 4228358177) (lf 1022420479036063758) (lf 4228358177) (lf 4228358177)) (node (lf 9076870067985174806694) (lf 140753058873370) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342685))) (node (node (node (lf 1597579) (lf 17046683655) (lf 1597579) (lf 1597579)) (node (lf 33538393350181) (lf 7600977391653600460852) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893197963) (lf 140752723771472) (lf 13893197963) (lf 13893197963)) (node (lf 2023651) (lf 7969876242132420296752) (lf 2023651) (lf 2023651))) (node (node (lf 11610988683) (lf 112159112429644) (lf 11610988683) (lf 11610988683)) (node (lf 1482805) (lf 927843785336537146) (lf 1482805) (lf 1482805)) (node (lf 14430134419) (lf 792711605917188110) (lf 14430134419) (lf 14430134419)) (node (lf 1148555360443678910) (lf 140750239809598) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 819738705199775878) (lf 126455917625396) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 105015911276699) (lf 1144039658134208596) (lf 105015911276699) (lf 105015911276699)) (node (lf 1567320846287716428) (lf 936830092662407188) (lf 1567320846287716428) (lf 1567320846287716428)) (lf 3473717)) (node (node (lf 55528894341157) (lf 16912449648) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 1022420479572934678) (lf 13624713411) (lf 13624713411)) (node (lf 811083) (lf 828750298675085344) (lf 811083) (lf 811083)) (lf 3457383))) (node (node (node (lf 581639) (lf 837768495797583924) (lf 581639) (lf 581639)) (node (lf 103915460010125) (lf 9371909858729212428340) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323533) (lf 1044916486805815308) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523800663) (lf 7010609525898806263864) (lf 8523800663) (lf 8523800663))) (node (node (lf 5435957263) (lf 126452897726548) (lf 5435957263) (lf 5435957263)) (node (lf 9002839869819446395028) (lf 1026922977138868282) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544200348022960848916) (lf 1044943974731137038) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3178765) (lf 108857960136774) (lf 3178765) (lf 3178765))) (node (node (lf 10805780631) (lf 12482936890) (lf 10805780631) (lf 10805780631)) (node (lf 8389107757) (lf 9298194960918998990938) (lf 8389107757) (lf 8389107757)) (node (lf 140751985574048) (lf 7010555464011580047382) (lf 140751985574048) (lf 140751985574048)) (lf 3547567)) (node (node (lf 8412526037914533249156) (lf 7527109346167288709164) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 1022425977802244128) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9224444023323630321834) (lf 1044943975939096608) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3506547))) (node (node (node (lf 1253509) (lf 927841587722567734) (lf 1253509) (lf 1253509)) (node (lf 11142328850567661961254) (lf 9371783759039157452854) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 114912858300615) (lf 1153029266142167052) (lf 114912858300615) (lf 114912858300615)) (node (lf 1007707) (lf 7969885253729721565240) (lf 1007707) (lf 1007707))) (node (node (lf 14027202705) (lf 1135026961925505114) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 1144026463994544204) (lf 105015642742935) (lf 105015642742935)) (node (lf 972895731106496662) (lf 6493929535256949604372) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3211543) (lf 17180639324) (lf 3211543) (lf 3211543))) (node (node (lf 14698111123) (lf 13825114190) (lf 14698111123) (lf 14698111123)) (node (lf 8523341883) (lf 1022405085738827788) (lf 8523341883) (lf 8523341883)) (node (lf 128108474179749) (lf 140747555454998) (lf 128108474179749) (lf 128108474179749)) (lf 3342673)) (node (node (lf 2751782949) (lf 9371873825534146887724) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 855780694478536752) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484269) (lf 1153022670682914852) (lf 16980484269) (lf 16980484269)) (lf 3506557)))) (node (node (node (node (lf 286739) (lf 14362402902) (lf 286739) (lf 286739)) (node (lf 483371) (lf 7896026217641687826484) (lf 483371) (lf 483371)) (node (lf 1663051) (lf 124807186972732) (lf 1663051) (lf 1663051)) (node (lf 1657386792661942320) (lf 7674692308155511570480) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10403045515) (lf 1026922978548154426) (lf 10403045515) (lf 10403045515)) (node (lf 3691405331) (lf 9298194941127789690934) (lf 3691405331) (lf 3691405331)) (node (lf 14027448465) (lf 6936696425724523053070) (lf 14027448465) (lf 14027448465)) (node (lf 14093884496544902529086) (lf 140750105575484) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10182981059645284720644) (lf 126455380754476) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101717040857240) (lf 9371927887421373104206) (lf 101717040857240) (lf 101717040857240)) (node (lf 104576584825607806998102042) (lf 7231952420594004721684) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3391789)) (node (node (lf 1318945) (lf 125358956118106) (lf 1318945) (lf 1318945)) (node (lf 4094107697) (lf 124804099964942) (lf 4094107697) (lf 4094107697)) (node (lf 1049465172316979368) (lf 6936768493214165762080) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3318163))) (node (node (node (lf 7158066364012550996100) (lf 819749699241558060) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90671650296583557193433100) (lf 918833287546896436) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1679437) (lf 15571116124) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 891809489551409200) (lf 1859763) (lf 1859763))) (node (node (lf 13758734477) (lf 1144026464598868044) (lf 13758734477) (lf 13758734477)) (node (lf 33538661720085) (lf 1135009369000935482) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133264076883) (lf 7305739393590442262542) (lf 51133264076883) (lf 51133264076883)) (node (lf 3195139) (lf 1044949475913236548) (lf 3195139) (lf 3195139))) (node (node (lf 1253401) (lf 112162400469046) (lf 1253401) (lf 1253401)) (node (lf 9224227824150619963546) (lf 1144052852273938516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364418639) (lf 140747421220884) (lf 69825364418639) (lf 69825364418639)) (lf 3473719)) (node (node (lf 95119098552483) (lf 7527082324569524437036) (lf 95119098552483) (lf 95119098552483)) (node (lf 14161633475) (lf 124804636852246) (lf 14161633475) (lf 14161633475)) (node (lf 109412288176133264657432618) (lf 7674692299359418548256) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457387))) (node (node (node (lf 1630343) (lf 98965106884660) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 9298140896832749518900) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1062963875027697804) (lf 1153011673955860492) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114783975) (lf 1044938479991488568) (lf 17114783975) (lf 17114783975))) (node (node (lf 3288604689) (lf 138547525812308) (lf 3288604689) (lf 3288604689)) (node (lf 31339772698647) (lf 1144016568390123578) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 1044949472289357838) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293453) (lf 140750776680518) (lf 3293453) (lf 3293453))) (node (node (lf 12416393365) (lf 12483166266) (lf 12416393365) (lf 12416393365)) (node (lf 139100906021045) (lf 9372081016405773746266) (lf 139100906021045) (lf 139100906021045)) (node (lf 811043) (lf 828744801116946454) (lf 811043) (lf 811043)) (lf 3342661)) (node (node (lf 56628540153895) (lf 837764096207568940) (lf 56628540153895) (lf 56628540153895)) (node (lf 56630151028807) (lf 124805307940896) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584194637) (lf 1044953871543894048) (lf 7584194637) (lf 7584194637)) (lf 3408249))) (node (node (node (lf 1384593) (lf 981884783251111990) (lf 1384593) (lf 1384593)) (node (lf 7583703085) (lf 9371864823832450269238) (lf 7583703085) (lf 7583703085)) (node (lf 131405666967695) (lf 76972122931212) (lf 131405666967695) (lf 131405666967695)) (node (lf 2056411) (lf 1153035866164822072) (lf 2056411) (lf 2056411))) (node (node (lf 1812127763) (lf 1135032459483644004) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 9371927886321861476428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108003719927611542) (lf 6789122476433113088020) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162395)) (node (node (lf 981886983751221386) (lf 126457662455886) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 69823216705591) (lf 1022431474018287628) (lf 69823216705591) (lf 69823216705591)) (node (lf 8707908163813707907236) (lf 6789194537325686030362) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3424599)) (node (node (lf 3825541157) (lf 963864885774172204) (lf 3825541157) (lf 3825541157)) (node (lf 4899528773) (lf 1022435874480783408) (lf 4899528773) (lf 4899528773)) (node (lf 8523751535) (lf 1153018272770555942) (lf 8523751535) (lf 8523751535)) (lf 3408255)))) (node (node (node (node (lf 1204357) (lf 1089648) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 9371765743541136310324) (lf 11611234467) (lf 11611234467)) (node (lf 5302214667) (lf 1022431477910601798) (lf 5302214667) (lf 5302214667)) (node (lf 974899) (lf 1044938479454617648) (lf 974899) (lf 974899))) (node (node (lf 13624369291) (lf 1135009369605242938) (lf 13624369291) (lf 13624369291)) (node (lf 12550840499) (lf 7896125300132025040954) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 1044923084009897998) (lf 1728595) (lf 1728595)) (node (lf 141304358953199) (lf 891817186132803646) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 981902372551442516) (lf 1531963) (lf 1531963)) (node (lf 1126020317460381850) (lf 828743701605318676) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3359023)) (node (node (lf 2617548835) (lf 139652607492186) (lf 2617548835) (lf 2617548835)) (node (lf 1441185969646010416) (lf 140754333843470) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 909421) (lf 792721501656055840) (lf 909421) (lf 909421)) (lf 3391845))) (node (node (node (lf 565253) (lf 918828891043889196) (lf 565253) (lf 565253)) (node (lf 97318390292621) (lf 927840486801653812) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388872717) (lf 17180680286) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980549813) (lf 1153035865627951152) (lf 16980549813) (lf 16980549813))) (node (node (lf 79174434898054) (lf 981897977390645326) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973740181) (lf 963872582355566650) (lf 101716973740181) (lf 101716973740181)) (node (lf 51132995624981) (lf 7010609502809062080526) (lf 51132995624981) (lf 51132995624981)) (node (lf 3547567) (lf 140750642446404) (lf 3547567) (lf 3547567))) (node (node (lf 5972893719) (lf 119858981978166) (lf 5972893719) (lf 5972893719)) (node (lf 4094124085) (lf 1035945569556414550) (lf 4094124085) (lf 4094124085)) (node (lf 14564335777) (lf 6493947550754970746902) (lf 14564335777) (lf 14564335777)) (lf 3473723)) (node (node (lf 125905692565667) (lf 810742498443296812) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042054213) (lf 1022413882771505178) (lf 55531042054213) (lf 55531042054213)) (node (lf 1941675) (lf 1153024869437767712) (lf 1941675) (lf 1941675)) (lf 3441009))) (node (node (node (lf 598033) (lf 98965107114036) (lf 598033) (lf 598033)) (node (lf 8707709974640019669132) (lf 1144013269855240244) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523139599) (lf 1044931879968833548) (lf 44535523139599) (lf 44535523139599)) (node (lf 16577781943) (lf 855785090444673080) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715087) (lf 1026938371845161046) (lf 10805715087) (lf 10805715087)) (node (lf 101717107957911) (lf 8486430127586663841868) (lf 101717107957911) (lf 101717107957911)) (node (lf 119311441748167) (lf 78071634558990) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260687) (lf 114355518275664) (lf 3260687) (lf 3260687))) (node (node (lf 14564139161) (lf 13690896460) (lf 14564139161) (lf 14564139161)) (node (lf 12685058221) (lf 1144039658134306916) (lf 12685058221) (lf 12685058221)) (node (lf 1859747) (lf 855766398747000854) (lf 1859747) (lf 1859747)) (lf 3375437)) (node (node (lf 127005875314855) (lf 918828887621337132) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217821732469624815622) (lf 127558583877668) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693613) (lf 140748226543648) (lf 7315693613) (lf 7315693613)) (lf 3539321))) (node (node (node (lf 1646761) (lf 100064484524086) (lf 1646761) (lf 1646761)) (node (lf 7583703085) (lf 1135007169977679926) (lf 7583703085) (lf 7583703085)) (node (lf 8781587041621250719886) (lf 6493920524759159963662) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1711436586065690684) (lf 127555697606712) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12013707411) (lf 138547391594608) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 9298194953222417596492) (lf 1515577) (lf 1515577)) (node (lf 12691760790363645214744) (lf 7231862348601457147924) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3178785)) (node (node (lf 10403094669) (lf 14362001492) (lf 10403094669) (lf 10403094669)) (node (lf 12819316918) (lf 127558583681036) (lf 12819316918) (lf 12819316918)) (node (lf 13208400242012121219110) (lf 792718203121172506) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3277145)) (node (node (lf 12416524455) (lf 981879284283686956) (lf 12416524455) (lf 12416524455)) (node (lf 5973286981) (lf 96763667791920) (lf 5973286981) (lf 5973286981)) (node (lf 7449927759) (lf 1044943976341749798) (lf 7449927759) (lf 7449927759)) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 16912523388) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 8043618184630142189620) (lf 12550758539) (lf 12550758539)) (node (lf 14698520779) (lf 1022435876628267088) (lf 14698520779) (lf 14698520779)) (node (lf 2023669) (lf 855780692532379696) (lf 2023669) (lf 2023669))) (node (node (lf 9887652990688889487364) (lf 112159246417996) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388643) (lf 9298077849736501100602) (lf 12282388643) (lf 12282388643)) (node (lf 5704933395) (lf 1153012773601722382) (lf 5704933395) (lf 5704933395)) (node (lf 1153061709118619886) (lf 972881979425620030) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10256777044238889312262) (lf 12080283700) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 94905178124558541550665754) (lf 119854284357716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605901) (lf 7674701299961603538964) (lf 68725718605901) (lf 68725718605901)) (lf 3522863)) (node (node (lf 12013838499) (lf 139653278580836) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 124804502618132) (lf 1597507) (lf 1597507)) (node (lf 892971) (lf 7010591498306157215776) (lf 892971) (lf 892971)) (lf 3539301))) (node (node (node (lf 1613957) (lf 94567060602924) (lf 1613957) (lf 1613957)) (node (lf 103915728511141) (lf 98963563380788) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082885) (lf 7674485122781442850828) (lf 114912724082885) (lf 114912724082885)) (node (lf 974951) (lf 140749300269104) (lf 974951) (lf 974951))) (node (node (lf 1187857) (lf 1144027563506122759) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 8486484160886587736122) (lf 134702591025301) (lf 134702591025301)) (node (lf 51132995510293) (lf 1153025967741452302) (lf 51132995510293) (lf 51132995510293)) (node (lf 3227913) (lf 1044949476047454278) (lf 3227913) (lf 3227913))) (node (node (lf 3825475609) (lf 138550679928886) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860085) (lf 8486529214475047567450) (lf 68723570860085) (lf 68723570860085)) (node (lf 14497218720) (lf 6493992586751244533782) (lf 14497218720) (lf 14497218720)) (lf 3408193)) (node (node (lf 125906229469349) (lf 819749695819005996) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840311491) (lf 1022407286104293408) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859787) (lf 855771896439357472) (lf 1859787) (lf 1859787)) (lf 3359091))) (node (node (node (lf 1253511) (lf 1144013270459334708) (lf 1253511) (lf 1253511)) (node (lf 4228259855) (lf 8043618185729653817398) (lf 4228259855) (lf 4228259855)) (node (lf 52232104534031) (lf 855760901188861964) (lf 52232104534031) (lf 52232104534031)) (node (lf 206716105588792) (lf 7969876246530466807864) (lf 206716105588792) (lf 206716105588792))) (node (node (lf 11879456909) (lf 1026940570868416602) (lf 11879456909) (lf 11879456909)) (node (lf 101717107859607) (lf 1026932871938080844) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 140753058775054) (lf 135804250415255) (lf 135804250415255)) (node (lf 3277077) (lf 140751447769168) (lf 3277077) (lf 3277077))) (node (node (lf 1270064574753816586) (lf 126457528238156) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1135011022429913260) (lf 1022395190134030348) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 13134568224772871192612) (lf 936831192174034966) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3440975)) (node (node (lf 8486322021408760414342) (lf 9298077842039919706156) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 127008023044291) (lf 828759096714264624) (lf 127008023044291) (lf 127008023044291)) (node (lf 16980484325) (lf 1044931881579446308) (lf 16980484325) (lf 16980484325)) (lf 3391869))) (node (node (node (lf 1812045835) (lf 918836587625283642) (lf 1812045835) (lf 1812045835)) (node (lf 97318323159184) (lf 963870383332311094) (lf 97318323159184) (lf 97318323159184)) (node (lf 1712209) (lf 1153002877996924942) (lf 1712209) (lf 1712209)) (node (lf 141304224653501) (lf 7674701321951836094524) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14161207443) (lf 98967589650476) (lf 14161207443) (lf 14161207443)) (node (lf 466999) (lf 9372081008709192351820) (lf 466999) (lf 466999)) (node (lf 1794139) (lf 7231916391796985692180) (lf 1794139) (lf 1794139)) (lf 3326241)) (node (node (lf 12684894357) (lf 917588) (lf 12684894357) (lf 12684894357)) (node (lf 17047216310) (lf 1022399588314824718) (lf 17047216310) (lf 17047216310)) (node (lf 135805189808295) (lf 1153024869035114522) (lf 135805189808295) (lf 135805189808295)) (lf 3440987)) (node (node (lf 15637749925) (lf 9371972904725949218860) (lf 15637749925) (lf 15637749925)) (node (lf 14564270279) (lf 846777891659677752) (lf 14564270279) (lf 14564270279)) (node (lf 909391) (lf 7231952435987167510576) (lf 909391) (lf 909391)) (lf 12080701492))))))
set_option maxRecDepth 524288 in
private def p26365 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17e43269022a043083c1b89020a04707442bb50218bfa1fae33187eaa03f21f429088828e371c6c133501d8ba619de3318676a0370d1c19d88308e271eec38950199bd2346c1568e509def105477b46798cc619e2783c20f1e0d405e13681a71bc13d4e250852b0a151fae33b8f530fd51cc6295868c8d731ae439850158fd21d141cb4f9d8cc63e7433b500f89ae18ca805c1a7201d1c460d387109fa33f448055013807600f4808c297069a0b22807c5d70a920d0c14482f90aba0ac43cdc79b0f761c9a806c20b06723d72388c5490bae09b410483430aba08c43cc87d30e211e9613687a4a0170a2417c82d08e2f1fb438b500983ce2f627fcc05b1ff20292803c06500d209ea802cf1b0e791e9610482668ebf1e943e9875ea0071eec3cd50018bea15d235fc7cb0d7e016a37fc76703221cec37f4fdf9fbe016a7f0c05b1fc206a27ffc5d30a920b1c16281a5066a157433b8ffd8f321f4c3f147718ee21b963ec86e49ff71e9c3c04fe982a63fa23e0c7e10f821872360c6c100b53fc60c88ff10dd11b6e3ed86da9ff33fb435e48b589a2118445a4ff781d6046a364c14b024d058e0b186c89feb0f9c23e472d8fa61cb23e1c7d30f861872391c7e10e453fce37b86d18fb21b423bac7751fe31f2c37d4fef8ec63fb63ed86c89fd705547f4c0e300f13f9e1a0833f10553f9619c83371086070442d4fe381ca01e27f0c7030d791b06360810b0f621b7a7a6c05b1e9a1dda7efc6bf0f961d92382c7cb0e093f7606d80789fb73bcc1cb428185023bda7ecc2f505da03ec0a481289faf19bc30284250d4e18a42884fcd8cde145428985bb1f993bfe1a88efe9fab0a941518f8c9fa719b432786010d411eae1a3826d1c311dbe3e9876e8b5f16bc3d587ed0f663e1239cc7470e713f4639787a78f761e9a3f5c7eb0e621a3e332868f0c2e0c727e7cf1b0fb93f3631486a69ebb19a41b18f5c9ecb152c7b24fcb87a615d27e4c20106293f1e1a38fc584da0e6a7e1c41b08913f0620380789f1f19c477683311dde0a8c1528f8e9f7f1bdc377c7d90ddd3ef67a6805a9ddb19c42e2821d043e3bb27ddc1ff0b253ee62bd85909f6f17bc34647af8f5e16ba7dac6850c4614427d9c6510d3d3a7e25d8e9e8fbf19c40b685150a26171431883328d671acc3ef4fb1890218327adc6670bb23d6a35cc6b90fba19da7d7c6730d553eae2f48faa9f5b08641a88fab815e09523bdc7ed0ef51a4e33286929f5317ec3494fa78fbe1f8439f44ed8c921a42140c59d0ce909f6140806f04f9139e276862909cd3e962fe8fa38cca19241b9868e9f43109c211802e9f3f199433a8f9d8e3e3e6e33286450bea1a3a2bcc54b0af13e662a9860307c219542c34f9783f207cc2b64f958d721eac2d747838b5e1f743f687aa8d6b1ad43c14f938bb2147c29686650cea1f7435c877b0fd63c4a7c8c7e10ef93e3e2158429005d3e36210841d005d3e2e3468f199e321df27c4c633075f025c1d78103005d3e1e1a985e704a13e1613b860a9f073da43f84f818aaa155c0174f7f8cca0db43494f7d8c8e14bc3464f7b8bca1a1a3abc75708793de63058f778fbe1f843da4f759de21eca7b9c49b0a3614227adc7eb0d721f7428f867487b716d42a98f5b0ada0f6c30f85809ee317bc7b7c6650d1d3d6e2da841b08463d6a7b6c5510bc63cba7b5c26f0c191c7e7a987ea8d6f1adc38f471b8e363da63e987a49ecf08241378266861f0c3c2d74f6587a615e27b1c0df05053d862d787810f761eba7afc0af04ad3d76146831c9eb70f0c2b7468d8cca1a323abc77b0fda1d5a7acc15706293a5e22d8e969eaf083c13a82669eab1dec7a9c7ed0fb91c763dd871c9ea31c743dd87f29e9f03cc08a41db809a076a7a6c7b10d813d2e1d283e4859700f40f9819d038d0b06160862505953d2602681f503b53d1e16e83129e8b1b6c0b1c7db0df10586251851281f3058c005816081ef03e407b86329e870a5c1954f41824e19640944f3f852a0bba235c3fd08d6125279ec62b0c62139279dcd9903e236a279cc03b029e01e2795c57b08023caa2bec5530afa171a79bc19d03893cd602783ab08360f8a799c04d042e0772798cdc307ea3732797c6710432171a796c41b0b8d00060068001097e0eea795c04d03be00b41f34f29809e100403c4f2782e205d41644f2582fa060416447038fb61c0a002c00d000a000402d83d50d761d463ec87509e47124403c4f218cd6177c31a86829e3f102c03c467d9e3a19f43ee86b90e621efc18e85a90c393c762cc859f0c3a0c743e187d30e693c363378f0c9e371fb43984f198d661fba78bc66506e217f410786931e120c82782c5490bae3c122b5c5510ad53c56337841f0a2d3c4e33285fb082a1a3430a85088e8b1adc3a24f11877e00ba787c66f09463c3621285109df719bc77d43498bb60d2433b4f0b8cca1a4c2cb86769e131fbc399c7e10e653c1e145831c9e0b069c2af4f03880e164a780c6650ef61df435c86b30fba1fbc33a85970d193bfe10c832e9dfb0a741bf4efb884a146625185188f5b19942fe82090d1e16bc3f7830f8fc21eb2186c30f00e60c3277cc5d90ced3bde333849b0a3a142277ac26d0bfa0db41cb868f1de71cf4778c7ed0fd53bbe28b863106613bb628b84a9095600ba2c6c6530d4d162e2c580770b19) (q (ReplayFast.packedGroup 6 0x3d9a866c7910cbd432e36187dca1930a2451050c78b8a095258cc4a109362c62862c28d063d430e0a5812c8c3b1ca430e50c183ee078285fc5bd06553e2634d86991f123cba85ec26d072d42ee0a98312a0cb0d4483250b98492171a85bc147024d42d60e090b38bc615c2858c59d0ce942be1a78688a15b05b47c750ab883e420a854c16d1e29429e2f390a586ba1a22851c33904160c82850c4990981427e10c832aa13b0a5c319509b8d6a1fd434850998fde1acc33a50978ba619d284ac0910179424e10c8f42a12306d4128508f89363c02846c41f0a21422e1f08472a1130ea41e150878c9e4216300869ea10717a4057844ea103176c1a386769e0314741408f010a121fbc2d1868ca0ff13c432d507d8e3e19da0cfc19f03851f9e3b687e6a0f7180432783ff081a160283cc1f903b541de07d8f40a0eb3e4428450738bbe18d434050718fc2196c837c7550f9941b617b82c28f7f1ad43df506b811e02da834c6b30f9d419e0fe83128b1f08142c7506584320cc2831c2050b2541861a6833089a7134c3b7877ea0bf023c05e4fe58baa3f9282ec48b0a85416e0e082c2a0b31fbc7c88796a0af3d5433d42819f221acc1405055823a1b943585053811e02e2828c5b50d01413e245841b08e541362ec8674a097036c05d50498c0a3eca823c5e50d014116250851f0826142281fc5bb0d3d40be24d9001882a14227ffc02b024d3fe607d81269fef139c27284a7024d3fa625185109fcb0ee42ad4fd9841e0c8a7e5c2030b253ed6302869e9ee7036405d4f6784121eba23ac5bb08e93d7e1d283e69ea71ab43584f1d89e6196a3cbc4130f2d3c4e0188ff89e0f198c7ff467d8cc619f277ac049207d3a5e00d8e969ddf40947ec42818cc60a022cdc59b1e391fb63328ef48fc3192c7e547db8cde3ed23ecc33b1fc90f6e30183da8fa719c477747d18a5a3c4a3e5c54b205d1f263348f068f8f010c7fb47c58a9640023ddc2011fd11ee63328f528f6317cc7b347a18bd23d7a276c66509d91e5e3338f72864319a4190455b8a92156a084c033021115d62a58574835700d40d541ad806a06b20d4c03503510eee01b83ba877b00dc1de40a38062028a04fc031013d028601880a0814b00c4052411d8086047208dc043023504860218120823f010c08f411980860462086c033021902d602080b483a701140e9410f8066043a085c03302150f5e02383d687ab011c1ea46918cca1a42387c7e10e1d1d663f087588ed31f843b447938fc21e5a361c7ed0d851d563f687a080271ec4009474d8f621d32383c7b10e0d1b363d886cc8daf1ec436b47538f621d523a5c7cb0e951ba63e586e88dbb1f2c36e47478f961d4a394c7470e511c563a387148edb1e4c3b6475b8f261d6a3d7c7bb0f5d1e663dd87b88f231f4c3e847258fa61c923b5c7d30ed51e3e3e987988e771cec3c847878e761e1a3a7c73b0e9d1de639d87788ecf1cec3b347098f1e1c22357c7db0d5d1e163ed87848e931f6c3a446f18fb61bc2356c7d90d591e263ec87888e171f64385461d8f9218723dfc7c70c391b163e2861c8d871efc30e405b8d8a016a35ec6c300b51aee35e805a8d631aec02d40138d62004a357c6af0025410e2f685778a9615da3bec7ef0fc21df42874fa98cca3ea218ec66906390c8e3348322863f19a418f46758cc619d233dc6630cf53be63318ef88d2b199434a450f8cce143a284c6670a11142e333850a8a1b199c286455d8a9215722afc5490abd40ae027902aa053012481446c980961b227d6c5e91f593bfe3388efe9f6719b47d94f4180963d02820c1f303b53e5e2a88f969e9f00ec7a74f4b809e3d2a7c3c2191f0d3dee3358f7a9efb17ec7be45198cde14620b0c66f02c13d0e3388f429e6f07cc79b4f2b83f23caa0eec04d03b9077e02681de83c701340f143e7809e0f9a1f5c04f07d50f9602783e487c7013c1f143e9809e0fa2351c66d0d451a8633686a08d4b19b4352469f8cda1a7a353c66d0d4d1636336858c83c301340f041c5807a071228ac66f0a29144e3378512866719c419945118cde144228bc66f0a2d1a1633586848347155c0d143b18aaa0ec205ec0490179161e2a985868253012c094412b809604aa096c04b025902ee02480ba816f012405b40b9809202e2058c0390161045601d8114824f012c093456d8aa215b22c2c5530b09160e2a985828b03154c2c041c3807a070a0e5c03d0395071e01e81c6839300f40e443c5807e0f121e1c03f07850f2601f83c8878f00fc1e343cb807e0f2a195c67106550cb6338832c865f19c419743318ce20cc21a4c663069115be2a8856e8ae315442b846898cd61a22343c66b0d0d1a0e33586828d0319ac340502d809240b2813c663204d347601e8d1c989f08ac1138c4e8d5b1ab4009503f816e024404985c6a07b09d41368a02a0770f9c2aa83ad0c6540e62e0821f043a18cc81bc4a5094e00ba81acdb71ca20e5470c50338056008c2165031831a061c04480b0a05f17d42bb502d81b611a4814502b87560f92814c0930171409e333866915853fd602784e696a715242a58b529beb32fc12e8df49d2f009c2138ff49a3f106c23c4d1d80c2007c0e34c7998f2347c22d8d1c9b7332f474b8e9a992336e4648845b1b754096025804d05e91ae633186b88f2b3bc43ca50238a96) (ReplayFast.packedGroup 6 0x14402984f7077a1dde3a68776997f011464f804720763322172c04719920b945cbc14b09ba15fe1ff84fc85d3109423c42e585ca32640228c9f008e3324174857f0af6337a2bfc045193e011c6648b97172a42dc015802901fa077c271807707cd0ba61728c99008a327c17382df197e32d41c48cad03ea038c14142e5808a327c0238cc9172e2e540c782e509c60ba42bf82e705be32fc1c58cb48aff011c6648b9505ca2e5c0228c9f0afe46842719213025632d41ca910b1959138e27084e30c650b960228c9f242e0b940d08f49226632d27a4c3951e9232b290bc1f503ee32b41ca8cb4a42b1be436d8108a4270524188812b053603fc31942e9808a327c0238cc9172e0ba481dcf2b19bd0ba602582e905ca40ec1fe85449e9f05147a75211833a070a907c1f50406161210ec2a3043a0caa83cc58720f21602906c57103fe15aa905c5e1077e15c2904c5e904ad481e06b906aa40b107c28a50cd8942143a276c36b09da0bfc86687f0a4070dd42c64f01893614b478052018c923dba0e5c1fd039547fe36b86f4a3fb0e4432f50d9a08a147c86c51fba0fa1a3230ec1a70c3947e60a38128a3ef3d5428651f5a1023ddc7c251f38cea47c6834865aa3df15d432d83cd09e213928f6c3e121fe479c27785870d9207e401481da9b77364c6dd83891b4141c62f8854b20e11f862a5865d20de1f823aac7550fb947ae0368126a3d3128c27251e787c2195427247318c8e1cc2881c671220547963f891e38f22196a8f0c5d70602069c8da51dfa36615728eed1b30cb5476e32d906f0ae947667b785a50639475e39287910f860acc259865ea3ab19748e9c7910f6d474614e832a9f0b17447c2431b8b520c6c3e046c58f5e1b128acd1291edd18768ac82890c39473e84483c3074a13923c0d0030f0147360ff81caa397101c1e546c385121b0a8e4c5ef06ce45828e3c2ff06c64034802d005072d4716336865323870a5431951c184ee0e5a8dfc20b0639469e2f7863d234e3dba7e1c48b1f8541b63f987f120061e442ae865d034a41b28dec62b058546ee8d587f2a37307042f18250a36f182c2ae87938f261ed28dac55d0cba46ce3c987cea3633bc47b751af8536044416251ad84b209540da821b005d46ae3cc860aa3530cfc33b4f1589463c5286ac5e321a940e63389038a34f3dd430451a585c61b228bcd1790785468e15681a8a34303fc07e8632a33f052c26e8128a33b12f4075810c88a7114c2da844a8dff034437f8486a3370a8c10e8330a3330fbc1d0810b0e9e0eea8cbc5e30ad90c460a481f705be0c42796c3c70786178479651958dca04628c9c5b70b8a113a8c8c2bd0229463e31c857088f712f41d083ba88eb11d423d518d8c021a9a8c5c36d06ca0da4533510b80e6442a8c4c2010505347e3028d1ea30f16c42dd844e8e9f1d3c37151859e361cf41cc515d8b9a45728c1c077050546062e683450ced45fe3cc8742a2fb16d42e28250888f179c220c6370d110bce22084470b8d0bae179862b05d545ee10290fca2ab03548aa517989160f8a8bbc1010c6545d606d846d01710b86075810a85af0b8416b86328d9f1c24367510fa21e042a8b9c567078d45c6076810aa2df1b5c3c6516d8dce1b6c085516b801602828b4c0eb02161b6437287c68dc31c2437046d380fa1b4a88ac5e30b8e08ec2b646f38212445408d46d3816a45a436946e981de057c08d86e90de545a67f680a0a2cf057c37786c6a2cb021c06a80b88d1f3bc478d868ea2c71cfc39e87331de21a3a8b0c6690c261ebc39b87f30d1d184e309861922bf3dbc784831ca2bb3de433a51139f42444a8adc2c5059207f40e2515985120be41584fc1807e3f02511ca23067226e28abc343066e27428aac0870161454e20d9082a2a3128c27447698ed21f3a8a7c7910cb92c8625084991641448e19d9122a29b165c7b7514b8d861f3233ec28d0cf945267fe855aa28f185c18e5145818a030c6c95143829e0aec18a5141810202d289fc0d1018e323267bc033006e00d467b513d8bfa083c3f5513b829e0b2289cc4bb021544de057827aa26b0b6c899c149062544c639d86ec9f0740dc27447c58c8a3e6c7c187c4a25f083c1344f5f87f63d7a896c6451f3644ae32e91298f221fc2893c1970351449612081c4a2470ce44f849ad868e0cec1a289aca2430864197511f8c4a0cc288ec1470259446e06b80baa233180c0ec8586a22f042488ac6db0dcd444e30185c685df0a741775111853a0dd488286a08abf17542af510f8d9a1b7a886c28b066e0c7a885c06d0505442607d8128a20f08641a8832a8d43194c1ba86a0a20b16f419946838bce1a0a881c29d0c65440631e90e4a1ff180c32a83e10b0143f62068594a1f70a243e150f9867e1f2287bc5fd0d2519ee2cf867aa1eb18e431950f3834e0ac2868c5d921a127ee2e985db13f5142e24d850a8abf0ee42af50f183820b22877c37f219d43b61a68f42a19f0d348675039852e40e47a150eb83f60a0a874c4150bfe1192873c2ff0cbd416e31c905aa1cb19d438f8690a1c740e419850bf8d461a9431590bea1c3195431950df8916106c845c60321154376043802ea1b711ac2a250c9851a4322260c4f3098143662ec9056a1af051409350d5838215b2869c1d104cd43462ed89dca19f0a5c1964f678bfe))) (q (q (ReplayFast.packedGroup 6 0x469607e91a4a233195c88c512583f644928a2c0c7228944fe069913ea1a3173486849fb8b9a27ea3e5c6450f951f1e09887c680a30104028521387f6484a98dc405242d4636327918ca16b18e485a5041833a41027a5c3fb1e953cde01e8f36a633193c83c53178206025c0b75315866e09d49865015868a09d480a9180a6270dd48e85099a132480296ec29b25b93f567c68fd502ca0cc2988d07d24014c3e17f865ca43304f490c530d86ca4014936530b86ba1a1a39cc7390fd219e2984cf1b0639482e31c81c10f42482c10d8217005e0a6c08882c8a60f3c6434a53058b2e167c8af53038cae161a980c3c5004e02c297fc1fb04820a1297ec2030b294bee3e0872b05a11ac61fc80d30d614be620484fca5ef179434452ad880e4ab297ac19703554bce026802f03b2049a978c20122160c4a977c567038d44e6076813d2271002601b874b0d7e00241dd52ed81b241aa975c2ad021d4ba625f924ca5cf00fc070844500f200841e24561888615841e552e581b602e28bbc0e122ed3c7e1018f1ea5c7025c04a85c6a5c3111495052df8e064ac296ec299005d4b6e073827e9fc7051c7f147778eee0eea84ec67121394b661a28301203a41a432e51c78672471a96bd0651e5e4b560b481651f01428629090a0a5a709dc8408f770c194b4613a860aa59f0ff41f252cd931a25d4294899684d317cc1344cbf8bbe32fa965d1070bce189434452819e8618dc838c5b70d11112e225844f0bc2484a769c0d720a53b0e32584f320e13a7e74f8d2299a7334c769845b1d850b8609882e0a4ff49fc22c92809ebf052416d81269e6b11d47af92a11e6a180c23c52c987864a841d38472a2ef11140584103820645da963c439258b01f406080a0a58708ec2e3529987424a62960c5030a614afe0619296a57b0ffc03c52bb810249da95cc5031c29058e0b180a0a56f0ff423683e2a56b100c22283c2a5673ef437e819084b310bc1e1424f849e16dc12c52b18df20642957c15508dd4ab62b385908eef1ddc27b5215a42a0642955c407078d4aa620083e6a54f070c02981c6a54b101427e52a382ae103427e50f5852a43d21cfc02b073e04a426483d4a5430e941fd83c2a2df031c22e8503016a45bc299529f83f20bb294ec07f01414a2e09c928aa537194493852818eca1d8c3a38fed25024a661f883d4a52f04cc7f8811aa52b081403c529388ba1b4a948c07d018202d2947c15706254a361ff83e2a51703ac926528985ba0b54319528783fe3ca2414c6530d452096414882500f14a1630286a4a50713448b45281801a028200bc017003a01e200ac015003601e293fc3f108b2121a93ec43b014149ee3e087a30af149e608a82b7057e18ca908c3a51ebe0f8c8b8c6030b05023609c91708117022c04685c6a2e7101c8b941f383e6484293bc45b016949d603780770162009c1e146c180661b02939c14b221111be01c80dd00f111a6234846f0b8d49c630286a6a4df11d420d84732472461a936c33706ca1f227edc36704161a3a223c64906d60be47ed8f6e86b30d64223526b87520f22934c0ed24cf12fc8cc5265899e046a367c0a30d9e449a11ac0ed055a0422117c22f0b3e08d22bdc4010af640aa931c4bb0eeb06443ba84f6a4c3065c02286bb0e0609b40d4525f80e601dc1e3802b02294976038806f078e496e01681c6a4b303b409e84bb24334864085525781f61b2292ac1dd004a02da929c1e7032e06b2928c20503fa15b28b4c13122d1493e036807109f91efe3df850ca49b06447a2810a9e3f039c78f524b806e0fdc7de4c018c6e18d40e34be3899e2ec25eecbdd17c60e546004bdd87220e4c5ee524980ba0a0a923c0c3171549167788690a4872e6409e8bcaa14b179c31090a4a48310dc06680a4a47f04c40758118a01330541fa8c2497af40245eb523d855e449a91dc14102722e7206ac0d52473021c05b5237807a00e412b523580fe027a919c0d3018a2e2a89dc30d22760c4a7f0c1971fc148be91786baa46303240688b6ea45f1b6c087522d8d7e1b5405a4bfb810e02e25eccbfb03d22f62915c6eb023548a603a807706292c0622c84cb1601489e29d8680a44b04dc266877182361dc427b5223819201fc04f816382c60642910c1330235487e313862d09d148762068590a43715442ab81ff038d485e2a88555078d44ce17b83969fa319341b4902303a23f427a6c03b1e99435620183c6863f1ccc18f503b82ae01e410081fd04a53ee60ee82f0985307f40e34baf983630a42678bae9e9b03d40448f809e930d7465fc6350d1121360b58167005d0c462f7863d1edd0b9631c90d48203025c080816e80a3010c0288c8685bf3d3427b410d85964844029c5e30ad501460238cc905ca014481d8639008a327c0238fb9199101460238cc900a22e5c66a40519e9e31fc0228c9f00a20b7c65a82e5008e332408684bd19820fec029410d808a327c42682ad19360b2c2b28cde80a70b940238053199101461728047199244cc0288cc100a7484c2b18cde80a3485c63f8047199232fc26e8cd50992011464f84bd00a221347a485590596326c15683111969014625e84c9000e014402982a7021a4866371877909ed485e899804719920b940228c9f1e9e18e47dcccdf03f23ee2909c3a5078d44ce0238cc92077100466f4f498012) (ReplayFast.packedGroup 6 0x24b62e5937084c32bd44968b4304ea17cc2e78bf51bd6329c1308f108397072c3554781874e171a0e5c9b904fa072a3abc5cb09360ee420987810ab5072e6b8815906aa05b499881cb250218dc97b86890b6617247a38e3d16ae2d3457e849b0772146c2098e831c52143411587569e8f0a5c1e4926b079600b484e807500ee07147a382c29c7b267c13b937726e638f48e58e29077225929bbcaef07724c7c3c787b726eb17cc7c253738a3625926eec2ff261e0e5c3a287d6925b2d0c28d8af483970564998892d14ae2d5c1a18301034e4d6c6fd81cb1bb924b60ac933126ea0564998899f04ee385c8e68ddd034e24b2998c9ff140a27e424d93310c6e4bdc4f083b90a36104c98f87818f021432998ca0513fe172c4dd830126b617cc30587b70f1e1e4498f8661097238f49988e049ae30d549b98d71122a4dd61a1892ca57335bc70285031c0d35c61aa919b039224546b88a5716ae069c9ad8ddc9ae309dc6b88e131bba4dd442e885f1f1e4ae45285375834e267a9b9c2970c6e41c68388330a6e317cc305472386024c3c14487cf0e460aca4dcc9b9197e1aaa7b0c1b905853c4624d851b08262fc47b0456b8bc215ac788856c9c370e9c1e147679b2205c470d405b80b61d9c2434e1b9c3a33f46c884bb0a72386a9b7c30114614db61808a50a6d71904279865ea6b709b413a8a0493730d5435542f593720bd4354935a85eb26e41b082f504320cac31289ab2683179c34442f593720bd49a0935aa6d3054408a43df809e0f7c017534186c24a049a0892ca20701dc27e49b985ea0d549b48351137132ae1448f9693730d84881834d0ca60a7481e827d134e46342c692710b16268c2de85eb0c7e0ccc4dc857720be098c6554f619ec214329b4c35513554d9e23f8452a683267c38889149ce3052c0944e67a68214426a6ce731a9a13447334e61812e02242274d159ce2345425e8e6085eb4d8417a536586020bfc50b536389361432906d2a10ad6100490647698ed2196a9b0c355197d4d7e79e935d8d9213ba906d20d0b2615aa17ac2f526b70d843559103253f47442de858c85eb0d4417a510386d224fa831c63f0bda15dc837865c85eb1aac1b089a705ea244c8c689a30bda3e143db8e418f224c3c49f4c578ba208ca4f8c453089e00fc7c642f58d56194c14e89a704fa40f41b0918d0d4e16f4199834d02d205940bd89a3053a1aac32986a70b7a0ccc2d8918d0c7e27c417a862309921aac32986a70bd646344dc85770aea07341e682ed09ca48a429a906318ae38d47208e3d1ddf10e493c49b99ed21e9c3db87d51f0a197418089b885eb0a74812855122064a7c252803d03e600bc17682f50366052418a49f19dde07344f8534da69a3e124f8c9a70bda18fc2bb8f690f4e1edc3ea8f850cb613cc4f84f978cce126c3e04a1586022852781cf970ada3c0c2b8529f8ada15c42038f0320c64a7a9acd1d30cb53c460dc8f10a4030dac90050758e62128429590750fdd4d5e2e590030e261e6498f8233086e1842397c20508021652168c20f051a074416882670e3a1cba8dec61f2379424610b9090a6ab0bdc32e471b8bf209d438d535384ea46ea9a8c0f302514d3e968934da3a64c3a385c6491de23c6c7b785a51eb909962e9855c83a7083c2ae855b0cba196c182830707ee06a438087030e161aec139839b018644bc13285f903a54b462f992d0a69710a442685130a2a12ac215802e895307640d14429895210a42885349883e02bc2f48450a61f190c987534584320a5c3d081b526894d1e01e80690076019c18982c0a68b08647d687a10bd207ec141803d00ba3f5496b5319805a0eb498c5343836a068a9a0c62d0b8d4cfe0c7853ea67b0a5c832533b82263c8e2498f22a673172c8018799263e10d43045337a66e18c428853378a2a144431184a9058606d44265335a37618f41c7933284ff086412840ad858206340fd8241015a09fa999d12b06211c6e0e8871b20454cc691482050b2946ee2f785cb23760c42350c6a10b7a4c4a997c33b0cee1f7478d83670c923d742d2907ca6131f742d29308a65b08648e8532b88020f8a8a9c48b22a54ca6251908ca3ab442c1418115032a06323edc6870b6a1f6a8dfd1d50c1544a68948310a0fb41f47b750f9a3523f3c87c46f585160cf48df401380261bd40af531785fa190c32e527b8a9649ea889c5532225438e33890e2a623170c98b50998b9a4262974c5cd262149fe09c92e88eef0fdc3bb52638282498a93cc0cd24fd1b3e0f386ce829f053c93c524980c24922276c63d09d9493609c924ca2f30ff48bc51158aa24452986c3372619482e1ab920aa527032494952d38b9a4b4a968c5cd25a13f6e19c8fdaa57f03bc95f529781de4a5a8b7c08122dd4c9e31e91fa8b5704cc0c8431b8b560c6a309c5a10c254c663009318a40317bc90052eb82764baa973c40325cd3f8e0258fe2a5970d749654235827608d295dc0c7257549de0639276a1eb154487a521187f64842932c13724c948f60f3923ca64b04e408546d381821b4a23dc3f308f5467609b919ca34707bc8d142818a3a0a02991c63f0cb93d262f08f48a5ff037c97f52ad83fe4ab2977c1ff25dd15862058560a643102c7e5444186b61102940c34f2501449e0f39126a63f172c2ad531d8bbe3d228c8c14f2321)) (q (ReplayFast.packedGroup 6 0x277e35489508eb30d5c3b3875913a31aa44d34767815e3eac3b381888eb317cc4e883570d52207c4118963125a173c4ca851b08263ec44ce90b503820ecc127860b01361ed43ac843c93a31aa422b492d86ae14549a581b522f91d9e29d91928e7b1e44987421b8396086a2b5d0b505ca43d41d492f084371aa410d87670e7a269c994903d02b22f7c4e8820f125a15ac19087370f3249ac489456b8bc242343188623265210a40b58167066a0ce4564884310824944426856b03724a8c79382c9267614fa496c20f0be640f44ef83210e6e1e647c2892c93bf40f419c9123125a1904279935893a32ae432084f326b2274239ec6a90ece40f410d8bdf085205ac0ac86a913be18e454f8acd11f223dc501884d25ba0ce485181b91e361cf41cb82f7058605e41634a9f885205642f98951041e2a7c17b8ac906421cdc3cc8f8512252b2631c816b066a0ce44218841109a4b747b04a9f841e056487d90050641277e21486a90792277c5668b5515f6280c1dc83391c5238340bc817b19fe314c25d843913fb389c29a8e2493bf05642f98af3153e182c3da87332146277c7d889fc953f2b2454f4767843610a40ac86a917be0d5c95c85f304ea4db48dc91ab041e0bdc3b383211fa21cdc0e0879915e6182a9b6c357015e107c9a4824f21060704998c491078d46ae13a85f3085246e48d592fba16a0b94978c407078546ae57991aa8ecf0d5c21482f707223f443b3803d036a0ddc34c884d052a012c02682f0a35709d42f992f123561cda579c5cf0b962bca978c20f0be605641918617237d46e61ab889711362a7c9a5821723722b267d88ac8a5730d5c214816b11f223dc42692dd036a45f4127851102ee188c164421b8d52086c81e815917be25444d3891321461cdc3cc926b8ba24dc2496ca03125a27f292ec5cb0c1527464e8937515992f7e1b2895084371aa41ab8bdf06ae3eac2e2821b21e204440b74bdf82b22f7c85a82e52372101c10d83c323ab00ac0b7519b820605ba87dc9510672244a878d0830a76300a849c63921e13f46127817705813ec61dc89b89f1312e43db87910cc13d1e32190fa9cbf037c0584bdb82ee095a17ac2bd029e068c1d7421f836a095a0e5c2f503961aa422b821e8f7f05dc15e824e88bf345425d84bf1cbd115e13a89a6843f087c354845f0d360dd41a8845702b205b41938bdb25e21efc9a2905b17bd39060ca8171050606ec16047bf88be0dd4354821f08ae05945ed910b25e2285408a87bf1c81343e68784b91a251efe0b683510d52063c60187be9ae305948858115064e05a41a8869b04321aa43388d71031a018403481f503f6080c1228f8103463cbc7c4802f0c760e9c2b74c03815e06323dfc9950cce05641ba89630f7e146c6014bdb82da05641a8837504321aa47d68bdb23722f7e4d3899512c61d5c4ce4bdb82b21aa41868a1517b62f7c3dfc92b127e26544b182890c86126c28d84130f7d115e1a8933d142a115c7a38e41873a39043a04f47a0ca0a9499e910b022a0d440c781869e23269c4c589731d86268a22bc81f104642b422b471b85fe24fa22fc21f04321aa415f83512626463449589a31fa224fa15fc34b2125087e354903d043e05b40b481650ce2117c192832706ea0ca434d86990d520afa179c5f11f610afe13e8159134e244c49f89950ba21c6c2f9820905fe199c78889631e8e0bcc15f853b02e642ec22981fd07663c9c4dc87b18c72267215fc2bf0a7d0bce49f864309e2055c32f83130faa07dc102871d0b061ec40e889a2857f207c4118f8105e61244249919b031a3ce42a482bf040a15ac4ce519b8cce11fc245860d12e61ed4831c415061d3d1e33382090be617447028e0717b614042d7445f84fa087c0b486a91e8e194c70f927108bd3d1e354918d134e24fc4d18be785fe0cbe0e89062843f1aa4197837517ce46d410f4cab80de01b4189471b927e0bfc1868f471255087e354832f06ea2f9c34c919b04fa19c44d38913127e26542e885f304120bfc22b82970662170410f92b90e36061c0c7839d23561d0a38dc93f1046207c088802f029e4c6438d89a288af0c3422b4be784fa0cd41a6830d142a0e5c5ef8bdb0e862f9c28a840f084a269c48989730ba23d9a5f3c335142a0e5c39f827d061a2f6c495893f132a190c6554a1585fe285222bcca325722652197c457065e0cb42de8be58c561a9a22bc27d17ce2f9486786a9066a269c4898ca30ba217cc10483970e861c4c38e87990f5e315c134860d0866115c36951b7891611e28dac5130a2a18c42e283309e8f0d0c6fd4e778c7215aa651c3011255117e5f38be5017a328c4d3891312e6117c10482618ba217cc2d741cb839609843554e3d8a9619340e892fa9bd7126c6f5426193520d641304dfd8b9646d26f5c4130a19367e7238dfd0726367a653c64322964c3a130c21906a6179c65f86890c4a0cc4130826b22163f240b68165022a2fd44cf8d7103f6080c653825702e637ac73b83911ba137ae49687b70f1e4c7c1dc84bf26de34626b8cf6323a9329e1018e4f1d1a4dbc28d936c97eb1e845a1c1fb25fe0a0c92e80e708a526e62e589b9263d098610c83530bce1a24312833102b232fc91b8f8704aa06941658d1d1f5a42b4055906b04c209d45a147578a361d5a5a1c5cb0be646da4dcc7930c15) (ReplayFast.packedGroup 6 0x24ec329927112dd38962e68a6b84321c545354e138bc615ba5f0cbe10c1929ae33b8675066a14849898a6b10c6219485649c78cea420429089c69c2315b43ea4e0d82da058241bc16d236920d633b9081066a20d441b90ad13b137ae9a780949bc702d46eecff3032136d609986fe82c701fc06481629aeb0e241ca8dbc8233445c08c4d1581da04e490a4d0f9e8a06425fac033006e131a5f0c47f267d2d5e14e8375220a480a4f3c9e701292d0e1a391c094af0dd494f4a5386c24632502c73d0fc527fe180901493cf173428e86750e2b1f942b6c79925a108c620f85e9015e4d248418493092242349a58429078e188c10b81b704a615b410182828437484c23941cb82b2071e2128514812b086c11885e5039602540e38acf0882295c180930d0bca11041358714938b0e2c6ca432186ca083c19047bd86ae02bc8c98faa8f3b0d8c86247578a963e5210dc1cb012a071c567821b04621d5c52b830126191d5e1ac8a0506722bf41ac835b197e2d5c1dc827d1c1a472c70b421b839602540e38acf0436295c1188afd26b64c745ab85d5077249b439b90030ab5086e04a821b04611c5e2518632854317dc7ca4231812a1aaa10dc35926b5071e10d8d0f012a09d40e3823084d30a8401741c78d56071c21e842f137617cc1348a512652291c32084f30e1f4d647c242699376174419c85f3041e0d943348f850f6a1ecc399870f0e2e0c7411982690c32418c36941c78bca0d7498e80af038e2d0c8858bf513be464c87884510806124c08a925f002d08c613a821b1a1e02543558231087b0c0498a4231946217cc7d88a53197e0cd451885cf0be6083c1b2931d137610f43058305060e1ed43de87330e1e1d1418e823304620e6c148809d25be06b238ac1c726b5140627a8f5285671c5415984bb097e140433041c78bca0d7498e80af1f56093c2e2821708a243c492f81c68e5317c43ab47278e4a1e4415984bb0cc11c56393872920061f5c98f84b90cc113161dc931e84370254355876d043513061e38452887b0d9462983970c2e453c3a04431a31e0ecc262421b812a086c68784c11a2a1aac1ad82950c6e1e7416181a50d12172465f866904fa10f44e2833904162f84118870d0e2a1ef43c98af50be618342188f948f3b18dc65f827d087a271419c8e17239645ec70684b91c2110f621e83391c25130604a86ab09821db62f28440898309dc04a8d151aea1aac1ad843d93c232fc4ff83b90e464c7c4f3879d0eda130421e89f889833c347878497098227ca6bbc38f072a36d26bac2770d5618dc1ac835b1389131616381070989271697b8cbf13c227fc28d83b90e4627e498f89e720063c3c3ea89f30f3f190478e47938ba215743cf878f0e2a1edc11887698b4a182a3adc713046513163b484c48eaf120430447238be2172c1dc8481263e16be3c98608887b172c24d841307721d5c98f81590f3a1d6c3b6843d098e026c083818a843702540e58d750436299c2d793651bd516be355835b138a09dc19c85af25ee32fc31b8a8b26ca0c3450b81a71c9e47346f145af841629bc2e88cbf15160ee498f879f0f1e1c543db8c570c2210e474691cb1d05086e6ba809505fe35dc10d83350b5e274498a89ba8b5f02540e589d304ee0da46ee44b7a2aa061210dcd77061a0bfc6ba80950d56072c2d786351c4a27444dd89ff066e086c39184b71c9538964e98a2520162b2a6bbcd75012a1aac0e5863706b616be97b8d7713a232fc4f085af13fd35de97b8aa10b5e32fc5654d75812a343c6ba93651aee37ae98a8a169aef0254355835d1a1e35d404a86ab03960d8c186936506f2391c19b82750be64c7472b8a53043612d44dc4d75812a34561ac86aa9a1f072c04a895299ff17b49a64afba16a2bec9058217254241e2653c1cd05ee0bb2056c0af05ea02b2651c36518a7083c13a900506392ae614c8ab897ef1804327858297e313cc2614bdf8c0a280a04ac6a9039602544a889a719464c544954bb58b520c8a5aac405078506e628d8dea812b06e404a827c95f7482c3c04095839602540dc445fa41615aa17ac3570326044c60142d188be343c68a409584d61aa433682d10ca6025454f82f4812b0b44329826b0d5219b404a82f58ad626744d389630be63ec204ac2950ca60d5c88580af012a40942c680ad8bd216f48c39209246e2bea04ac0af052a194c1ab910b0cda0bd482d8e41015a00ec088809502de107c214934921aa420a04ac5e900360254730920915f706ec79142f5815e0a541ab820105b20a0c032805d032a039c6019083232604442df82f495930a5410082d90506019402e934b1573085c9a149df8b6a171412b42d18d522f7c4ef8377134e1aa41684a9f86ae02bc0c4853b032a464c14181bb24110b46135893f0e3617cc32182d1231a268a501c41b236d1e062a885e3216a1e0497d49d184ee471a3acc03d0072093a2d7c3b9261e14068d9931e84371524334828d194d06e60e5821b13a21d644ef81b9240a19a4354903d041e244c4ca85010b5e2fdc71d850504c116be28385030b5d14065da8d7504c214046bb41b993be1aa43ac903d0be6280c0b085150a263f342e284250c620ddc40f882312c63c449a58fb1095206e44ce4a03841e19a4354903d1226258c4ca851b082616be2e885f317e216ba219c4330c19)))) (q (q (ReplayFast.packedGroup 6 0x287e32190e68eb70d1c3ad4a1989322fc23adc5db210209b4104875b0fc927be32d84b90ab527762a585f7082a1eba0eac33b06c607524e3c36921791b7636e8764938b148428e8aee925b113c454d33108a1221e78d8618905f16fc3194781a5ba18ca30cc5a90c320c723b3cbe107351c9e41a8e048e2714749b1461b905e0282261c29720c112ae6de83251b61117e09d84c284630dfc15f409d815e09f204ac095013a3eba089c47f25a5027604a8113138a0d9404e41d39f9e420204ec33b041e08c433c87dd1e360c7430d81d3013a1d9a118c1d30ece0cec22f8231110e1f7478d832102b23f344c942318b1a16ec8c685210ca60cec33682310fba3c6c936832102b23f3438942318a420cec3318677203a16641188301051649b439a879123ae4dac31f8b451fd22cda22fc521041e074c3b3833b0cc61a6c22f87e50fba3c6c9368321063a056430c82870956264c902851513ba434420784251ece2b62255c7130852144c90285150c4612ac45488a7145e10ac0178357125a06d456482c28e272bb452683570e25117e29081d30ece194c19d866d210219dc80e87810e6a1e4422f89c721a24ca43cf89ee88bf08c4180828b0e4d08c650c842908be107c8419349092600fc118806110ae0a0c9b6445f9152229c517845f15e11e0619d901d0a4249b419081590f02271c90290d08f03194c3368a19240a14542e28780943323844728a4d08be2d02263c33b098e0854502c59f0ced1d9e19d820f127a3d7439c84c786760bfc321828d1eba085439a86770f22166c257865e83a7131c28e849b013b0cec33c87dd1e3649b4329866d1036205c494809d0bb6174c488845f1335027619d86790fba3c6c9368929102e206440d820f063a0a4430b83210fc61dac5fa87e90e8a1e443f2871d2006075404e891108be074c4cd4713953e1d9a263c33b0a3a126c0ea893c846717fc3d7409d8cf21fa43a287e30ed61f943898fc704da0e5c1198305060e058c04e84c693cf11642ba49cd8cb612c498f49c5822619f404a488d809a013c2c3479d8b8a094a3abc5ed0c151cb61838162898f064468a86fd0986492c26342158fba3c6c3f187910e5a0bfc321828d0f3a3d749b5865f05a6085427a86e88cfb0cec2e687150ced0756321867c8227044c4a78113012a075444687df0ead270617f936a8eaf22344e289c1138e1f8c3c887dd13261d5c18089288eaf198c9b589111312176c328929b041246343538971134217ac20a8756939709b448849c1938e1f8c3c890ed069a16f494f86a7127a194417f89c0938f420433c851d13ed27161a3891093834dac4c449bd84da27da446c375127a0bfc1b088870fd21d1448883472179221e840891083ab044c04a81d510e2223415f82cd061a0afc1a889bd0fc6221a4dec2ff0cc624a41a28bff04cd221e4948345110e19e2446c351265a24f2133c64304cd07560ea887186a220da0eac113012a0dd449e8a0503a9099e14491d683ab0dd449e82ff0d361a641b082190cda21c413588870cea425c33c859f0b92165c2ec8335068a48dc3c082670e3a1d0c1ce818f0d3602bc9a281d484cf24f413381d1103626844948afb1335221e28e899290e308644388675212e19e42ec83451f5a1e06517878115e121c6290851d1f5a2bb2423c1510afd20d64e28e1c905f3fbc243456d82b24cf2218c35121590cae19a883683ab35c40c44113812a17344f389c105ee0c0417f81d5065615b43f2867721020cd41c788352652423421486230c6218a4218882f135a406c41982c3058a4d2c0899351033a0bc2218d08d0c62125c3118430906b22344e68e250bd202bc2f992d113721edc1d9878f08a209940d289de905f26f452e90810fc615ae3c8879e886317a420f93492106221c01f84910c8213cc11883c7108e0704218432b83aa0bfc2e6832b0ada1f94417432b8b9a15b43f28677066a0cac43841d585fe0c0417b85cd106a271c2e6856b0ada1f9433b8675066a148480f887f14b628649a59337157206d40ea89df22fa02ac141456b8b9a19b454c8a1f14be148432986750ad61f9455e9003098920d62e689cb0e2a20d2529c34d2159272e2e682ff14d527064f3809514c6270454d8abf265239043f1879126d64c8c4e58ab514a62d0a720d08112052afe4e6908116861f8c1b087912646463455f4a9b938239044438a9b23a64daa54dc41f1535221e9948889110e08c2720c7150be609d444685cd0cea460471292d11f1226e2712c88b143e482c55e4a9b8b9a09d42f9860d08fe420a4e0d34f0b9a2a6c4e08361105e1f8c3c893230fbe0d848c68990905f19dc840882e938317345a1882f0cee1fa43a289c095374d3c54d871510e308642e6867723020cd49898871142237ae0569344968742047d38b42953705b4902432b843217a4336841f211a399c318869b0655298e4f380951bd638942e68a63138f1c544e34a639c224dac9918a9b06c2463455f8a63156a163471dc5bb1fd12a6e708936b0cda09d42f990151c522a5c52d8a190ca215ac54d89b90cc212e48ae4e298be609d4713c52122b938962e68e25106a1f943f187e90f321e443a2932313820d848c6895f0b9a389a4e0cb43105e09d41cb482f866a295c4e0882d105e42b241ac6750a4220d2713c361231a09d42f9860d0902) (q (ReplayFast.packedGroup 6 0x2bca254c29f095116a61aa816d066218942d487d2953f00d49304a9ba3664c8a52ac5b10b6a280634f86290a21274628e852115d926d62dd8510935f179c98548f38c9e2a7a478c47f089d1f6e1bb86a2898f01d4263433d86b60cf23aac6a920e51bce2ef8a5a8c331ab435845a98b6a1a22263c06d092912be04086e88647425c3aa9022856704c407586f283ab46d404a832303aa0d8c321828d0b521ccc30c90c5092e494210ac20f0639075619184af05fe0d8c8da809503aa0acc10a84c716950c8e16683170cd20a3415981d5236a025419b833b067226bc19182ff0c8642f498787cf0fb61f0424c898a8fb7421c2a58b531402295447988f124161f6a4d7d08716b642f42a58a9b16751f6e8438b1115ee17c42e78275237d131e843832f168d0c7e84389a285e7173c17941d5863e13fc15986ab06460d8c17f91b50c860a340ea8b5d162a274450384c71cc216a48e38b3c898f0cd419b8a5911fa23ec214934b042e06d43d08aff25f61c8c5ac431f85661aac8da831f03aa2d3a18fc2b3236a34544d542b3935e0d8c17f91b5051a0b3404a84c70566414418f85a88cf7139c1fe8e668b530bfc96944c7866a1f6c56444afa36a025424d836305fe190c14692d6864726d419184af084a46d404a836305fe0a340ea8f0f038e14440ac84970c523ed459e936b09e61f3c55a8733176912be19189b506c612bc19d8214895f46d404a8b4f2092421c5988b47164213cc2a58ab483ab0d8c17f828d059a0cec26381d50cf639e474787cf095e0c32191d1b5012a0d8c321828d261e1f3c3998f970b5230c41918c36936b0d8c8da8643051a02541598f0d0fb6125c19a861905fb1f3c98742b3935e46d404a82cd05fe2b2419a907306c60a341ae835b061a39e417e89d113ea0acc4da42fd968227dc17e8a4c95931a1c34285e70c6e0c347288337159126be24d91b5012a0d8c17f8643051a0b344d7833525af1864969c73f0f9e0e6450f818f253d26be7bd86870d0a179c31b830d1cf2394428d8337067226ba922c655248946ce8d99236a36b190c39ec73d2369432e25190cb0d114ae619d836e83b7085c0ed473d8e7a1fc28a6c7cf0f9a1acc778914c8ee304dc3b845d58a92175439a51b98b76114239ac6690bfa083c3d7433d8c6e1a1217ec28d05fa069c37a833d23721cd294fc4f10a8149ae334820b0ba21eba241c483090a0b7a3d6c4130f59497e28d88cea46f17542ae44b389022c121b7c64306dd12be50f84af096648dc15d8d2ea38f1ccc8e38160863f056418f525182b2144a922c3e109dd48de17f8a1f095e39e290ac5fb0a5a1a52828c5130a2a188c8284faf82a206121b7c28d06de3eba74fce9f1d45482690181570a81480e2a092f90a851ac630586090d62196a8ecc5ef0bf625c28e9c0a90842113a8e6c4c523664c5a8e5c65509d10c6635990b1063219e213dc21904f5471e0ac90c4a30b4c1483e459989361662870c55321c1432e30f84e89e3b1c7c84b45a1803a432a2ccc51d230a16642d08f1d0ce946ae1dc91aaa38317bc97451b98e4a0ac28dbc5cd0ce9432e02f811487bb1524865909687630f741d851b586e63d82870c4a321c119ee39986b30cf60c720a4c149025546c62f79098a2f7083c8bd43238a060c8a8d5d1dd263d20de1aa8836a30b198c3e087c30fde1f8c8a64fb78c7a3eda78ccf190e612a6e24c8a9aa307154c2c58c38a2bf0a2c31e900586e217f4107915e939b152431e86650fe61fc48018791139a1f0a71dce3b200945ee2ff84111f2908ce20a8232a29f16f412a514da29a19d2750c4f31d4142c67c886b321621c4a8a5c3711ec11ce619f8738a247172c3d750f581ae02e24fdc9fb0ce943c60b69064a1cf14848264269853e09a286ac0c30321434e7f485bb1f6543468988530a17b0ddc723509b9fb61c32831c37d1d4940962fd8e8c9e230c0431e8f108bbb17748125061841209b4869505b8b8a145a82cc63d1fa140be01e803b059140962fd841122c1406e2f989b897ff3e9c5ff50058ca21a9a7f9c78f1fc93fbe0a2935084631a2c11842d385a6045c2744fd587c2195430190789fa30db47b04fcda0b21a427c5c5fd1f152f965f283329f173e2c3cb429385260a443568701035115e60e885789f6314b48174fafa60a4cba730c4991cc1085626382150cf13dae2e88f6a9f5749143e64e619cc2186633487330c313e26295908e9ecf14ac84d87b89ec317f47b74f538fba3bc41884f458bde173483e4f3fa63e12e432d4f1da3621f72788c3430fd91f261b3863d0cca0c0414583370c26475c39a87f123b1184e2d486128e731ce43e44e8d8bb60d1c83e4e83880e485a733c4e909ce12941f242a18a9610541504e618f9e4daa723c6510d45390603891829c4b09f471f4e1d869a1a826dec4f31ce936c61aa86869ae305b477646198c321f0268ac49b0a3a07525ffc347138d2fc608b8bf097eb0d5c14b821925ae1e840da8fd497e30bdc79f4be1943e1f5c3a28398823303ac0988118966f0d4c84f4afb957a287a564c33913692afe10c9312957b1f34361c6430d852ad6334828d0c86452c50f4a9f8c02160254dc64122961e7a54cc27526e129ae20283ca94c70d9419b8301230a49b252fc47f08e91c3e2f6863f0e1d297613a85f30c19296e01f803d0ae1) (ReplayFast.packedGroup 6 0x56487744ed89aa1a5431b84ed12a127464f98fb689db135431b89991329135634a88090c7a0cbc311908f09aa27442908fd10fde27cc359901d21020cd449e84ed09e6329c77b879713ed3bde345862513322d744ec4ca78f962b024e8c32f0c7a3cfa348d32902c205b44a144d586da1354404863d211e0cbc2e9869521ca1a444f98ac1065e18f440485d321ca1a444f984d513a20cbc31e88090ba6439434887ef0d66407419a908113e6135484789f791c223944ed89f689ab188c3cb868b06fa0cbc2e98695101218f4564836d1fa243943f8852109aa1f2e54e9329156d1e5e0b6905b09851a5631e832f1e8e3bdc8da8637127e1a2c18b837d0d291cd6311861f09c91a567aa86950c6e268c3c88f690c4a187c3e58ca726451a5631e86370bfa20247aa832f09aa1a542e589a68d2b188c31b832f0c7a20247a383670d2a1fbc3998f910fe615244c583210e6a056420787970a2e26523cbc797082a258c86f89729eab0d9c3f890f69e8f0cbc31b833b06ce4cd44d344d589e6126426a45d588221752404c63d065e291c404833b1def40743ee8ef11ded20264a38637130218f419788091e7f425c3ee8ef10d1b17f43464a53869a08643d0803d1196276a404c34d065e174c31e8809101a294c4bc851f12ae276c48383470bfa47ea78bc63d23ca3eda77cc33b20393bde1b386909dd70d9c2d24e618bfa3dfa6b8d24507c2422c88c81251f41169634986910b4a451a68ac20f0465314e77b851d20ad30de0758131222d30c62968fa89817188c30f935d09c930262c58eea97ff0cec4a64bf18c4642325a7c6231e192bfe3238f8883af180c31c86230c3e479c1f084f92232075a528c0951f69281672089fb81ce12524fac7e50f322a624f3c6630a92147411987e5212d267e4f3860885fb281417e47b197fe420235cc371067644f2197c32f0c7225ea2c0c33b0d720c82197c7b10fba3bc482c832e83af161c2c0907903ae165246fc33b1e2d2376855934905ea1244249803f24260f1c01080ad00f2161c0fc85808f631ec4528832e8f631ec419790e70c7a18e4312834d133e08848788b4f11ba237c57589db8bd22bfa4cfc6390f62439c4fd908113b627d2197c32f133e2ed604a9086880310040ff8594967f180c8f64af583723d54873432f95ea0cbc528c6390f6218f47e887ef0d66294419d894a94a31ec4528867895eb1ec4197863d1fa21fbc35990e70fe21e442fe836d1d1a18e44ed8b4f167e2bd45a04b4f9e0225b44ae915312192cf628e90b093f714744fd432f865e267e31c899e95ff02b45fa49db8c4a188c4ed4af58bf218fc7b787ef0d661fcc3cc85cd264619dc577c38f0c15276e87890a913b50c661b8863f0b323e6c18c87ee959716f4353432f8d16025419749998c4a188c1a6816d20b60cc2197c7b10c722b2c4cc893905fe0cbc4cd4acb8c3e1a8c1ba899b0cfa252a52cc6230c3e26d434f43198a3a0c623b7c63f0b9a47ca26ac61f0ede1e4426a8bf10cbd1ee629593070f712946290851d0c72188c4c7908d12b91ec631b87b093e71fcc3f890030f2227ca4dcc5cb1371289631e912b1f6d26e630589b90f6e12e48f142078d16025430f9271040e259a187c33b25a23ddc80e4207944a291c31c89790bfe198c20a897f12f64b442e685490f6a0c3c103820f21da251a523c63713012896311861f0a2216ec3534a078d1602524f9c63d1e7d27863028472938f11cc4ddc3ff07cd23ee971919a915f102c94a48ad8602197242fc2890f81217613a839a8faf1a4c14087ee8eff0c048958fd08e571a2c355472187723ae2361cef11fa116a60f38fe084cf099c52142b5871a3972133c267056a0cd417f828d261e1f5c3a2835506ba271c4e942d393e64ca44fc4267812a0ad419a82cd061a0bfc14682d30cc630242d486c3144a2aec13387e31df219e4550851d26522b12361c2ff1812198c19a83510d86099c3f190810cf227cc28e8e0d13f11b0e17f8a471c1a22b22d4c66305fe13cc24c936b15f61f3c51286b306a242044dd42d3812a0ad419a82cd061a0a345688a5906a2281c14482ff0c86302c60491d70e82271a15ac5a9012a0b3418682ff051a190c6058e5118122174144834506862b4447d88fd140e08642188b4f09363e5c7a38afb0d861cac3bf84f109e61c8459e82d315fe1e8473c81a509760ad2169c1b902b2419477f862b0c620d84169485d8b52296442f885d051a2894166830d05fe025485688ad94a2147473c45a9859a0c3417f828d115a16a4512885d10be2ed4528851b012a39e22d4c8ad059a0c3404a8f2105fe0a3445786870b6e16a456791cd159522be04a88af135e27e41a18e50915f146c73c48ad851a190c61b809518623c8455088ad115e2bd485689af0a922bbc4f08667093618761a1861c955742a45554c37946230c604a8f7a976b35c42d44b5d86fe441a597c4a10a524002339c2a10fb90de629490d8851b0a3433982cd062e0de48da836305fe0cec502873f165e0e5a5acc0eb0d812cbe9ad86ab1cba3a041ab830c851b0bfc1b191b5051a07545978c5316592cbe8da81d5165e0ce419b89ed06b2290a502c33b1409074e0e9900c962b104c3d74b11943e1f3c502c7330d6628147ae4af38aa2460a150c66705412b261b69352956b19bc87047d38b9a))) (q (q (ReplayFast.packedGroup 6 0x187c04a8fb5096225cc2fb89a712a2115c2e5820f0c160a843d944b180da0dcc04a832f0ae618dc31184b109ea2cc48468ae90e462cea27ac06d06e6025431c86370c46162c27a89630a1b42344ca44f580da0cbc21783b90e6a3ae2258c0070c3e3ed4036832f0c7218dc3118b07161a423439a858b0e422b6a244c06d06e6025430f86a3000d117e4aa895e882f0cec58843dd8f9e1acc77c406d80da251c523832f061e25fa1dbd087181106662a481990f661ca21dac2ff0653172c13a85f3237d0b4e32083d30bee476a103c3291dd901b64cc8a47065e001c036837512fe1c548409097069a4d1c9a782d314e621ac4ed89cc80db001c10380071c3a0d349a38a47076a4cf40ac8165076e255c0368b1f269e29ca036c32f0a3e104c84b87e50fc61f743cc87910ef6143430a806d25a22c62036c61f000e1a7c3118c0b0cb613c4274812700da064c86d43b7869a276c9248fac876b09f43d582d393d24d3c4df4223a1023e9c7e341d785fe2d0a003c373000e260a0ccc66922f5001e1b9863713560cbc0038dd7203a425c19a83730c6e06644e288eb11d20cec4fc8ac483330cbc5128007203a425c1b9862303321e5c55041998c460cbc0038f0d144a375c80e8199066a0dcc31c861f2652420419d8aab2152274c55d88dd03533b0c4a6419b84ea26e20ccc3730c462bf45a690a906762b3a003c3731352122457c87e30f221e7c00385f106e606644ba90df134906661b9898c800f2be419785d30fca400c3f187910f3e09943cc87dd0cc60dcc2a4860b0c1209ac23f80070a3a06647ca82230f7a0b4a0ccc32f0ba61f943cc860908fe400c2ad83b315f2001c3f187910a3a1e7c1b9840f03521122003c7e50f320cbc2e9819b0c161824069900304ca07b4003861515f2156c1db83b3006a1f8c3c8879f0fba1dac33183730a920a9c1da88270d7a1c240cc8f95082a265c19785d30c1211fc1b98ad103533e142f482d2833307b411181990351066e00386430c2a122457c87e30f221e7c3b587e50f32400c19781d7076a066c2e9860b0c12034c13281ed0ab60edc01a8a2500b50ed627a845f0cc1075e1b986230a3a075c5848f0d1665075e1b9932916922c3c0eb8a8883370dcc47a88db10f6075c45f400789122be419785d30fca400c2ad83b5076e099401a87e30f221e7c3cc87dd144a198c1b98549054e27bc32d865d09ea12c444a83dd033615dc54f915d0c12034c0038417090e1ac43b288db0d7d001e132819b112a00d400386bd0e123e140d446b1890e3bdc3b290df11ea1afa20bc65b09ea198c413860901a600d435886bd0d5a1c2420b81a904463e5277bc487117e3f7a54fc5f30aef0dcc4d4448986e612242f689a889130cbc3f187910fca400c2e9863f13de156c32d84f5076e1e645128373091218244d444898c7e1f943d385770fc61e441979003264622541328373054e1224069915d1351122602280350d7e2a7c3b2915d09112be619785d30fca400c2ad83b704ca1f8c3c887990f4e28941b982a715fa255457c863f0bda410c32d860b0c12079c27a80d3153d1cd631c921314d61cd2730c63f23dd2b4620f8448944b28947f24aa186762a82562cad11bae2b12712c7b71531329e2e58a9893f3276c84089f8969f07d41414aef86e602523cbcae70f2e27124aac37312ca1a464ab85d58c020dcc30f84d5812a1a7a218cf0d0f2e2a4a1b9c3730c6e10c426a899912a1135621883730c7a0cbc31b862306ce13544b985fb1ede42343f985d512c513563118f0d06e510c619785d30d7218f4197862308620dcc26a8aef0a42144420f842512a913561b9843109aa188c297908d169e14843488958969f18f41978aef9162425a3e2c63d169d142e2858f9a86e70cbc2188aef194e1354577852b0a5a0dcc31b89731316075c4d1836d0c7a188c30f87c495df18dc4ca832f08622bbc4c94695916242021b9c373236a24da1b9c431065e18dc2fe8e2506e61a5456489a69c4b17f449f836d0d29375e28e9096994f14744e890968fcf0ee487387e721412d3e894865a960717f434a4aef8ba618f42f78a53212e40744dc83852669294e2f7863d0fca1f8c3ee87990f223bc4305865d07120c42262c4c5144b3ff487349e386d640924e8c63d11611a5631e851d1e3a3dba30cc373236110c631e832f0c321a542188ac91fa21fbc3599097163e273628f895691631b0c3ee4431969e0cbc34a85d30c7a27344e888b3116217f41b6907d1d1a0cec4f184311545274619786950ba618f42fd89d106da41f24e8c62306761e5c4a349cd865e1a5430c84d50c7a27445698b031fa2147c78e47c58f8a3e6c1e687f109ca1e4483f4619865e18dc4e6861893a314b45648b1e939b0cbc2e986b90bfa0db419785d30c7a41f47469335155a294c4f448998f322bba44ac1ef04c9202619d8aa48f2b1e5429a85371bad1e5676f85391b951a5619786370c332b24595450b8f2a3f92284c2ff0f6113b699c9074896712cc57244d5901213b424d89d109aa1a5431e832f0c6e329c44c8895159a3edc2e585ef1e2e273451287f30fe21fbc27a90030f321e447c8931f0aba142c28483b503de066c04280f10c31329e730880909da274426a86370fde3e442858159267a1a2c355903d1c49274626a832f1012274431b89a693e7) (ReplayFast.packedGroup 6 0x22e496a880894a315442aa83c88ec315442aa8a5107e2031c24387610da24aea57cc5d31f392bde2a8921295df12ec5804ac5958a308c22d8c1a95db2ebc57684cb099a2ea2576cc1909a22eb2574c14722112b4602580fb06512b1622e8461182d1b4e22d86d293cf0ffc4f34aa195422aac4c0851f12f12aae28d852113292a864b1895b0a3a255a54fc0c9252d2a46313862d0096013c2754a8f80c2018c2584a8980924372047c049011d18562a985550c290ca62ab855500720ca2543c45507a92a1603e809e950710e40524a7b931a3052539c22d224d29c606180cf170929a65d280f31735294e3058f770861023e01d85570aaa023c07a802e94a310bc1e44a4796d62dc425e8b60944b2ac41468a78937f26fc5f749db8b8218bc4ed49f9881a27de10184b0844f2f041138bc493df23d490b4983812a260a4f4c63f25b1279e2a9855509ba0f9a4f2c403242d276e96a83308a3316fc2d9851893a716cc3108680938b17b431f91be937f2e6c25e8be8937316cc31081810d11269604a8b2693332f745e28bc3071e2f024c6c5510aa6162a4aac095165923d62df85510b66155420188eb889e0f22474c00b2649237630183e12605236e32c83750d4522fe003902f207122f62048fdc917700b40ec83e4916f101c96448998c3e188c3cb48959dae335c22d8ec6910f0f4c765487b891611d2417ccd108c23b02413cedf1d9e116c66e48118bf63dfa3f3c6010c9e22323eac05f00c613f23e5c3ff081211ca3dec5cd0bde18f43de87cb07060e148df47cb8f7a17342f7863d06224ccc44c87f28f7b173452986768f5700f49434207929e383410347978096013c2774783917a22ec0174207840e253c0b689a9038e262429789708e6b18ac9af43b78cb20a7c3194207929e1cd41ba88371036205c103893d134e05b47c784c306a224a41db89108f0305b40e347358fbe253a394c09512fd1c8e26584cf1acd1c8603e8de28e3710e422e86d28e2f04dc374446b87260e34740446787fa11ac24a84670b8d1c2607990d68deb013c95e46bd9ff60cba358c3670de91a461fe849486a7179c1a98219223e1a2231cc51f209918de25485650b0518561fe83e6865f192c1974609800e19bc2df842b0f0117de337882f0a2d1756314869e8b530764981457789361f0a2b5c5492245146605484508a1b19a433b87e50fba221c68a44f58a92174c3c1901c898b0cdc80244b18aa615442c84489a1ce3ff42af445f84160d041b387ea8863173433b43b785f21ec20fbc1f722750dce00382c9058a07f485d432f8bee3d92194c089005d0c8e3378716863f0d9c9829185261219da10ac007007a00ec163419b9e6e161c200858280db3f3c10a4007865e066c036864109e6001c18f91f11bad0c7e036819b09e6190419786370cb61f543cc8ca7134d0a860ea893e800f0c7c19186231e1a2fc4036819b09e619041978637000e0ca42e9865b0f9e0a84359833b0ced0ca656d91dd1fc9001e036819b09e6001c19786370d221f9c4b942a180da066c2798641065e18dc19491ab0fce0a82194c62308610c8e18f806d000e0dcc31b861f0646294458643238336190403684f3065e196c3e786b3063e001c30f85d30fce19dc19a84891f6a22dc45c8ad521020cec4f289db15490c7e036819b0ad61f8c18f806d065e066c2e98677066a188c27982d30fce117c84688131022420419d890b13b6252218fc32f00da066c27982d308aa001c1b986370c46187c19187230a1a0c7a191c4f309620a8218fc63712aa2bda150cb5b05a62c4a0cdc007098a0a840368373065e187c0cd83b7063e0ca42e9809509aa41242dd85eb064645744dc830f0c7e253218fc19b054201b431b84f504ea0c7a27ac3b70336131400382a100da0dcc197861f0ba6025426a8275209216ec191c5190646299453884f515090c8e0ea894d1582147419143b7800e1754036419b83360ca419790970fca1e6400382a100da0dcc04a92d1210e24f419189a08653001c15086370912421c194893d16b64c3c8379022865318dc1508007210e16a4197871b0651066e2628007054201b41b9832f0c7218dc30f819b0aee025434f908720921a8c2d885eb0b16269c1db85031b0e16a4192905f1372337c135903d04ba42440f18df88b5318fc3218a8e8aef066c00384c5054201b41b98637012a421c8698b4716962f9c543419b80da0dcc04a806d0a3a148400384c505420cbc30f869f210e434c2f5857703360d349a78aed0a1227da0cdc19b127915de31f8643150513164c4832f00da15dc26285f30542188c9a7827514d2457428e908d14f515de31b898a89132bbc036431f9522075456642a1854201b418f832f0ba6001c24483750aee16a44f3820f129d16a62bb82a100da0dcc197800709120dd430f85a909aa16ec4c985198ba614640ac8581144a1f2a2d4c06d06e602540038a59130915de18f85ff054201b41b98095065e174c003848906ea187c54c82750f6a45744dc86b30c7e407419d90851299156e02285a889eb083c4f3431f8912001c1ba82a100da001c1b9861f012a3ed44b8861f06e6001c03684d50bd60254843832f0ba62a6413a87b522ba1acc4dc901d0c7e2ffa150c2a1000e01b41b98637012a0c7a258c60109a90a86003848906ea01b41b9832f0c6e)) (q (ReplayFast.packedGroup 6 0xd044224aed8826147c83a4a8980864152543c9bf268d29ee09f8d12948f19448a8487990f2075444b488f911e18d444b487390e618d443c4a3b8ba6176c41d4987a0d21982191c659000e0a5419146f386ce261a31ac6350de527de1ad89bf800e0a5481749878a3a0cec38fcf6f0e3e19e2370c80f0a5e2012310c8050a5a204a28bc0db07fa11b424a4227a3461b8411a421b830a061c12680b0811f194c7da4055901218b4317808f00aa2e8c0be8173020a291c5bf8bb100aa031c0628bab13ee2e9202ac08f101202fc02a817d044e145c5e480c71702086c5e845f7945614745144517811e0154404822702fa29ea113c08f00aa05dc404817d0c5e17040c183310b6618843448bcd01662f0406280d317022f245238111044e12e45e5853517a5089e5e285c10b66145c1288bbf044e26cc4f5833f1391145e90d8bd080ab023c404805500ae02cc28b817317322f3407584bf02161b643a885f7178203140698b8117922b445e38bcf22ca0e842688a868bef20244df8a888a2f023c404862d0c5e041452385171702031c0628aed1791145e316862f020a17dc04789b90a2e031c29b8b008a2f18bc2e08181066218b42df8517148e15442ab8b7d130e44945c285372465261e0598a47171e12fc0c08b87137200e431785570aaa18847928a3b170517de0478039016616fc31685c10c5e15442ab85550c4217dc89289bf15ee041457e818113723c9428b8331130e2e345be8b8f170e2e0c25e8a3b855e213c50e8a3b148200bc1a0851f014e02a44eb4987811e17dc4df8af715fa26e40638b0113ee261c6154b018c5a16fc28b80b3076616cc2248aa11841261e90f861513ee2e8460e80eb130d2bf6404805501662f2c5cc8b81097a03ac063810b17921b6490f86150dca49945e34af7901205cc544cb81018e29ec5e449bf811e02fc316862f148e41ac08245f7901217dc5e08bcb1732031406980eb17022f245688bc7130f133c4df45f7811e18b43178173020a291c4c38a89171a133c2fb4a898992031c0628bed17de18542678bea8bef2e145c485f72465261e02b8987018a2df407589bf1719291e01c85570aaa2a224dfc057016612f490c498781660ecc5f78b9b137e23d60759218811f023c065880911ea261c29b8aec930f03344048bc90a72309a47ac6270c5a13a404780cb130e23d457b8a4717de27dc6154af781660ecc577c5bf0b661142523c0cb1012291c576cbc114f727dc5e84a47816614ec5768a47186523d64c3808f0182033405983b30b7216fc2d9844d17562e2c60f8c2308e623d2523c43b09722b7247ac057017e23d48298bba930f023c06685530aaa18549548c24811f023c5b6880916ce261c29c8b7a930f189c31685530aaa13a49548b7691eb1334059855101de1dc44c383b912b117de90f8614811f2d8c0478b7509a22d8407580b3074220245b383b314a211645b78537148e45a2047cb6314f602cc1d08b630bee2dbc0638b5f011e2d940778b7508b229422fbc5f716be03145778b688bef20245b383cd0c4e18b43178621011e2d945ba84ef0bee02cc5b985370a062dc425c8b169013032447a880924622bbe4fb8b7694f713445ba4809817e29ec91c88088437080c01c86270c5a154c2aa821b25523ca40a884e894a3015402b8a5094f723d44fb80c314f62e4a568c46d158b154c2aa92ce94f7021c05f80b693ef102c4fb4a5194a2046a538c3a107a92946375875307a923d60678bf3019e29c447a80d117da29440248039010e3e040748055016629ec25f8b9b1e9a2edc562845508da2fe45f5850309a2434408d4ac591ea29c405f8bfa94f7033c53888f501a22fb4528811701660ecc313862d0b6645947868fc308da25e48aa895717f22fac277851f214a134458d4a518c4e18b43178621174a2b445db85f717f229445f98a698a0625e2528c0490072021c7c08a69016612fc5f948e99fda1b6c47480a0943703b492649ef87e23ef2059ca7b263602ca4f2c5510aae2f648928bd6936308147e043298976486492c80e906522ef2059ca7b13ca02ca47ac0cf01922da2475c4cf05bd21ee612843916ed02ce99f80b290130344923421b8b7216fc10d461b98562f8c60e40b394f602cc2dc85bf0aa2485c909840311ea086e23991648167202410d80b314f62e3c30d8a5116fa189c316853b0a722e2c57b8b8d10f62e442728aef1711186e4f2861a901329ec4f2931b0a7d086e059821a8ec3081479c459188da3d2a10dca7b0ec216e42df8551043616423b0c9e514f516465ca916513dd02ce53d8553016611547a5921708062b12059c0b314f615442aa92ab15ee3072059ca7b0166164230dc17d0c35164674189e5184911de0988b588393140c26886e8816716445e6859114f616fc1e685b9016611fc23b861b0b7e170431785510aae18840b989b9030205f41988c0f173e2944841915b0aa2155c0e488eb17a916461e6847f07e229ec3b085910c3605cc404921691d70abc50d8a39068226c2404c4071779186e2df85510b6615544754591976616440638b6700fa10e430d45918b7e16e4059847f08ee00fc2d9862102f61a244b98ad1174605dc5cc85bf0b7202cc23f8477018e155c2aa8591109a202428e851f05c21b7424345918aa2154c03180610b222f42404c17b178a) (ReplayFast.packedGroup 6 0x6442648d180323c7a466c0192075232600c91ac9187006488948bf8032438a457c0191f0522a600c90369147006481843af80320eba44ec0191fd51eee00c87ba912f0064776489380323e82447c0191f190f6e00c83da911700647c0402f803200ba03cc01900f1220e09b88ea910331741148de890fb025c21648798032276c4314877957a4c5a42fc54910bd21d630081dc90e701dc2229275037a0f2a149c035052520b6023882c8aef199c2bb486f819223a22d5c0c90b551ee614b88be89eb198c27a47358c621cd22adc0350ab5135634584d48aaf191c3dc43b78aae0eda436c68b176921a60038f26906304c4418486787de29c2034c29700d10ec625283b090c7001c84e4861800e46ba42cc00723890b0e00382c28593001c16442c5800e0b1231dc0070c752156003906c85270a2c1494853a42e3cb2424c655167d21160038f068467199c11947bf86ae1efa41acd75106902b61ab80ac8e170dac38548418b7e4c4241ec3a522f120ee00c840d04063faa418c0eb021120b606889ee905704c407584d107aa48aa40fd0fb102f0cec1a389028b3f1acc399828b2352167c18e431f8c8e0c7a3fec18500ba006c1ae80b08ff312fc0758131233113ae30f862309d51d7e2ef84408eb30d3c65f4753828204fc32f472b9ab6116c6af4715809e01246e58c9508b63712379c90f120a0f4c48446d78916413c23a80d5230d1ae607d91eb20d5089e0cb8226858f001c163400987ee12e40044635803222ba262c4d1252d10860618a1a87ab1b5c3a980b5001a0f521dec3a107de0ef215ac75f08c50a6e2978984842b08b436741d381924a72035c3f51d5501a6003834b0585019e0338dc1071236aa033c39505690196003829b059100fe09b811a807b006479190828077009c21088a923a500e62d885bd04ad006600c803900ce00ec58688308033019c58680650032019c01e803f0b92463c51d406580320d9419d820f00ce19dc3f187dd0f223c6c18e82870c2e4d5410a403b80760d94032403b803200e401d889280cb019c1368019068e176c03281d30cee21dc3f482950e8a44cc10a4065803200ee2f991f480732c04033401980ce001c01d803d202200e444b801910f2233200cc36500ce0a5410a82f7007226fc19a800700ca210413688f70be60064262917f072d01960338039007e42d447b801984ea00e400c806500d201ac2ca82831c8a0254466461999be3aa41318df880cf205c13a8039103e1ff403280690506006403383150c320c047058095119118663fe87152301182e329837524e1107e70c8c59045a37820ccc5cb0331044e0e8832e8073006401c86a9012a234201cc9af200e01a4033833d062a18d401c885310760c041368e0a807326bc803833d0c6a01a40358039105609b42ca8e44807326bc803806900ce0cf418a8039060220f413a8e0a807300f480b401982260064305841f0071182e00c806500d20a0c089803d1f0e20f4788860b10a9006603280690506044c31a8019007a2b2430c888f1f0e20ec788860b10a5186656481130c6a00648da843d10e627dc429460b869e2a1a01cc63d007600e4449885506e20a2c2268f61066a1fbc3998fd902b2062a089c01911ee09d439580190c16044c420863d003223dc2fe8ac91e223f4447688590fe6001c3cc84c48227006403380690eb2044c44b834b10b20c541808e0a8c1701940348282898b296c2e4860a889b0a2c802441f86b62a1a1a4c28b0c7a1312089c63d066a0064802828b06ae216200cc0190de617bc1a48039007e044c229434980320d2430c87f886931ae437985cd06922c3c20f8b111061107e00c86f30b9a2114416888310920cd4226841f0836222c5848880889b1bcc00c8849066a10c43f287990b9a17a401c803f089a11fc52e48498bd200e401e803f1091211600c85e90d722c3c37985cd007200f401f884520420cd4424c9df08a120b619f902086931ae437985cd0bde09bc5878f7906911ae641686f30b9a212435c886090932124379482d80321bcc30c8863105a212613a884890c71bcc13785cd0bde3de4840484980321bcc2e685ef007200fc7d287f30f324d9c306461980ca00e401e80690bd20864141825280330db437985cd0bde006442486190c7a0c4483e87ef066a1acc4df86391626230a30cc6191093006437985cd0bde18f4188907d0fde0cd443e88488c33219c37940198de6006430c886310cf3d4c87346198c321bcc2f7803b0072470484c83350a42147443388a280331864379803b007222744348019238221bc19a886782da062a00cc6f30b9a17bc00c851f1f262bb47cf91b110ce21b47ea887490df1bcc2f7886f1186148484c487d8de61acc8c046198de621f458f901f0c32218258fc6f30b9a1ae243ec6f30b9a1ae443e86f31c52220a587c6f30b9a17bc4df8335161d21f637985cd10fa0dc489e90f9066a21264df884896331acc2184b13866a019401d803900d2062c141816d0eb226b2588cfe720412c3e1b6863d20f92c361ab8a8686830d043f546f38de62322584c52d18a523863ee8ef1114f18f47b046f393a217f4032803f00d218f487388a70506420441e93491f5a23843798892960f0a242cc4b01800e404a57ec5ef0c152bde2f78f8488ef010c23b49fd93fa38aa1a4c3490cee))))) (q (q (q (ReplayFast.packedGroup 6 0xe89f8c5316da33d46d48bdd006604ec5b386bb17ae1afc0058fed05561b5404f8003187605ec6474003801649dc001845d1b8906860d081e2976f06141218186975f2ebc5db4c53808e01140208c9c983f009460f4c3f9a7a10e461f4c43881a3eea619c033006e00c46214bc3978630ca627c06b1d7e0fbc7574bd587160e4473f4b89808e2e225dfcbd519c204d46774bab977e0e341ca8e5a92db2eac4b64c4b87ce2782624c89308e530fe268927883df04340f74c3d826604fc6a84c098aa6162c5e8496d98120fa46678edd1d7e11844b64bc3819e2f0a619cbc301a6032c625442d885a309e01391d4984711d41ff8c0898430e1c6fd406b87e201aa60fc02902dd306e3ca8dc91b4235ac60cc5030602248a60bcd831dba3b64281853297d3010c5f44bf1872a2fc47364c159aee36a25f7cbef1c920e4c7014bab92da12045d54c0b9ad232346ca916f1b2d2df67988f3b16f92e066c98b811b413026302847908ea108c1f34bff81a2064437d86fd0d7e20b40354beb80862faa5fac4611cc92eae4af82d312b125b64b9896f123a27a44b64b99819e034471a42e1819e2eaa0f6c1ed175509e65cc82791755089e193890502dd023650d82e1044e033c0c886f90db61c0c0468ce525ea338a046c08d170a34e41568d34844f34dc6a28ce71a7e089c6a042e197ea033c0c886f90db60b841ca8ced1a2e13146884bf597ea33ac6838d011a0603442624bf585c203ac36c924d0dca03443e38e2d09a238ca5ddcbbb072a0e346cf4bb383221be436d82e1058e2ebe1ca838d1a19286e09c8bb28c232ebc50d861097332fd46e641ed81a62e62086c1ed03e204346f24bfb872a39b20f7c10d03dd2fe602380431ab92fd65be83f11b8d04360f2810d16d907be0f78dde97e32fc468c4b7f96fe38225f8cda901a24a2c6a84bef87220e547074bed9aee0e4470b43e387560f8a5f5c047008a350a5f4c045008232025f1c04d03ea01e25eec47f1e620fc49088dc697b703340608cd097af00cc9174a7b96c629ea5d6c0d117592f5609d8139026234ea542cc6d150a33425e9d241013e01f466042c799f20e4467d40d98092036205fc0bf058e012403c4bcf802a02c25e5cd9b1c320e447054bc9811e446a5e3cee107e23b425e2c1fb04020b023edc8590fb52f0e5e180c901a231525e1cc49019a364a5d4cba9191a030462442c7858e2f0c06680c718752f0e62580c119250b1e06480d1018630fa0d8c1b1058d2ede5db8cf89783140c2914bbf9c120e2c7104bbb9a8a0e2c6a34bb7871633f25dac43925252ece09f813319d12ebe6758d051a0631dc8b78d06975b030c6684baba28a44fc6524b8388062e0a5d4c0c9018630f2308cd6919d635cc69b913f2515183e0c9819500f1165e30885970c1d2e967058d9b0716388a5d1ce311a1235249418e42970703845c148dd91ba06125cfd14920392e6e135903507260e3c6d54b99818a324a5cac5930fce01e25c8c04f07f601e25c7c0ef24492e3633681290d3246825c5c22901492e260208c82970f03140658c3a823b03ac08e4b858272343c08748838086220a5c1c01522ed2e061c78dae96ff0e4c7274b7d99ea11dc69e42b38f8e1b9c15986f1067e03e25bdc08102bd2dd621a926896e7369c6cb838f1b652dc61208e5e96df01140208c8a96db2db45b781e91be12dbe7048b6d83d607c46f6414985b605225b5c74f07791bd60a586f48e6b0a9439a4987868a0c044c38676905711844154b6987e211644154b6782761b023a5c4610e952cbe5978b6718e610d46334b67886e10e475b4a93944e2a4c98a8ad8965f3ac4636843b1db52206413845d08b2332220fc41f189e2202269c4a109a62cba5b2c5410a7a054c0728634940315442f185c68683082c1a047658b8a16f45004019809200623a5c0c11055000621a83f5019a121c3b287630e963fb4000927c96c704f40a0814319dd1dd60a08774863f0a2c19b831e96c3001c85740d981b201e25afc04d03f201e2247c4d905e11236247848d00f12d6e2da85b10092013c23e479ba1e61e6c7824b59800e0a5c1a79070912f05b444b83328d1f0d9c33c87dd0bfa083c3474b4d86ea20a25a4c4130a1d15e62fc857896871e3c3c8855d0cba069417b82c2886717bc105827706ce0ce47ed8b1122c21ecc2194b3f86ce3dbc784910c96770ea41e34b33840207f412747318062032c7de459f867e167a276c4130bde1cc427687f2966303bc0af4b1f809a06744824b15852a0b0a589c1fb05852c4610585ef04ee426c62b4b0f8b621a7a286c3650a192c363458b09812a251a580c4130c72147c8fb4aed8d161aa455ec09513012a1e4ff891894a71734529450d867614324efc10705ee0b12464c4a51191237604580b083b343fc46e81f903b20f8432b8603111a277c2729245024a052c449801908f929c61a5933d04320a5c84985e303822f6a52dc667162928ee0708494898f131c29f430b83fa0c2a38fc33b06ce1c7a43cc34d10f127de1b58f9a93df03dc9b440038016000c063922c917b48f415787070dbe20c200cc0191179182600c86088deb006437a49df803235c2134c01904d1276e00c8bf487bf00641ef49bf803239da487c0191e45241600c934a91ef00647f148ed8032482a475c01925e523a600c92dc909b) (q (ReplayFast.packedGroup 6 0x1aa086d027021a2d4c5208a7716362c8443b410d930e283420b8a1c813f1a2c354809500e213c417b8c73157e027c5578b2515ca0664582409f9c221982035c539020a02340388f63175630546cc4003820a023433682e51eb201ac04f869b02de4594001409f811a459404f406b8bc623cc5df92a1047615ba001cc5700d614e403885e3030e14d45c086990d160254082822104a23ccc5bf800280d7315c04685510cda1a6c03885350a722e043458095020a1f540db879d03ba241411e903300d639c46298b6d170244fc50d8279256600cc163409f820a0b947ac85e30d16025429c8535011a01c48c6810d18ae16f47b1809f04a244fc0ce8b6d030e49cc50d827917662eea1d3c1570afe0de606a8474844f022433685650f3a06dc08183af044e18ca124c6410c8618fc53e416fa5fe08dc709823d1401043633686a70c3e0434029412b8cda2664081906b08f2308c2da917d11262fdc84882ca821b29ac11e9114811b01c429c8535011a05442bf84fd081a04349398c3f0256311c5bf412b82a203d408a8c470f7d043629c8188811b01c429c818c80e31a2c03885550aa616fc4dd8593011a14d44f0817b22ca302a046c071011a05e429a8539020a450c5e88b77185e21ec5de872d180d023603885530aaa26ec0598535174230d45bb8c2f184a307422c800080e301c40bc817b0faa01c429a84f1011a114c2028c4708a62f7420e83c70bd2464c354866d0d16094c2b481b7111e040c329835102010236623808c820302544c08933082e251a046c6a900e202342c9918d020a43f420683250202493c2f186010c9e1f5429a83350cda1a2c393810d0daa42cc31185111dea11e4095410d8aca31540db884d1081040639383c2811b311c08283571eb20d44038924f0d5214e429a8bc3011a04040b78c330e4e384c31d837924e6286c121810d04910de630088f3251a093683584788493092430287cb189509269398c5720a6313c959823980862e220b7c07124e604040468357020a1f5492785390a6a19b4124823918aa0674300860520d6315c0b78be918662f0c50d824316da0932080c3570faa493c2da85c5020205be91488cc820301c429c85351786023436a92730b8a16d43ea866d0486040483d88f317ee0f8c2388bed01d22ed434580952499040629a853917860234038835706a230cc36a92730486286c0828101084a2c7c62b8b6d189e2fac9594101812e10b40b7810100524a9c30f92711f720dda126cbff17f638d2121ccf51ba22df425f8dc2847b101470d410580ee31da046c071080a42241e18e1b0a220d44613407180e202bc046840d09fa01cc87e8593231a01c411e866d049a18042e3814b02a21f9c12386a9066a1a2c1a88e1b2166188c3128513020a2fbc461812b812a25e44b3897713020de44ab408d80e202bc038824d047a091c12186a90a7214d4336835703060234535863b074e1a5c34c864f0ca6171c639810d025601d40a58bab078104ae67b84fd0afe01dc1f683e9025600a40ef857d173218449598139175d184602380451bed15f667a8dd11b7636a46e18d6d1b8e04ec5ba43e999ee15f21d3c08d14d633dc354863b0a7214d433684f1074e1a6c5c685c70d7e01d40978157021a0f041f488f307c611c4170868b10da2fc430843e98d521a2c5cc81910dee1bf43c483e908aa108c60b83e700d620b437f8eab086a3b221f4d16512d90f0629c85350d160f0447983e308e230ea1e0c3c1187611c41f446bf99ee14e429a84fd0afe0fb4914810d0afb286c1e08b9903221bec5fc86be8783286c67a8dcd1ba215f46e143a78a7214d43459271231a459461d83a702ae2eaa1d3c4fd2452306a046c535044219b43458559232e15bc311840525420f0c28984fd005a0e9c0398157029628044f0887522ca2db45ea8095011901c635485390a6a27bc1e08071081a31f21e0c63b0bc6464c22983c10ad213f41298151176d01c635489ef0c76178c3118513000e187c29c85350cda06140a88f4f022a13f42bf802300e201dc1f6840520f648a42b78239047e2f0c638869b0b8e40cc23a8c3f187a064437d8c6524aa2db45f586be98cb00dc0188c6498e31a2c93880b917562f524f7c5390a6a27bc327859318e2114c2028c7d9f5e13f22c9c40d0b2631de03984fc98e327bc3298c730c52144c34c86a90a7214d41108357030a05447a7857f187e30f463b8aa1244631c263bcd81071635ea4f7c5390cda27ba639c15722064a3a4f7c35713de0612623ce41221613f2393c429184d07be3938835071a395a0cec19d10e904360f7810d1c110b1e16383950726342a06cc20301b12fbe254837697db092411c819d11852e065f78b8096ff2fb45bf4bb5988e34c46968c7d176a34a2626c5b5218d30fe6ea8c4d1b9a374461f8dc698cf16c48a74bbfa0f60f8a50dca1b177d315e1ff83e898ab08e485c4b8d82962e3261dcd6d1b9a374464b916f1ba9306e2c58baa98172e4c61a8bbd185e45bc612457d886a371c9348d6c87c719b45fb88f307c615f25eec5e9089d2f5629c8535183609d46054a35946a0e241ca8dbe946b387c1c58d968cb7172c8ef865a802f28b42408a34802b005c00a816e85df0dd4177479d84964b0a36ac5b50f39078e7038d6f194245bc702409f9b762f5472a83871c91) (ReplayFast.packedGroup 6 0x7762d7855c82df05bc76b8c6f086e3ad20cfca351c0e39641c68da6833b3dc47ba8afc82df05bc631843518d505be21c843b1d5904160f9819f05d9040606880c3199903162e585d1121902c606d906a8113060c086402595a62b5428e8ada8007000c0128151240600940be8089004a05440b74089800600940a89203004a000c843859302e205fc0448101013b144c28a8629207d022634286870c3e2c3a043c24d1d750096043814b25f2000c2a180870096009400190c31ce22d3441482db0056008c0c08053011e000c8438c5722ca076c4a2843d1239021e0628003013a417404e80031f6a18a4786861f004a02c406f80c5210e150c990808702f602243418100810f000c04e80c5010e150a04ec025016202740ee40b1818a000c0ce905d004a03140ce81e100063ed43148f0d0c3e021c0bd86850006421c2c98100810f000c7da86270c0a009406281050cda02c4043821b1de902c60018fb50c56031420486530c0a4a140128105210e3a5c058906506ed06760018025018a421c2788c5703ba078423f8445085e09d40ce8d0883c3000c2a141dd80060094062810503ba102424a41dd800603142a1419d9c7e27f471887f91a91031601280dd018a4624012800302aa0604062819d1f6a023c31582c9061906760018155210e315c27e840504ea0672062cc470189076e440882f104d031600180c5210e0b820cec0d517450316012815502e614dc00190870b2600948b28003210e315c6998ee9018a12fc27e84051d7103166998d8701da2e8c06281f11cf903160198239178e076c062819d090a1b02062cbc719a23b046b08edf1c6e0314415419d9102016c069c0c701a632b2082c0e10a850096082814b004a05be97c81ec820b311c1c58003210e00942c987d5020a06140c685430916124c829920906f205bc0ce85b10b761c9c496416f86f205bc1df85e1240604bc90485430916124c829842f210e06740f0869d06ee077414f8c1f05e2296458f8f0283bb066484381dd1f72089c134819100f61be47f680a1061d0786843882903c22eac113419da10e2d3419281e100ce388c0ce8226871700940aa853703d90b8630285371846035c05b8027084e271a046c40913f5009604680031f6a194c9428025031a0b840c2408d811a1024927849486f31a7c352865305c30c941bb42518ede25ba046c0030a8600966238155249e13f40019087020a14dc336808d004a181461187cb0b6a3bd2012c0030a6e421c2c98d3302aa493c27e84050afe04141288ed301722f246c3802521864a3c07681dd17d62db47748d3306f212fc75c4251800614dc843859302aa13f4202857f04a2062c93982e084a314dc00190870b2634cc082808d02aa13f4202857f02ea361c07682e123f2447407f8b4d10520b6c42c8251165e2204513830115250b867748d3318ea0b8444080011d710de663a8d33178e0de41c4c0cb019a38da1bcc47716ce354a174c2e90d450c3e13a8c5885930b1483382c885d31a94315910485c32f1c6b08c6d1a563b0476f874b19a106660cc8ba884f314dc8c34251965e39bc6958edb1d823ac409d9266849b1184665424b91d20b22121c0c30192310211dd3190959089e6cd8c9904ba362a0f6d2a508a5076e098813b1aa506761c58e0a8333033c5c3416f8b6246e20abc2e103d904ae0ed904104a504365cd8bca82032a8477440d59c7e342425f8e2a813f3efc0af408d8aa6154490e8c38800714d4927800302a20234302866d0afe11d423985b50b7e3bd2001c535249e1aa406a808d000614e4080906b0c0a19b417484791a3e308c2da85bf0c9e228c04f88fa8203493c06a906b011a000c92780d50a72308c8c6832520d6347c45140d58a6a0234302866d01aa000c29c84b70006493c04685390219035650180d502010436302866d08f216d42df88dc8203114c8c9841b080a214c1d28472813f001c1af408d8d52000c345809512ce241c4c085f123e9022604480b0811721bc95840718b6616fc224406b8712363a001c08d015e000a029c8e90589000e0468535000605442bf83790006054427e907b080a103404681770d5214e429a810500e21a2c0299165187602540358c73157e25ec4a3830f130101ae0a884fd081a14e40828f6316fd014e0bb86a90d1613c42f182e500a615bc7ac8f4f0c3e18940db90651f720402001c5390a6a04143ea924f011a01c4001860500d610342c990fd0962193c8c68187044e3d8c8be824c80d7023429a8003074e181434580950d5214e43ea924f00e213c4035863b0fa6022c34c8c470256061a045c6050d160254354918d24e23f5c2c6862b213e0b14086406b8c0a04143ea924f0cda15442f1816f01162e04035847908ea308c89f823d07b6108c37a8b7d036e00bc16380e9249901ae0c3924f20d5000e34580950d5214e429a81050faa023403884f100061034951859321fa12c43278601231a061c113815905823d8c5c0917d09663db42e689870b022872001c68b012a1aa429c81050faa0234038866d000618ec035869b0d32027c0ab8c731eb244d416a857f09fa2afc16c82a717d60b241f68f631572092c0c3890511f601545ec8ba1181204e45eb409f811a01ac8b286a9000618ec53585390a6a04140388f6313322e045bf8b8d227e090a035c003013e))) (q (q (ReplayFast.packedGroup 6 0xfb228cc0fb20ee47a409445118c7e0c1432e450f931614ac4ca44d3a36a29b221fc63f087d12ce1b3894888fb0254595444f94ea1094556443f8bda15d2215c68b0e51108e2dd842b11d6160a20ece7f08ba32da1fac1b303450f7618086be879b14ac22743bb8bfa1af210dc53504350eae35489548683026c28741f1894607c2020c5f300810ca619c8b1084d310fc259421b881209a20f8c3ab043502ce0c78b7e80e314a426940558bb60d02020c3651ead00960f8802500821f9c02a80b3131a30ac25c807116ee10ec4ab40718fce02cc4c68c2b09720fdc02a8025137205f45d08071065210d42648c250c2a20aa038c0550c4e18b431785510aa62b8456f8ae50c7e27a4514884510f20bdc54a83dd0cb9015601280b3076601c429d8af2808314e457940258c4e18b4012804100a907c62dc804f0b7e012423e862d0c4e1e5c547804b17622e4c60e88b5186901560f88a8f009e013402580b30766186c57789e5083a0154059803718562ec44138c1c83e32a3c61740418f2e1f52012c5510aa600944e9858b008214d43f380b317a230ac40483f7097207c41dd861483e302cc61583f7101230d460e84cb0ee9010601290a50a7e1f9c2a985510b1602cc1d980710b7216fc5e88c250082115423989e707e9010627885530aaa07c405984350aa615442c58c35183a116456c8ad70e1e2752012c025008214d457940258082154c2aa83cd131a00941ff89e707ca2f4422a83f581660ecc8048c25176210d46da4025931a0f342df85b908e618b428880b3076601c46128c1d186a10d422c8024879b01045e68c2f0aa2154c4fc840d17e6163c1ca8c04877713243ba40418166189c31685510aa6162c3e587e707760f3430a8ac515a213242748145091a2f4461581e510120fdc25c814100810f363f387cb01660ecc2df85510b6615541e6892d084614640bb8183111604442e043cd8aa615442c580b3185612e441543bb8fce154c2a8858b01660ecc03883bb079a2f446158c25097210d45728adf15c22b8c2e9863f0bda15d43d18f690d661edc33b83930ead0eee05987e70aa615442c58bd11856309460e83bb0972050421a83a109921dda1ddc0b307664024038855317a230ac6128c1d101212e421a83a115c22b741dd83d30e921d8c1fa47cb8aa615442c580b30f961f9c5e887f518562e8429f8c35105e307441583a1099610bc3bb482f81660fdc40486150992498a415cc350b7e18b42888c2b0c4e139460e84cb15ba2c5c28f8b1a8fcf154c2a8858b185d186e025804f151e2a4430d87e6808302cc01b8c2b1726010416f4829897a0b7a413c4b911051fd605984b9097e2e723f3c0b30aa2228446083b911ad17062e0862f066202cc7a787d1181a2ee45d38c11181e0fdc25c8b8e8fa70aec2d047d1935a455c51147cba476490a3d2c1ff05851d3e3d2893088f746743a7847a8f7f09d44e547a5a36a25d23cec5fb12dd1d2e18082ff122d1cd648a91b512011cb64b291b5125d1c9e49e91b51351197e31e91590cbd098e12d8e231bde098c656472189ce013c45746ff8c3e188c27446d586021b5220dc41b0d4d136e26d900e810f1bfc043441b883614b49b246ff88b2117466143a7874e1bfc76a43f5890e0e9e1fc83f482770e9c5b1813a858f00cc01b82c719e104ee6d1813b027e33ca1fac3f51d651bfe1fb8eae8df74bfc37d46fd84323e1c37dcb4f03451bd604a8a428d83429436046d585fe2832360c2190bce319c62685c68d7f0bfc507460d86da18347798f6083bb172c0ee444f8942113a1d6c3ad07d5078e0f18e028d7b0db47b08f510f491a9e18082ff14211a5e1048a5a8d0b05645804683891a3122330c5f1133d18461b485f920c10cbe1e9832e8c1b0db47e24609a49e14fa2d7c7f51021103e8e4860d0136103c4784593a2162342197c32f0b1b098c87441d183a21af22c0c3ab10f915f67458d55099a3a422b4c2f905120da471e438396e60e0c72683951c29143e12180c1193113560fe81c2886710cc260c33b068a246225bc403211112ce2018e1a896301fc0408c40895b101c5af4493852a0b12013d175004e4ada1c1c3930722381a035c3831b5a01ac6ce446b88d638641c38e22890b07b48ff914088f312845a443c987960f2403b925a88ef3b8c6b284cf1d95117e00391c286e30dc44a8444f8bde3c64287444987220e1c7d5865e886f27ac19c8aae8867254419b892a870b176c22f438388660e141c18d8c8867367c1c78d90885b10543be9214884f030c6ee9140884b46d40ea8b2c83630a640d841ef906a07bc6d2442381660ecc0578aee883b02cc1f78c1c88370bfc1808a0a882f19241b58b0687db224c23c43e986e2253a1f1c94f24da24a21edc6790fba1dec77887d08783172c8df425f889e1074260425b9bea096c12f8c9e82371bdc37c86e51fda45ac08d40a981de488201dc0a90075093609c824c877f0d5c6f543b183b221221d7c0cd15050e9e09c8a7a8197032c5c5438b8cce27721bcc5d3173d0c3e14e873485df173c219429b8a5a0a6a176c65109a90476098811c85c3194c17742c988460ec2134d047092909360648720847317a44ed4227a1124a84277421b809e136c30441f399b23b9c22e8eda80cf019c5d241f187fe0f920f6c081166107860e390290a29) (ReplayFast.packedGroup 6 0x26c02b80c10eae32b426480271c86132c718409b9c8a102c71f809b000235240c88d9b028e039447b80d516be390c0ff8d791bde140c6f08bc1246a14941569253087608b41bc40d58816051c07288f716be07fc6f78de1055a449c0ba841e80f713c429e4011873e0f0c715400180f603546848e3f000235e407780111c6e390c281823502fa316206ace3f000235e40088e371c860354718845909a24b0489887c681ab38fc0008d7901de004471b81d3097638e47218503046a31640aa810701aa4a84217857f09921f1c37387850a4e0acc0c08e1883a738fc09880011af203bc08586e30f0e004471b8e4322d22f04268842f086a0972000c00102e23422000ce3f002238dc0008cad04d204c407581d2800309a40088e3702e63b4c62c845502e20e24684813101d6000471883f11c7e10e424386dd021500060b98ed308e2000471583fb0022112c9504269a40e05c46848e43002238dc65680d316d238c40008e2b02e2342471f84bb1c72101400883a504d2132479a928c84d305c46848e3f195a004471b87c70dce3fb4963814c800305c468480111c6e09a40b98c59000238fa134c4551da632b422e8e4283a7053403ed10f258d004629b8e431c7238fc09b84cd00fa38ac25c83f7171e35e43b880110eee10ec0a6c17318b101f672185371c72133471f807d0d7a342203ec07d01ca05345c881d30b22484c2c48e4483a7390c29b8e39099a04dc71f8cad02e235e428184ae80fb390c29b8e391c7e38c41f9807d1a1205c472185371c7238fc08b84e7099a35e428182690a2a261203ec4cd03a501ee6cd8e430a82150c03e807a813f1eac20f407d80fa02c465640898112391203ec1331c7e030c86a86f70df21b447f6809f18b201f4962929124fa10bc230825d9c564a84718409f8266435437b86e5018605dc684928b0f8e035426892e11c6101ee6bc80ef1b3638fc721850300f631642d5807f013d01ee71f8d791c86140c6cd807b04ba4814245899300060a6a12ecd9b1af238fc72184090a0628ec22a825d098a1214718846d195909760778133018632b428b8e3109a207240068a5080f7390c09984c901524afc37486ed195a01ec39d853108aa4b9211ac38900fe028621c9167014108a671f84c91c7212e471581451a92390c2a0853d09ce05c49708d7918b2140c03f8716828b3d3c19e8007028a03cc0258bfd0a8214f40b890b702fa05fc2018f41052a38648e7845f117e207c22188c8837f0f1c0df8b1483a712ec47a40d988be3d3a044c42f0406081470581ff1bc207e46f7818f01b238ac21d8c59021a1c1c36f80891a120354975410da2aa08840cb81d32346342206cc42f00ee043406c85590795074e8aa8183044238641549126821b080c1028e0b03fe378403780770e0e1b7c1e5856303560434684823520d635e2086c20317fa08140398077031e2d5495290890056132408a810d030605e415c8c591af2154c54f84df1a9106ae0c7854081b3080c1028e0b03fe37840fc8def032e0794039806f031e06ac0d68221054e0ab48aa8d0918b2097411484ad080e026c02480d91362107c6cd8def1c1605e409f8d791e9e04546a4802b01d20b3c1e19195085e1b1c0e9425d9b121f6c6f0825d193601244d883951bcd09763ed8de1095a09746ed47db840616847e047cb97b62a145ed8bd28f831f046598e6b08b639a23e0c7c1195e116465847c188ba2fd2316c62d1a991cae3958c848f2f0d441528fad0f2e300c3d0d10b02291e5e0ca835104321e848758fac854b0a940b2906484cf099c50b47758a422312369cd25188a349c3698c7a8eaf12ec27b450b92fe266c4d0850b12c1123e22f8295091d1d4e64f82cf190d175630285d51e190e660018540860f1d4c18383988e9303ac25f810a8e1f012c7fa46c5a0ca3bf477f458d8c961632334cf1b1de20cec2968eea8bdb17b45294337866e2584334936115922b7a334c95912c20db427987c48b832b24486433792c22564323836d1ee21fc43c887f30f32170419b8af706b21e7c4eb433786da256419b8a2f0c8e3dc43f887910f3e28a219bc959066e191c22645c186da17043e28a9c8b370c443f887910c7a22b205ec63d1e89024e84a8093017916361e9854b0cd2128420a87c124f61b143ae858d0b350bae175918a84b7096c71146bf8d0a26a22c7c65722e10f562c7830c818f031c22d83d48d7b04dc07587c7097645b2316c4cf099a39a230dc5d90c3618b45388a2a8d6b14ac4904685931214ac4c945bf8bb2174c578407187a601c214dd2cd0b7e4b3414d852b12d119864b3852912ed19761a2833b141118ce45886788c5f0d14515462d8bb2174c575462786d624da30dc5db0bb227621fecff707fa4b3c7ff8e668b53180c84591e707c216a425388928c2b0d3400382970b5e22fc24b86848aab09d44de4093812615522e3c2ff14c1170654a84f3152d0a864a882a1130116fe14d896a8b73036c82944db81860fcc3ba4025804a136a22fc02508bd16ce01287da85af009416b4323804a0c8a233c02508cd16be012886288d300942344103804a040a2c7c0252511053e012814e89c7009427140f7804a03da2bac0251e5d155601285c68aa7009431945518c7e19821ebc3d712e61ad429685ae87af26047d8897287430e841eb43ed8c0a)) (q (ReplayFast.packedGroup 6 0x16840c64031802200c464d8061003e070c1208393000100c6008804b190e04cc0278cc9009a327c02f8061006a079c0188cc1008e168463f88bd006e088436f8b83105a3342023c04d193e00440258c87188208b445e80888063013464f81e70096321c099804f199201441f780311882090c1168f1308763362018c03118fe00442d04031809a327c0258c87009e332402f805d00c2018c45e8221179e10bc0234011809e33240268c9f0096321c02f805d00c2018c0088c7f0062090c0678bad0002016464d88bd04422e0c02b8bce80b3013c664804b190e017c00d806104822dc45c18057885e3304023c7f919b100c6153804b190e004463f88310dbe1d3436686db006604cc0278cc90042014466f80311936011c35d91731982015c2ac80450779015e0268c9f03d2000400f8061038a44941108c4100ae1f2a023c04f199200841f780b880630a9c0258c87002231fc41886df0e0e00cc099804f1992013464f805f00c201440f3819714e606b44168fbd1882156466883ef25ce3302008c2a70096321c0998019196a013c664804d193e008403182bd193600c40088c41045a29cc2ad870507de1b2c660825901490046018804d193e006465a82bd1936079c01a804b190e04cc0278cc9004201440238cd1256a0042023c3f1256500460088cc08063006465a82bd19360a9c0278cc9009a327c0258c8700be017403080630486033c0bb8001191200c45e78221224e1c0437280a909a23372018c05d00c244da00cc04d0096321c3a9809b018e006402c8c7e8033032c62080310136013c664802100c6006464c8341008e0fbc66f8cc1078645cc955842f1936156402d4047813601340258c9f190e04d402380ef072232240bc8cb8803331040258c87026a013c66481711912336400c8cdc819705f40c180cb1931031e00f8061054e031c64d81c301a6091c1208cb9071e0002069c061054e007c0638c9b0386026c026804b0ea6327c0f58c87026a013c66480511882034c63f811d05561bac65c823f00021cc41f78cdf25de3302069c2a70b41032e1c88cb8818f026c0258c87055a0aa463f8cb902fe060c0bc8c9904864a5c64440b9a2e6330204dc04b190e013c66484cf19aa13243ea40898b4231fa02dc04d193e012c643805d00c21d4c02d8c7f0b420a9c92987050d96032c03dc2830001016e1568059986e047202bc1e503d200040738282808f07ac1678a88808b12fc66c4037855e20c2013c1511fde1c240798f4f1e82136422f401980fe0722008c047006e0fbc95940018002352400880271c7204f468480f30286382c0a08d9b003204bc08a919102fa05fc19e82b7049e3d7c70c832d103d009e00880011a922ff40138d9b027e04e47058d0901e6011400880271b3604fc70580011a9204e468480f302923d3c15d846a804f38fc00c8d791c86140c29b8e370022016409780011a92009c264816109ba38c422c853112d61e2c36b874725320e7c5aa8e2a804f006471f8d791c86140c008812f00023524094812d01d203fc289807a803300640138d9a803300640008d4901f600445fe813f027206ac7058d09008b137c26c814e804f004471f8171240e05cc6848cad18b204f471c85371c861c6c71b401980023524008812f15d2480a008c0011a92009c71c80191af2390c0088d9b1c7e150c0588cad21aa1bdc3c486d10ea203ec0a59109233e132471884612522219c2988c591c5613fc722817b088a2a842b086868033009c71c80011a92052c02280111b36390c02d8427195a006406d8e3f0a0605645fe805703c2122c044895a80b738fc0138e39008a390c28181590022366c0008d4917fa115402b8cad0102435423086f71c621bbc8cf80e902bd015e0a580db22ca02e40118e710d923d040c284d901b101162a18011804e38e429b8e371c8600046a4805709ba38c422c83f1008e13e471f804b0022140c6bc8171018e34247698033195a034c022848700b61d8c0f28fed255e4b1c62c4011804e38e40008d4900ae13742648011013635e2063d20708e9026e29b8e371c8638c422c83f1000235240a585310f161e343a380c725320e7c6568e2b01ae414c9378b548023009c71c85371c6e390c0008d4900ae1374718845907e213e4264814b1c7e05640b092c112d61e2c36b87472532004202bc0271c72390c29b80011a92052c71f804b15d235e428180571a1203b48fc812d0052241403dc0011a9203fc71b8e3f17fa08d462c81811c3201ec491800705ae218203dc343068a242c4d7899480af00047f78d48804f00046a480271a123fbc0008d49004e342494f84f10452132403d84f707ee015a03dc0011a9205c41148e3f1af2390c28187730f0a148c0be8c590876015e0a28e2a804f009c27880011a92012c5b28e44804f38fc25d8e0b004e44e46bc929f021e0aac0ba8e18808b10e40a6402789e21504705802718b2391436f8707000235240a380dd00ae01ec20588f716be07940ff8def1bc2011415692532496449c2ac8e2b0442111498040579c16009c62c80011a9238fc25d86e30ef239143c386df0e0e1b6437784f100ae1d5c2648ae91af203b429e80dd000235240a38e3f081623dc5af8e4303fe37bc2818bc11bc210bc0868b7b1959009e71f84bb0dc61de436d86f90f0e1b7c38386cd00f6) (ReplayFast.packedGroup 6 0xf1c08a861f0c4a165460182f10b0a4b6c096838308360b42079c01b01b60174031854102ea1a1c7bd811c81b714d409f4031821e00c441180db01e61474460807b003611fc38784f11166232c31e85fb0a5a17343ca8449264d03ce03d80db01e620342908119102503ce0ac807b11aa05b4370814481b7006c24580db025e03cc29088c11e1e2312079c07b114a04644ac40db91b222ac787925f11cd00c6087815900f6006c06d816d01e6122c08588e711f200c4455410b825e0522079c0db02da13240ac807b0d160a6c411810b01e622e2085c07b1efa1fcc3f787991f22042c86688128217006c23f859d082a297447240db81b6208c264807b0dc2056408540db821e006c24580db104505263ba88a4828b222446f88d88283285436a851d0d4d043e00d804f0096050429b84e70a76043c407414180f60db403d868b0282204c0b6837d009e01240258ea31aae3a5465d84d108c2203c78788048283056403d805f00ba0124030806309fe00540a0833502f205ec19284ab1a423a8c62f8cbb0a5a09320a0c07b00360504407870f09e214d409f863d1d1e208c6e9914d23f9050603d85570bde206a09fc05d02021a045ad821a826f191c7b3401f809e012c00f407b80f6025440641359be60b3c728412f8a3e147444f410180be018c080412d918e20e44658cff10d504765ad8494821f013c025847680f701ec40d410d84ea0002083ce9d08b63a6200dc01b0092013c23a81db1009040644c84fc81b7200c290880c8173208c4068f011025007e3168d4e8037012402784750036007c02f805d00c2018c5ca80db00be0174030801b00c62e54024804f08ea007c080845d01710406024804f08ea006c00f805f00ba01840318b9501721164663401f8d160254459401b803604340808107009e012400f810f0e1e13c4043851d11a614b431e91e51021043e0278049010e1474460401f80360434080801f15fe2032080c10711fa14b4467849b021e0124027804b0a5a1cac20a84c90e1e14e438a881102024a5c3be410d80360434411410f91b2233c02f804f0092018c27e84f319a5043640681071026007c0278049010e148423a810f02190466027804b09464ca427791b50cb22192087c6e12652200a086c04f0092021c290810d240a200a086c15902da042e46f8800820f01240278475100903ce57f88b281b7013c0248ecd19b6116c76e40b9809e012475f8461199d006e024804f08ea017c02e806100c61aa400d84f10a7213f444c90a7050a007c40285fb01b61c5405c838d072a197a05cc04f009202e471740dd86c2067206dc899214e012402784750c42383499487fb103620041778802803f0254469401b8092013c23a805f00ba012c03080630a7e139c00d86e11049006e027804b09ce203c06d8049009e11d400e801b003e00843c18cd309e6232a06dc049009e11d4402804f0092012c0308063010e334c39584cf1d7a120406d8cbf0b2a3b3206dc04f1d7a01246628137030205fc3698c6901d612ec03e407b80ba018413a807a81b317ec1c240d58c9a15e2043c0871129034e55081ee8197032c87f8f9903f21954301888d209e13ec87e848d08e622dc2da83b12082188c2b840cba1fe3e640fc86550c06223488c81d9094e13ec34140c7a1fe3e640fc870f024612342d440b99952116c71940a9966e0b9c2c2840d21fa4bf40ff8f86814b1db450e409b8c82167c3e788ac81130cec1cb806d96321cfa02dc00711d2154a02cc20f0b19015e2f785d104ee082c7ed833906521ecc207404584ee00de13e8000806b01b433b403188260f3200cc0fb216d00460088cb9003232d401887d318fd00c60258c87003232d402f806100620b3408c82a7062900c600c8cb500be01841894011806e0cec01b803500223264018817d18fe05cc0268c9f0096321c1a388bd193601140e0933d015e224443f84891109011601b8347006a004464c803102e601740308833098609ec0008275107d00de0088c99006200d419e817300ba018401b8221008a226c261827b008f40f40004045867200de0088c99006205f463f804b190e00d419e804d193e008403188bd1086326c0e080af11de0f144558cc10772233a01ac011193200c40b9817d18fe0cd400c8cb5009a327c0258c8700be007c0308035117a326c0e18d1d135e00dc02287d911350116890906505aa0c2a01bc011193200c40be8cd918fe013464f804b190e00d445e8c9b00c2007c0e189af015e0d1442d884b0a42213a01ac011193200c40be8c7f066a006465a805f00ba007c0308063044213545e78c9b1ef60abc1a3885a806300c42d08c41002232640188cd9006a330421d8171191212c400c8cb5009a327c15382bd042a326a01ac011193200c40b88c890962310400c8cb5009a327c0108063006a0a9c15e8c9b078608b421786ce806b1684018cc4118fe00c40108063078e31fc0258c87009a327c01a8c9b0ace337a018c04b190e013464f8c41006a004464c805d00c200c41538037044208ac14280008063012c643804d193e00d464d80311a3900de0278cc919820fbc0258c871882006441886d90dbe1d44366874d0f9614dc66a84cf097a11ec1d08a9b077900d611688bc806333040258c87026203ac0278cc90ab201145b5810a80230cd40c780110062)))) (q (q (ReplayFast.packedGroup 6 0x447458e9115d235fc8fc8fef01fe346c7478513004712ec53440119d1e3a440088ae91afe140c0a391f91fde03fc68d851312f212fc9528e84802314dc74481471d22132427c84dd1d0e00440978049040a3a4a008ce5109b2137c60981270056008c0088124824f3a4429b8e89099213747438c13025e394426c8e8f028e049c0b9813f1afe058460c412f9d1e3bbc62e41259d1e3a4409280fb1afe058428186a682533fbc0948708808b08840224129827e3d3a076d155182608dc122846922c903761f983f71d0e0e9474240b387f23a4c05c8e8a815702ac4bc8521168d02ae28d851f1651007e0fd801e8153140c07680a180fe033405040a786ce082c19c85dc814b172c42a4035a03a1f7478d83210fc61e443f2900306ca174c01a820f0bf2144427a837904ca02141d1829280ef25fc00d80a500ee1aa43aa80451219029603b80a526c224345938f111479029603b8759121a2c9c31e82770ba2037494040778b9601dc05289ed014e001c1a792f715ce02a491b878f1c4902a603b80a513da25e4053834f052e001c97b8ae70a924a041b080a90826199c1128260815309dc2e58793034a0b0c17b83970e861e643b49356814f1c4452140a58d52031203bc5cb12f218f413a8afd0f6e029c03b80a4814f0d3c14b8b4280ef17bc31e84ed123e241c4058807034e37f40ee865b02860c0c2414075842e087a00dc359003501ce16c8b14803706140a4817f025e1e5c152883706ba179c09d80ab014e4d0498e92cb06a6187c311862506c22d74054807304fe1bf4720910b169e3f2400d83cb05e204a416486070aea160403b84e480e702a4097835d268218945ae8353027602ac83588370f2e4b2c1b086230c3e052498e89af014e05fc15283c900e601d4059853508e902ce27283370b9e297c8d34075829204bc965836102fe01d403bc4f10f8901d609785e706ba1e5c09d835302e602ac9a088370152053c0168c0100ee125498e8c29079205dc15282cb0c4a187c5ae82f10356132497f858b20d602ca039c5e700e6181c2c0857480e70b2c312861f00ea300400d8c2900e60b240cb40758c4a00b40d78074815304bc1ae93410c4a2d7430f931d0bce04ec05380ab04320a9433581571f0e0b2c054858f005e100488c40a9825e1e5c1528219027602ac053835d2682187c312835316ba055c7c38173015248a40fe8f59092a14fa054d31d025e1e5c1528219027602ac053835d2682187c312835316ba055c7c382cb02e6188c17881ab03862e5c05441c38a7e1a4427241ab825249cc2634157a2161bec7b18b4f1f92483c17883df025104ee09782a506ba19ac360910b022a390410c85e704ae07ec00a80e3031902ce1d38b6d02ae04ec16380b316de373c67a88291b8505fe09785e7130636c203ac61f02fe01d491483d9032f04a4178417f802a0f9c09184fb0dfd053e303887d0ae904be097814f06ba179c0bf81858d5226ba0bfcab1012a1a1a0a7c12f029226bc354843d0de904be0a4812f02922b2498e892482930d644d783ab029220dc4948349129d05260a489af029b1aa4393414986ba4d0431189af07564c740a48685132614b44b8915303b20db42854149935e0eac1ac81490f2e0fa487b87ef0e660f8a0a4c9af075618f44bf89931f1625820a2c30903762c5209fc65908bd031613a8036814b255c062812f014a04fc1ac8ac91e9228f2052c5e500ae029209fc76d136504be1b6859a818b4d8413a85e516c203145648a3c818b0c0431e85ef00f203148df411f86762c6203cc0790f2d031e1f0805b018e139a065c1331fe2047a02dc3e101950046008805a825b004430a411d80220fb208cc0110b25043e00889f080a70044029410b8022092a080c0110c1d03ce008889681b700444d8403d802200f205cc011107502b6008863480f700443b0407980220efa031c0110471018600889be80bf0044487405d802202b2027c0111209013600888ec809700444744049802211ba018c0110f7100be00888c280430044454401f8022227200ec0110f75006e008802e802b01e4008c01d101e007c024801b0062004400e8015009e012c273853702c2203440988230a3a36146e992bf1ac9007e00d8021003e00c629a870e80430074407401f8036042c027804b0d020404275401d80f6007400a801f1efa1fcc3cc85fb08aa191c00d847f00ba018c24a881b240a3dac05c87fb06ba008200fc07b003a14bc00d85370a76013c0258ee50e463b3a00ec8050036122c00a805f003a007c079811500621ff40c34031803603cc06d8b5b00f61a2c02f804f009a012c03080630a76489c83989af1b62187c31283150b2a0bc42c2837b025a0bac750401f803e01ec411880d15fe204a00fc015038e201200ac07b0c7a00c40798015003d042e02e806316b6179424a40f380360174031876d023a110200fc15900f6204c40d87ff02da17bc59f8800802b00c408780f3003614ec027804b01b6139c0ac807b00be018400a848b16b60cdc220851b08260c5400f852b1181007e03d810b079a007c18088568217013c02584e7009221441808e731b4e39a426d8cb2802b13fc01880f3003614ec02f805d00c2018c010835500290086030805f00c6006c02e84950eda0c542f280db00f61a2c027804d003a00840258689197e) (q (ReplayFast.packedGroup 6 0x38401990b7223a006407e865115960cca019c06b061a038429c853b0d1600cc0458eff0229022e06b80bb016e18140488be48067481c0b8918d0fbe05a40b2817302ea087408e80331e96114c168897912ae05bc04586608067139c01987c112d1022e328872080d704bc09d80ef011603d407081790f4201aa045c0ef01c24634093813b0d160254075806b03de067c1a8817b0f7e06646288d8d194233e412684610272022c22a8e0108763d2c6ff40eb81c24634097826b085603ac09940ef81de03845ab918d0d523bfc0c4814301f103be093813b01c23bfc079818301dd049e09780e1231a049c21580eb1dfe04f2093c0e1024e4a6c82f412782761aa4070812705c24bb4058853f000601ac1a880f8824f049c35c4033806635346a784cb1a9501ae0358d9f070e0e346fd4143866a04f63df8132827704bc1868a5706a204bc1868a57066a038430587df231a04d635487bf026625c44c989a71222268410485db0ce64202099c68b012a1aa44be85ed157904be345809501c20afc354834d14ae03e455e934f1265049e305905e824b0d3452b40f384fa1efc0358c211b3d03861b0837501c203ca077c27d0d161efc04a8d6f1b1a33e42108ca081c303bc1ba869b267a21c4013835101c1042613e830d021103ce345809501e5046e186874b0229045e14b8372822b09f4084c7bf03c503fe50386d481f324f44d38509122103be503837501de0d84079c6a90d162af4483897f03ae24ca077c32502da05641ba86990d361aa4345802701c216bc24b809514e225e44ab8b0108fa29dc59280ed8c860ed2070c30d0d521d2c07080eb8d1602543548abd068a247a070caa11c950186430806081970db4065407b802a01ec3d240df852e001c16181f701bd01ce338813f052e0cc47a1807301bf068c0b4802081bb05c443481fd0589036e1008b1281a30b9406d90b4819f1d2c1868e78819b462c72b408788aa0f9404340cb86ca254a064c51d1399030610386be816b02541c1866112f102ce5998312815b143c4d540ab853a03ca054c16d231502862908978813f0f4c15a8112811309d480d404786a209f4023407f86be1f4400440638b0e4cac2c14051811e0dda024c64913c5010e13a8088807f19642474033822e18b2015c5cd0b7d009e03187968047037c37d40118a520cba007c5af0b6500363a98cb4801734bc1558e788013003c005800500123a2c0068d1a801300246aa800b22d2346a007c005001215f2006c4bb1d1d00160048d550016346c09880051b6e008c00681910dee1be437286db0f8e48fc41884c905f639449518e92801b00146db8023001235540058d1b01d604c4019804303224acc37b800d0dca3a243e384c91d223a3c268927f1d0e20f4742400d800a36dc01180091aaa002c68d813107e23a1c74981910dee1b943e3923f0992003a002ce8f1d2214dc7448155001235540058d1b026200cc02180050db21b7c37286ef0f121b343e3923f09a23a1c1ff819502020794006817318ba03341d78fbd0166027c749400d859a3a3c748800b001235546bf818b0a0607b407c8cb9062e459422a83630a663a04345837a800b3a3c74885371d1205540048d550016346c07581310e9206547428405002a07940088d7f004e3a1c1f881c908b213440068a510009009e0058d1b1d223a3c29b8e89002235fc054850303164a847bd9205015e26543ad890a80233a3c74885371d1205cc62e871b240e32e2005c00b002200246aa80ef0056009c744800b0012355429b8e8b0afa00fa015c6e70de200246aa80ef001605f462e807f1d1e057c2818e90804f3a3c0048d55004e35fc077800b1d22140c0be80a118b9009e0b8800a802305c46bf400b8a82002c2648e910012355426888471d0d003e16680091aaa4a8c7958134801700246aa8db70266008c0c886f91fda1bdc372854102a24a5c06592211afe03a4005800f02ee3a3c2a18c5d24fa102408d8e85085e2d5408a84b708520a9c27e842f254229ac790855916aa00b437c8703001213bc32a80ab002206b474992ad1bd1004616681e5039e077c6f940098012150c0138e8b0296004497c402381a2008c744402780124a7a008c0110012150a008c0090a82132460984dd09f23a1c0138051001236dc60980271a3604e40a5802300220644058818d0dee1be465c80e10ea21b4436d80b5002a219c0058e851d26042443980ad2031008e06780c9018600ac70c8c5d1972122c07640118046004402480c108aa3a4426e8e8708c232e48b285b903150306004854100220024939818680a300240c3404980123a44744854508b22e5c743402b8192030c62e91651971008e00485408023304c7f784551d220044744904b1972118474384e1025100467f780091d2211fc22c8e8709ba1512004c0110a7a00ac26480111d16051c74780231afe05c483b8d1b02e600cc09e84bb18ba00244ab843b1d0a100c8e740099d1e10bc02f848b09220794769805119724b1406086cb00120b7c74283f301ba0f1c7498e870b120f92011c02b02b205847478e910a06004474580231a3601244bc8e8f00223a2c60984b91d0a100c844812880933a440088e8b00563a3c0118d1b02b2058428181471826017c2488f4f12f212e409487091d0a0ea418481be804705640b080228057) (ReplayFast.packedGroup 6 0x2ee018816d013901be00d806e816f006c17b85cd0be609d4037800104fa39047e58a990f7a294c17287b7066a0e4449c878f1bb2157407181a500d246f41608a6702fa00e434f40b5803602d41868e5d142a0bfc32e40b5816a09f405b8000816b02ec7208fcb05ca02d205dc001066a11ac1c78dc11cba054c05a8cab01a102de00d903d018a0d1c19d89ce816b162c75440ab803602aa03fc01b00fd02ce0b490648153006c4d54077892e04fa022c01b00de011200dc0770035024e18689570daa024a053c30d0b161b5473e401b8036025e13e87bf0001025673d8d7d0a0639e2049cc5b1cf210ec731408184fa1554000407781021ca403b8081012a00c400d8093012e0bdc1808a2513da1bd413b833906b61d7c58a8b27034a1e4a04bc081012600c404a801b13da0ce404b8277087a17cc37a83c10ebe269204bc6171945024e03b8081161101de040809500ed020600d8097012632fc040863d121a029c4e78fd10fe202a44db8b61052e17245a140a98c7a1dfa053c081012e024c018828d06ce0d244e189b7000e1a242e48295197e243431e85fd10aa3dba04bc01b012632fc04085c081270d6c00d8355010223fc48187c9120d02060538355014e025c0498081044200c465f80a9000e2d845ac92f70b6216dc05980b525022d641b08159018243dc3f78f9112c2262441b8479132502d632a85af0336037a059c0b3014e02a4940836116c2172414b8097010218f405a82ff151a21547cd40b5814e02a49408361012e44b44d040b3814e02a4940836116b2056400392f7197e025c5a88af11f361fbc7c88837168206e459140a9812e0204788863d0e7a284a03bc83700ed029e04b8093010218f4332803114ca0bfc0538549015202cc1868a21219218741a1879b1c9612d422740b38152024c040809714ca0dac05385d70a9218f4018800725ee134c05982070f5a2b02059c4d314ca0dac31e90f70fe21e440598ac11f9a113a059ca6500962adc4e08aac8153024c040809714ca029c33f844120162882053c0930102025c53282ff0c7a2b1c65f83350fd9025e31e82770ba2025c1b5819c812f0db413b809301020c448dd87f712721d142ef8cbf066a0e5c180936108822822049c367012600c4146893d010317f41b68097041e0ce431e8f6f0fde1ccc18e8291214603c435887f30e3a458c7ed87cd060e1c34309826d225e1fb43068081060a030c0c886f70df21b4437787032282057c053823302c6175c0d6822e812f02a404b863d1e223f44510829508820d6c3af85c910aa2b1a054c097015202cc788892881670a7431e875916c20d3c2d885c90166215482c40b384422d441dd8657039a066c2c385830e5e0b0a054c29d012e18f42a585f501521d645b0834f250217242f283611ede1fcc41b885515e21a5c5a040a9a6c218f44cd91e11251025e1b680938ba209dc31e819c811b253c0ea897e810f00c400040718c9601c2037c0310d55014e191804a807343ac01c404b809601bc70690bd0e4d012e025853b0a6a3c3c21480b3016d012e025805300621aac41b837a80a7434c706837a8097021c0258941051a38344a9404b810e012c0378fe902c210a404b817100a624f41b5842505fe081c72c40878062391a029d0bb061a07f40ba810a8097012c17b80531c76150c1b6898280a714fc278806f1e1e38ec2a18971130617ec32f404b8a7e13ec27c93290cde3fa478781611c76150c2da85bb011a38340b3804f009605e49b4817700ea07c404980a90e9e207c20e8db8809708f404b85bb0b6a38ec2148f0f0cde02d4153800703e2012c02981b1156a05ec05f809301521d3c150872d010e31e46488521170902d605a874b019902d63a5872d2316395421a8e52811b0534037d329094638347f48f0d0b6a01bc046854300621aac220830d06f602d43a5918b1ca902360598fe90b6a10a40b0816b1c1a05c40ba808d0a720014343843300960dca046ca470176432c355406f9fd217142da80b3265219bc03781950a6e119c273406f9fd240b405984a31e1a16ec2da84291c1a4ca405b84f90a6a023451d84951f660004037918b070209bc12d812b0e6902ee2148f0f0946472c27392cf0a7902de25191cb09ce4b3c29f40b58e5a12043a740b3a6523c3c0b0801924ae131c7fc403f815e0c341ab82f5016500c6345803116121a2c04a803f126600fc01886a905fa0a82055c43706760d1c4e4404386ae0514020c2f5008100fe018803f161901062f480af00be01d4087403f885619f4354868b012a00fc21e8a40807f02ac3368aed06ca0cec2e6811f00861c6439f87b505ee010442e8a5d039a063c23f803f0a7d02ae21580ab0d161aa455e8003067617341b2811f04ea17cc39f87b50ecd02c65438950815700c4586406b949e10f45614033947210f4554403181c246340188a57066a0a7407091070156182c09a403181c200cc018806a81170bfc49a4031806603fc070808b00660bdc3548031253602d483580b10c1102d67eb8bdf057e09f4069403181c21f7c07082bf04fa022c018918d00660bdc345842b027a0cd405a403181c20afc8c686510062050c215408b81c200cc03580910e9501ae867874a8067038401990cf00d600cc0458091869a05c408b408b824a00ce035803316ae05d452b403380d6))) (q (q (ReplayFast.packedGroup 6 0x5c1a886a106a201e4004834504ea00047208a050a8e040400e81fb00d2092449089270e96034448e40639342005c00d80311f6a25c405d8993000a2624294803300f20d444b086a1208a074449e40058066006c01880bb1f66391c002860109e201c413e807906a202e4004834500c6264c4b0812d1251018e3b7899112be04b44934033806201ac01988db1f6601b43008be7006900ce035803100fe00cc1ba806d00363ed403d80bb00c210542948067006a018c00f82f90006011c1868dbc80c7180400d80311f6a02ec3368007069a16bc98c823b00c603dc820806480cf17fc089809f0f52120435b80190c2201e400740338062006c3514005806200142a0401b8c56194432980330062019c34e80810a82000c05d806b1326006c2509065004e056458089608103020490386530ca244740188033012205cc186874b18b6033c6a98e7b196a1c6c2668e6f0a6e39d2040c0310c56419404b406780ce18ac883827c80cf00c4045806701020ba2045c0310c56035c06986530c9e4304131408182ea42fa019c6510c9e194c04580d506c2242418b8033010229f453f85cd13fe09d44e280b7141d00ce4c482ff17ce03b40198b35202a29c452240d58116194c32880d5121200c43298651057e0c341ee8e5c81af00c494240d586d224d2069d09520be0cca045c6530ca201fc49a808b0f61008e0118074813319143194025804a076a01bc099006d01f67538d59197a14e429d81311d463a7c03e8e9a81a317c43f0401b803603e2056c01b0159033600d82a08187006c1eb40c180360dc205cc01b154102c600d8aaa814f006c22b4099803640f204ac01b1041024e00d881c8103006c540407f8036262a03dc01b12e501b600d893e80c3006c4ca40478036260201cc01b12a100d600d89a28067006c59c401f803624aa00cc01b12c5003e00d8912801b006c4ce400b803618ea002c00b000a00c484390490ca22d340c980c0801700c41bb80052092446c84386510a7a19ec17382e3001a002c01883770ca2412484380050a7a19ec16d82e301ca446c7d985bb0b7a16c433688f7092a0064007801f094a04a200cc17301ba0064633807e803f064c007817d1e9e0264496807b00c1003e249818b015e01fa006c65100624124843853d0cf603947d985bb0b7a16c40ba81810132002c47b849508a23d2c272802107ea2cea005ce4100e1001600d800f001600c486985372092446c00689a7006a0cec002400d801e002c01885372092446c7d985bd210e1a2c350893d003e05f408b830d05fe05cc19891a50342003473c8e6f1afa45bc73d401f8062003c7d98071003309f40718038801f002c01884f1031e0d8419a8019169a00ca005c01b0062003c00580470031002e00d800f0062434c27c85371f6616ec0028195020201c413e801d0072420c0be8bc51542002c495400f806214dc7d985bb001e420c00bc27d00e1003e00d800f066a00c427c85371f6616f42d88361002e0ddc19d82750002007400f8b150161005e19a85cd21a6421c82486510cda1a84036815924ae05c40b98327044e0dcc0498b2f061a18bc28e8b3d00163b6c77387a30f6a005c2a88a2680db0cd419886250c620a5c18783d5241a029c036862f0d4e148473c406d8e960252007c03121a614dc824911b1f66001400c8181064a444413c800f06a20202007d0d309e2421c824800f00362a84128400fa10e412432881db1e96135c597800f12ae14740674033806624f2035c01b134d00ce17f8be0803300c486985372092446c00c8033006b006c5568acd15822a9c28e81f28067006c0c780312092434c00c85372236421c19a836100662c2c5a28b4b11c6088c0ed8a63010200d47a58a4d216a2d02019c031209200644b880311f66006c0c089a704f214342ec896080330ddc00d837500623ecc0c0827909f214dc82485eb210e19448698335031e0d8403680c504ea217400087430e82038c00e8b4f0f4e1e643c8817506ae0064178806b006618c404a82f31cc20c04516406d866a063c1b084310fd21d1442e4019803600c4824911b1f6616f42d8853d09f2194486990870cda1a2c19a818f06c2469426c84dd0302154c007863b00320dd41af8101037a094c135806d03b628dc5318aa680db006c018904903b60e6c0368032803314f40c0911b00320ddc06180b91886094c08d40c380360d4408481411dd103061fe853c80e301c44bf808f80620432046c04d12f501c6018800100e209d4018908713422624047827304e202343df408f8062434a046c01b006241244b88e4706c2269c4c9851d093602342e9899b011e0dd44a7833b0e72002404ec3571251023e00d8031134e198c85e893d14e215a4494408d8036126c4d3851d0c7e152c33188151032143433a894f0fca1f8c1ba87a707161e443e1893d01aa0834108828f143e0f3c1e8850080e3006c018800108ae13cc26480310002421c03880c308521d9404e8a550baa0fac04689a105a625c2046c031210e000400182770a823b140ba817304aa1bca038c031000209d4018908709e601c44c9808d006203044b8408d80621752038c031210e26842a584f30932198c0388971011e24f404689c115f61f3c49487bf0ada2cf2061c51d04ea264a060c4c91dc6000c62b8887134102fe825911b0a8d) (ReplayFast.packedGroup 6 0xcc35980792102008a016c00b009600a4015801b0d16147402c83db0fba24c43bd8ef10e160dac20b86491ede251448e85a313e61c4a015c01b0c4e24dc4b586490bf601241b7907d1216010c4a440298016012c00d80290c4e24dc8e08992805300b40058029005624cc4fb87ef0d66006c218897e8057191400d802a805b002c1f0805b0762139c25390b700de1502014c00b003624ec1b586491e8a2682005c01b001600b40638029007625f2016c00b09fe006c016803d0bf614b41ed80b900f2017a01ec01b12ce00ee4e88058805b006c00e89450082259a014c02900360262014c00b0052147401d8946805317d4322857309fe0c5c1b380550e3e00a401191530171007627f801b0a5a0f6c05c851d128e0d9c33480d9003a1f74011891f203a0232014c4ff003600a429683db017214744a3897d06ce036400e8af90046023448f4029928a259c18c896e8017002c02e84b3003600a44b580c7132219147a289928053002c02e84b31292006c2fd802d131e174c01485ad0fd500b6005805d1292036448585fb12f218f43e4871f1246013405c40298036083c27a400b80ba196400d866f2652014c251804f1fd23c341db81610b6a002c0328123005200b401e856f036606dc18a8023020a176c31e83611f3a1e7483e403d9e9608f428c402d8b8a128c33783b7053e19642b2803d034615ec8f440298b8a00a401684a90aca108a032c5bb0b8a196427784e909f240ac45d863680bf4c9c2ed802280bb383400d85fd06da18f4746907d1216010e2ec807912b500f631e8043007a017401c844d003d017631e84f123e210c2021c63d00a600fc021836d1e89010e4bf894f1326010628e868e807f13c403580c10f8900f64a7915f125100ee31e801b00de00241a88695004100ce34987d71eb6255a010c02300422452017c361002100ae458805880471ef4488402180620314488401b807e00ac1a280210c7a00bc00d802300f200cc01d803d20ca3bfc14383610b3228348d88a3e807b0d14010802f0056008c03c8219066a056401e8043123500be00d802b004601e4019834500422844317802f146617ec02f8fa2805f00ac019834500360084508836b0d16008c0178a49266a2932017ca11054a086433885e3008200bc5268be7149501061518b5c8043008c00d82310055006e015802300f200cc1a28335053a0db405980410c3601744bc801b043219c409f8073036a008200dc2a5028a229c3f887ef0f221acc33a879f00350176019802300f20104015836d00ba18ba02fc7ef0d660192021c5d91f26147c58091011f3e125c35a892707622472020c041004600ac34586c502b201e41a2891b15ea247a020c02300561a2c362815906da01e43388a71019204dc020895d1606255a020caf5160201dc4bb402b80460cd40158abf00f21b140ac80410066265c338896515ea2c0424b84a1027e2c72020c033132e0d145188af5148500ae02089830066008c020899700f2010c99e8a710192024401586750fc61e442a084f1143e2a2c5378ff314f1010e1a2826680830014011403f80de025a01ec36106d6474448b403b819202842fb40338656008e19a833b0982008c40b803300be0104034803b06fa01bc752403b800e019c02685e9015e0bd401f803b1666010c01e80e90222170c601818b21ea040c07d82dd0cb20a6c630807d1a4501a603a833b102e454c4a1803300820bdc02f80230982001c19a80650fc61f743c88ef1010201a49b58abb010e4c8c4a64069867600cc02f881722a601a2043cf9907c2031c02d8f3d03ed02064538ab080eb0cec40b9153128600cc02f8023098206940e080650fca400c03a88e1156101d62af894a80d3250c02ec8e100c90106037804100be008c000838f06fa3972020c33b004601bc260805f0066205c020806720c5010619a886100ba010402181bb03ea080c1bd91bd0b0602d2033c94301920282032d0e70c7225e2019c03300bf008c0654033902e008c260833b066a00cc5678aad040e43dc3f786b321ce250c2f480af00ea013a019c023067600cc3de8ab080671734037833b0046130419a805f0cea1f8c3ee876b0f223bc418880531d4a2aec019837a80bf01bc19d8023102e130419a85211286013405790ab26920df417a805f07662ccc0a280890b8e3972031c377002100ce14a803280470cec4a78063004611fc260833b00ca250c02e80311f66000c29e406580460cec24085f304ea389c0288aa28047008c031c0310189008e19d8023128613042e6833500c609d452e87b50d6646dc28e808722a617a40578075009a3904885825f00be0464027805d05da07d45fb8aa503522aca031c33b128d008e26085cd066a29743da86b321ce02ac31c8979009e00c43b28a550532008c8484051802200c402840598a3a19e2019ca1913be4daa00ec59f0fde0cfc2d28fcf1e15006e290804112b1004600e80110036264a008c005003a00c47e98e4701ae19b403589a112e226244a785ff082a14a401983d3125201643ae87a308ca118c008811308fe041c49e83ad0ca6117a02cc529050225fa019c33f0516016200ec03101ae391c00180bf011e00740ca81931c820a0c5f182030c3100760188e470731006e01886a30d4a18a44da40058062421c0028033003600c47da80630006)) (q (ReplayFast.packedGroup 5 0x11c001863d0372126c00c8011003a122c037853c8003001c00b80130002000c31e8323167e007a003c005000e011c3f780030c7a0254049800d01060c6c1098008800f011c0ac87f10fde000426480030c7a004c16680950126169c04280210032006c0038323052a01847cb815b082a106428385050522007435786e702421b5c6b18c2d09c5008600084110826007477d8060801b011c0ac87f3002e000400180130cca15ac00680210a9600d4011802500c202c406380c2804b0584000402382b2000400c85e11e2a00642a7854d00060254049806102ba056c35686c70046015c0074023844202bc051806f16f100863f980030cca005c2b5800d02b21fc43d7926b0b9e003c00c804d0037011c00080030c7a007c14585771e2a018200bc5fd00050006000807f0fe21e4400b401580260a743f88791000618f4456801f14e20d2c00a40178f3e011a000c0030c7a005c01c868d000601fc7be801d00021e040564017800618f48a54015814a0032009c005008e01b4009800d000619241b58f710fde199400a801f10be0a243f88549019a15dc24c80611c1a01fa00ac0cd00020dfc15f8045001d004e036800306d61924009800f000a09dc2e8819c80270014066806d002629c43cb8019000619241b58f710fee1d1400f82f9002a029c1ce40158b9e19241b583930339004e001806d0c920dac7b887f10e4a0334538801f05120be42f780130bc6111c135827f034a0ac2009c35101990046296842c8017006c33b4005800a25fa004c49b093e1274009400580d6006c00a800b002200c40028361129e01c40048739013a09f2005c01500d6006c4d4800b0cf226243ee86470d850056035851d0a42264c4b093291312005400287df0f0221c44d4836123b200843238e8c802b253c035851d132614844b093291312006c0378009002a24a41ab802121021f7478d801713520fa47ed90a30396476200ac06b063e026c01789a8800702a4000c0a700061e6403585f300024974006400180de00dc001879900d62a642e78019002a000c3cc80a700d6165c03780011c821e9c30286011ee6007401a8fcb087e116c66f401580d6009c0268039087a007a001c03100221cdc035866d000a00e4028801d06ee00dc053926d0002007c8858e411ee6001c14a835701b6005408080e70a8e0094001401d80f600744988023128a00a495c8974805300740318023803a24c403d801b12e210c43ee8ef1240200144ba401d803a008c4ba836d003a008c4ba807b003602f44b8402386ea004200ec07b12e219f44a2400b8016012c014802b005a24cc1b58967186217ec296801d0fde) (ReplayFast.packedGroup 1 0x1000a17344fa800a8003000c31e8fd1000a1fcc3cc800126ea003a000c001002a00e2000c001000e1fbc001836700060c5c01f80611f22))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26365 : (runProg 6 (evenMask 217) (s26365,get4 s26365 0) p26365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 30] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 45] [60] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h52 h58 h60 h64 h78 h79 h87 h96 h106 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s26365 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4068 u15 15) u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1013 68),Z5185,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),Z6494,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2843 117),Z7636,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4378,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),Z5479,(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z2033,Z6904,Z2033,Z2033⟩,⟨(R Z3205 u110 110),(R Z7740 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4906 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R Z5708 u106 106),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2297,Z7111,Z2297,Z2297⟩,Z3488⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5019 u15 15) u79 79) u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1605 u79 79) u87 87),Z6042,(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2660,(R Z7368 u52 52),Z2660,Z2660⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4115 u15 15) u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R Z5336 u120 120),Z1076,Z1076⟩,⟨(R u117 Z1907 117),(R Z6658 u110 110),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2932 121),(R Z7658 u52 52),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4480,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1277 121),Z5531,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),Z6971,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3259,(R Z7790 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R Z519 u15 15),(R (R Z4943 u15 15) u79 79),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1471,(R Z5766 u106 106),Z1471,Z1471⟩,⟨Z2365,(R Z7141 u110 110),Z2365,Z2365⟩,Z3563⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5047 u15 15) u79 79) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),(R Z6162 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2726 53),Z7438,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4182,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1114,(R Z5380 u106 106),Z1114,Z1114⟩,⟨Z1954,(R Z6730 u64 64),Z1954,Z1954⟩,⟨(R u60 (R u57 Z3002 57) 60),(R (R Z7685 u52 52) u111 111),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4556 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1335,(R Z5562 u120 120),Z1335,Z1335⟩,⟨(R Z2157 u58 58),(R Z7015 u64 64),(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨Z3355,(R Z7822 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4965 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1509,(R Z5824 u120 120),Z1509,Z1509⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),Z7215,(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,Z3616⟩,⟨⟨Z908,Z5094,Z908,Z908⟩,⟨Z1750,Z6302,Z1750,Z1750⟩,⟨(R u117 Z2748 117),(R Z7460 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4314,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u23 Z1141 23),Z5425,(R u23 Z1141 23),(R u23 Z1141 23)⟩,⟨Z1995,(R Z6853 u111 111),Z1995,Z1995⟩,⟨(R (R u60 (R (R Z3078 u52 52) u58 58) 60) u64 64),(R Z7708 u110 110),(R (R u60 (R (R Z3078 u52 52) u58 58) 60) u64 64),(R (R u60 (R (R Z3078 u52 52) u58 58) 60) u64 64)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4634 u120 120),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1377,(R Z5667 u106 106),Z1377,Z1377⟩,⟨Z2230,Z7038,Z2230,Z2230⟩,⟨Z3418,(R (R Z7842 u52 52) u64 64),Z3418,Z3418⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R (R Z4998 u15 15) u79 79) u120 120),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1553,Z5958,Z1553,Z1553⟩,⟨Z2598,(R Z7282 u64 64),Z2598,Z2598⟩,Z3689⟩,⟨⟨(R Z968 u87 87),Z5137,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1808,Z6453,Z1808,Z1808⟩,⟨(R u117 Z2785 117),(R Z7511 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z5313,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u68 Z1862 68),(R Z6529 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2880 u52 52) u64 64),(R Z7641 u52 52),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z206 65),Z4388,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1239 57),Z5487,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2056 u48 48),(R Z6931 u64 64),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R Z3209 u110 110),(R Z7758 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4912 u15 15) u79 79),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1422,Z5724,Z1422,Z1422⟩,⟨Z2316,(R Z7117 u64 64),Z2316,Z2316⟩,Z3495⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R (R Z5025 u15 15) u79 79) u120 120),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1611 32),Z6074,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2696,(R Z7410 u64 64),Z2696,Z2696⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4120 u15 15) u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R Z5353 u106 106),Z1088,Z1088⟩,⟨(R u117 Z1914 117),(R Z6678 u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2937 121),(R Z7663 u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4500 u120 120),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1299,Z5540,Z1299,Z1299⟩,⟨(R u121 Z2126 121),(R Z6979 u111 111),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u112 Z3293 112),(R (R Z7796 u52 52) u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R Z541 u79 79),(R (R (R Z4948 u15 15) u79 79) u120 120),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1487,(R Z5781 u106 106),Z1487,Z1487⟩,⟨Z2412,(R Z7161 u52 52),Z2412,Z2412⟩,Z3570⟩,⟨⟨Z885,(R (R (R Z5053 u15 15) u79 79) u120 120),Z885,Z885⟩,⟨(R u65 Z1694 65),Z6206,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2732 53),(R Z7442 u52 52),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4266,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1120,Z5391,Z1120,Z1120⟩,⟨(R Z1971 u110 110),Z6781,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3012 57),Z7691,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4574 u106 106) u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1339,Z5575,Z1339,Z1339⟩,⟨Z2189,(R Z7021 u64 64),Z2189,Z2189⟩,⟨Z3373,(R (R Z7828 u52 52) u110 110),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4971 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1518,Z5831,Z1518,Z1518⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7237 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3633⟩,⟨⟨Z915,(R Z5105 u106 106),Z915,Z915⟩,⟨(R Z1763 u106 106),Z6326,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2753,(R Z7475 u110 110),Z2753,Z2753⟩,Z3841⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4330 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u23 Z1153 23),Z5445,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2007,(R Z6866 u111 111),Z2007,Z2007⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7715 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z387,Z4646,Z387,Z387⟩,⟨Z1387,Z5678,Z1387,Z1387⟩,⟨(R Z2238 u111 111),Z7042,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3425,(R (R (R Z7851 u52 52) u64 64) u110 110),Z3425,Z3425⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z5003 u15 15) u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 (R u23 Z1558 23) 32),Z5982,(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨Z2606,Z7295,Z2606,Z2606⟩,Z3708⟩,⟨⟨(R u4 Z976 4),(R (R Z5153 u106 106) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1816,Z6462,Z1816,Z1816⟩,⟨(R u117 Z2789 117),(R Z7530 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4090 u15 15) u79 79),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 (R u23 Z1039 23) 53),Z5319,(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨(R u53 Z1874 53),(R Z6558 u111 111),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R Z2885 u52 52) u64 64),Z7647,(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z213 65),Z4400,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1253 57),(R Z5504 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2067 112),Z6937,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R Z3234 u64 64),(R (R Z7767 u64 64) u111 111),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4917 u15 15) u79 79) u120 120),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1444 u124 124),Z5745,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R (R Z2342 u110 110) u111 111),Z7121,(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3530⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z5031 u15 15) u79 79),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u32 Z1618 32),(R Z6090 u111 111),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2716 u124 124),Z7425,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3757⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4134,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1098,Z5362,Z1098,Z1098⟩,⟨Z1926,(R (R Z6697 u64 64) u110 110),Z1926,Z1926⟩,⟨(R u121 Z2944 121),(R Z7672 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z277,(R Z4514 u106 106),Z277,Z277⟩,⟨(R Z1310 u58 58),(R Z5550 u106 106),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2138,Z6986,Z2138,Z2138⟩,⟨Z3323,(R Z7807 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4955 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1498,Z5794,Z1498,Z1498⟩,⟨(R (R Z2423 u15 15) u48 48),(R (R Z7170 u52 52) u111 111),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3589⟩,⟨⟨Z892,Z5077,Z892,Z892⟩,⟨Z1706,(R Z6226 u52 52),Z1706,Z1706⟩,⟨(R u117 Z2737 117),(R Z7449 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4280,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1124,Z5396,Z1124,Z1124⟩,⟨(R Z1975 u110 110),Z6818,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3037 121),(R Z7696 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4586 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1363,Z5586,Z1363,Z1363⟩,⟨Z2207,(R Z7026 u64 64),Z2207,Z2207⟩,⟨Z3382,(R (R Z7832 u52 52) u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4977 u15 15) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u78 Z1534 78),(R Z5853 u120 120),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7246 u52 52),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3642⟩,⟨⟨(R u23 Z935 23),Z5113,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1777,(R Z6342 u52 52),Z1777,Z1777⟩,⟨(R u53 Z2757 53),(R (R Z7484 u52 52) u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4340,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 (R u23 Z1187 23) 32),(R Z5460 u120 120),(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z2016,(R (R Z6879 u52 52) u110 110),Z2016,Z2016⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7723 u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4702,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1391,(R Z5694 u120 120),Z1391,Z1391⟩,⟨Z2242,Z7074,Z2242,Z2242⟩,Z3443⟩,⟨⟨(R u78 Z679 78),(R (R (R Z5008 u15 15) u79 79) u120 120),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u23 Z1568 23),Z6010,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2611,Z7333,Z2611,Z2611⟩,Z3725⟩,⟨⟨(R u4 Z987 4),Z5163,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),(R Z6477 u110 110),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2809 53),(R Z7586 u52 52),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4107 u15 15) u79 79) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1058 117),Z5328,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1888 53),Z6634,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u57 Z2927 57),(R Z7651 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z225,Z4415,Z225,Z225⟩,⟨(R u121 Z1270 121),Z5524,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2086 57),(R Z6945 u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3244,(R Z7781 u64 64),Z3244,Z3244⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4938 u15 15) u79 79),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1453,(R (R Z5757 u106 106) u120 120),Z1453,Z1453⟩,⟨(R Z2347 u111 111),(R Z7126 u52 52),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3538⟩,⟨⟨(R u1 Z817 1),(R (R Z5042 u15 15) u79 79),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u32 Z1629 32) u64 64),Z6110,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u53 Z2722 53),(R Z7432 u52 52),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4152 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1107,Z5371,Z1107,Z1107⟩,⟨Z1939,(R (R Z6710 u52 52) u64 64),Z1939,Z1939⟩,⟨(R u121 Z2981 121),(R Z7681 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z329 u79 79),Z4524,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1320,Z5557,Z1320,Z1320⟩,⟨Z2147,(R Z7000 u64 64),Z2147,Z2147⟩,⟨Z3341,(R (R Z7817 u52 52) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4960 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1502 32),Z5809,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u112 Z2499 112),Z7177,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3596⟩,⟨⟨Z899,Z5086,Z899,Z899⟩,⟨Z1729,Z6254,Z1729,Z1729⟩,⟨(R u117 Z2742 117),Z7454,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4306,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1128,Z5417,Z1128,Z1128⟩,⟨Z1982,(R Z6828 u64 64),Z1982,Z1982⟩,⟨(R u121 Z3041 121),(R Z7702 u111 111),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4616,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1372,(R Z5659 u120 120),Z1372,Z1372⟩,⟨Z2219,(R (R Z7033 u64 64) u110 110),Z2219,Z2219⟩,⟨Z3412,(R (R Z7838 u52 52) u110 110),Z3412,Z3412⟩⟩,⟨⟨Z599,(R (R Z4993 u15 15) u79 79),Z599,Z599⟩,⟨Z1544,Z5862,Z1544,Z1544⟩,⟨Z2560,(R Z7262 u111 111),Z2560,Z2560⟩,Z3672⟩,⟨⟨Z958,Z5130,Z958,Z958⟩,⟨Z1796,(R Z6442 u52 52),Z1796,Z1796⟩,⟨(R u53 Z2761 53),(R (R Z7488 u52 52) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4362,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1202 32),(R Z5472 u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2027 u111 111),Z6892,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R (R Z3181 u58 58) u64 64),(R (R Z7729 u64 64) u110 110),(R (R Z3181 u58 58) u64 64),(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4716 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1395 32),Z5701,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u112 Z2273 112),Z7107,(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3470⟩,⟨⟨(R u78 Z684 78),(R (R (R Z5013 u15 15) u79 79) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z6025 u64 64),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2639,(R Z7342 u64 64),Z2639,Z2639⟩,Z3732⟩,⟨⟨(R u68 Z1006 68),Z5171,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),(R Z6482 u111 111),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R (R Z7632 u52 52) u64 64),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,(R (R Z4050 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4076 u15 15) u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1015 68),(R Z5188 u120 120),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),(R Z6517 u110 110),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2844 117),Z7637,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z192 1),(R Z4382 u106 106),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),Z5483,(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2042,Z6910,Z2042,Z2042⟩,⟨Z3206,(R Z7744 u110 110),Z3206,Z3206⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4907 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u60 Z1409 60),(R Z5709 u106 106),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨Z2299,Z7112,Z2299,Z2299⟩,Z3489⟩,⟨⟨(R u78 Z695 78),(R (R (R Z5020 u15 15) u79 79) u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1607 32),Z6046,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2661,(R Z7386 u52 52),Z2661,Z2661⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4116 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,Z5338,Z1077,Z1077⟩,⟨(R u117 Z1909 117),(R Z6662 u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2933 121),(R Z7659 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z253 u14 14),Z4482,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u121 Z1279 121),(R Z5532 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2121 121),Z6973,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z3260 u111 111),(R (R Z7791 u110 110) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z529,(R (R Z4944 u15 15) u79 79),Z529,Z529⟩,⟨Z1473,(R (R Z5775 u106 106) u120 120),Z1473,Z1473⟩,⟨(R (R Z2370 u14 14) u48 48),(R Z7142 u111 111),(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3564⟩,⟨⟨Z859,(R (R Z5049 u15 15) u79 79),Z859,Z859⟩,⟨(R u1 Z1666 1),Z6174,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u53 Z2728 53),Z7439,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4184,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1116,(R Z5381 u106 106),Z1116,Z1116⟩,⟨Z1962,Z6740,Z1962,Z1962⟩,⟨(R u60 (R u57 Z3003 57) 60),(R (R Z7686 u64 64) u111 111),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4558 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1336,Z5564,Z1336,Z1336⟩,⟨(R Z2159 u58 58),(R Z7018 u110 110),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3357,(R Z7824 u111 111),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4967 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1511 32),Z5827,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u112 (R (R Z2504 u110 110) u111 111) 112),Z7220,(R u112 (R (R Z2504 u110 110) u111 111) 112),(R u112 (R (R Z2504 u110 110) u111 111) 112)⟩,Z3617⟩,⟨⟨Z911,(R Z5098 u120 120),Z911,Z911⟩,⟨(R Z1760 u106 106),Z6306,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2749 117),(R Z7466 u52 52),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4322,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u23 Z1146 23),Z5426,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z1998,(R Z6860 u111 111),Z1998,Z1998⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7711 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4635 u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1379,(R (R Z5668 u106 106) u120 120),Z1379,Z1379⟩,⟨Z2235,Z7039,Z2235,Z2235⟩,⟨Z3420,(R (R Z7845 u64 64) u110 110),Z3420,Z3420⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z5000 u15 15) u79 79),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1554 32),Z5962,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2600,(R (R Z7287 u110 110) u111 111),Z2600,Z2600⟩,Z3690⟩,⟨⟨(R Z969 u87 87),(R Z5138 u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1813,Z6454,Z1813,Z1813⟩,⟨(R u117 Z2786 117),Z7512,(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4083 u15 15) u79 79) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1032 53),Z5316,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),(R Z6531 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2881 u52 52) u64 64),(R Z7642 u64 64),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z4390,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1242 57),Z5498,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2058 112),Z6933,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3211,(R Z7762 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4913 u15 15) u79 79),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1441 u96 96),(R Z5728 u120 120),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2318,Z7118,Z2318,Z2318⟩,Z3498⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5027 u15 15) u79 79),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u32 Z1612 32),Z6078,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2713 u120 120) u124 124),(R Z7422 u64 64),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4126,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1090,Z5355,Z1090,Z1090⟩,⟨(R u117 Z1917 117),(R Z6682 u52 52),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2938 121),(R Z7666 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z268 78),Z4508,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1300,Z5541,Z1300,Z1300⟩,⟨(R u121 Z2128 121),(R Z6980 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7801 u52 52),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z543,(R (R Z4950 u15 15) u79 79),Z543,Z543⟩,⟨Z1495,(R (R Z5784 u106 106) u120 120),Z1495,Z1495⟩,⟨Z2413,(R Z7162 u64 64),Z2413,Z2413⟩,Z3574⟩,⟨⟨Z887,(R (R Z5056 u15 15) u79 79),Z887,Z887⟩,⟨(R u65 Z1698 65),Z6210,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2734 53),(R Z7443 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4268,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1121,Z5392,Z1121,Z1121⟩,⟨(R Z1972 u110 110),Z6787,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3013 57),(R Z7693 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4576 u106 106) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1340,Z5576,Z1340,Z1340⟩,⟨Z2194,(R Z7023 u110 110),Z2194,Z2194⟩,⟨Z3375,(R (R Z7829 u64 64) u110 110),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4973 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1531,(R Z5833 u120 120),Z1531,Z1531⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7241,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3635⟩,⟨⟨Z916,Z5106,Z916,Z916⟩,⟨(R Z1764 u106 106),Z6330,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2754 53),(R Z7476 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4332 u106 106),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,Z5446,Z1182,Z1182⟩,⟨Z2009,(R Z6871 u111 111),Z2009,Z2009⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7720 u111 111),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4648,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,Z5681,Z1388,Z1388⟩,⟨Z2239,Z7056,Z2239,Z2239⟩,⟨Z3427,(R (R (R Z7852 u52 52) u64 64) u111 111),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z5004 u15 15) u79 79),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1560 32),Z5998,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2607,Z7301,Z2607,Z2607⟩,Z3710⟩,⟨⟨(R u4 Z978 4),(R Z5155 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1817,Z6466,Z1817,Z1817⟩,⟨Z2806,(R Z7574 u110 110),Z2806,Z2806⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4092 u15 15) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1041 53),(R Z5323 u120 120),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1879 53),(R Z6568 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2920 57),(R Z7648 u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4406 u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1254 57),Z5521,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 Z2071 112),Z6940,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3235 u64 64),(R (R Z7768 u52 52) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4919 u15 15) u79 79),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5748 u120 120),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R (R Z2344 u110 110) u111 111),Z7123,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3531⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R (R (R Z5032 u15 15) u79 79) u120 120),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u32 Z1620 32),(R Z6094 u52 52),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R Z2717 u120 120) u124 124),Z7428,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4136,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1100,Z5365,Z1100,Z1100⟩,⟨Z1928,(R (R Z6698 u64 64) u110 110),Z1928,Z1928⟩,⟨(R u121 Z2945 121),(R Z7675 u111 111),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z281,(R Z4516 u106 106),Z281,Z281⟩,⟨(R Z1311 u58 58),Z5551,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2140,(R Z6989 u111 111),Z2140,Z2140⟩,⟨Z3331,(R Z7810 u52 52),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4956 u15 15) u79 79) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1499,Z5795,Z1499,Z1499⟩,⟨(R (R Z2425 u15 15) u48 48),(R (R Z7172 u52 52) u64 64),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3591⟩,⟨⟨Z894,(R Z5078 u106 106),Z894,Z894⟩,⟨Z1712,Z6234,Z1712,Z1712⟩,⟨(R u117 Z2738 117),(R Z7450 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4290,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1125,Z5407,Z1125,Z1125⟩,⟨(R Z1976 u110 110),Z6821,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z3038 121),Z7697,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4588 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1364,(R Z5653 u106 106),Z1364,Z1364⟩,⟨Z2210,(R Z7028 u111 111),Z2210,Z2210⟩,⟨Z3384,(R Z7834 u111 111),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4978 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1535,Z5855,Z1535,Z1535⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7247 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3645⟩,⟨⟨Z941,Z5114,Z941,Z941⟩,⟨Z1782,(R Z6346 u64 64),Z1782,Z1782⟩,⟨(R u53 Z2758 53),(R (R Z7485 u64 64) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4346,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 (R u23 Z1190 23) 32),(R Z5465 u106 106),(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨(R Z2024 u111 111),(R (R Z6880 u64 64) u110 110),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3158,(R Z7724 u111 111),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z415 65),Z4704,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1392,Z5696,Z1392,Z1392⟩,⟨(R u60 Z2245 60),Z7077,(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3445⟩,⟨⟨(R u78 Z680 78),(R (R Z5010 u15 15) u79 79),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u23 Z1571 23),(R Z6014 u110 110),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2613,Z7337,Z2613,Z2613⟩,Z3726⟩,⟨⟨(R u68 Z999 68),Z5164,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),(R Z6478 u110 110),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z7596 u64 64),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4108 u15 15) u79 79) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),Z5329,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1900 117),(R Z6642 u111 111),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2928 57),Z7655,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z228,Z4416,Z228,Z228⟩,⟨(R u121 Z1271 121),Z5526,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),(R Z6958 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3246,(R Z7784 u111 111),Z3246,Z3246⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4940 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1464,(R Z5759 u106 106),Z1464,Z1464⟩,⟨Z2353,(R Z7136 u64 64),Z2353,Z2353⟩,Z3539⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5043 u15 15) u79 79) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R u32 Z1630 32) u64 64),Z6122,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u53 Z2723 53),(R Z7433 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4166,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1108,(R Z5374 u106 106),Z1108,Z1108⟩,⟨Z1942,Z6716,Z1942,Z1942⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7682 u110 110) u111 111),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),(R Z4538 u120 120),(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨Z1326,Z5558,Z1326,Z1326⟩,⟨Z2149,(R Z7005 u110 110),Z2149,Z2149⟩,⟨Z3351,(R Z7819 u110 110),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4961 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1504 32),(R Z5812 u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u112 Z2500 112),Z7191,(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3613⟩,⟨⟨Z901,Z5087,Z901,Z901⟩,⟨Z1734,Z6270,Z1734,Z1734⟩,⟨(R u117 Z2744 117),Z7455,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4308,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u23 Z1134 23),Z5419,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z1984,(R Z6838 u64 64),Z1984,Z1984⟩,⟨(R (R u60 (R (R Z3073 u52 52) u58 58) 60) u64 64),(R Z7703 u52 52),(R (R u60 (R (R Z3073 u52 52) u58 58) 60) u64 64),(R (R u60 (R (R Z3073 u52 52) u58 58) 60) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4619,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1373,Z5661,Z1373,Z1373⟩,⟨Z2223,(R (R Z7034 u52 52) u111 111),Z2223,Z2223⟩,⟨Z3413,(R (R Z7839 u64 64) u110 110),Z3413,Z3413⟩⟩,⟨⟨Z618,(R (R Z4994 u15 15) u79 79),Z618,Z618⟩,⟨(R u78 Z1545 78),(R Z5864 u120 120),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z7275 u111 111),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3677⟩,⟨⟨(R Z964 u87 87),Z5132,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1797,Z6449,Z1797,Z1797⟩,⟨(R u53 Z2762 53),(R Z7500 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3868⟩⟩,⟨⟨⟨Z175,Z4367,Z175,Z175⟩,⟨(R (R Z1229 u87 87) u96 96),Z5473,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R Z2028 u111 111),(R Z6898 u111 111),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R Z3182 u64 64),(R (R Z7731 u64 64) u111 111),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4730,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1396,(R Z5703 u120 120),Z1396,Z1396⟩,⟨(R u112 Z2275 112),Z7108,(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3471⟩,⟨⟨(R u78 Z686 78),(R (R (R Z5015 u15 15) u79 79) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6026 u64 64),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2649,(R Z7351 u52 52),Z2649,Z2649⟩,Z3733⟩,⟨⟨(R u68 Z1008 68),(R Z5179 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),(R Z6486 u52 52),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2820 53),Z7633,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R (R Z4052 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4080 u15 15) u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1016 68),(R Z5189 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),(R Z6518 u110 110),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2846 117),(R Z7639 u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4384 u106 106),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5484 u120 120),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2046,(R Z6914 u111 111),Z2046,Z2046⟩,⟨(R Z3207 u110 110),(R Z7747 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z436,(R (R Z4910 u15 15) u79 79),Z436,Z436⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z5715 u106 106),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨Z2304,(R Z7114 u110 110),Z2304,Z2304⟩,Z3491⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z5021 u15 15) u79 79),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1608 32),Z6054,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2663,(R (R Z7394 u64 64) u110 110),Z2663,Z2663⟩,Z3743⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4118 u15 15) u79 79),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1081,Z5339,Z1081,Z1081⟩,⟨(R u117 Z1911 117),(R Z6666 u52 52),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2934 121),Z7661,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z254 u14 14),Z4484,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1280 121),Z5534,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2123 121),Z6976,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3261 u111 111),(R (R Z7793 u64 64) u110 110),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z535,(R (R Z4946 u15 15) u79 79),Z535,Z535⟩,⟨Z1476,(R Z5777 u106 106),Z1476,Z1476⟩,⟨(R (R Z2371 u14 14) u48 48),(R Z7155 u111 111),(R (R Z2371 u14 14) u48 48),(R (R Z2371 u14 14) u48 48)⟩,Z3566⟩,⟨⟨Z864,(R (R Z5050 u15 15) u79 79),Z864,Z864⟩,⟨(R u65 Z1689 65),Z6186,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2729 53),(R Z7440 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4258,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1118,Z5385,Z1118,Z1118⟩,⟨Z1963,(R Z6745 u111 111),Z1963,Z1963⟩,⟨(R u57 Z3010 57),(R (R Z7687 u52 52) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4560 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1337,Z5565,Z1337,Z1337⟩,⟨(R Z2160 u58 58),(R Z7019 u111 111),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3359,(R Z7826 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4968 u15 15) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1513 32),(R Z5828 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u112 (R Z2505 u111 111) 112),Z7227,(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,Z3619⟩,⟨⟨Z913,Z5101,Z913,Z913⟩,⟨Z1761,Z6310,Z1761,Z1761⟩,⟨(R u117 Z2751 117),(R Z7471 u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4324,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u23 Z1150 23),(R Z5427 u120 120),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2003,(R Z6861 u52 52),Z2003,Z2003⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7712,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4636 u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1381,(R Z5670 u106 106),Z1381,Z1381⟩,⟨(R Z2236 u111 111),Z7040,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3422,(R (R Z7847 u64 64) u111 111),Z3422,Z3422⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5001 u15 15) u79 79),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 (R u23 Z1555 23) 32),Z5966,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨Z2601,(R (R Z7289 u64 64) u110 110),Z2601,Z2601⟩,Z3691⟩,⟨⟨Z970,Z5140,Z970,Z970⟩,⟨Z1814,Z6457,Z1814,Z1814⟩,⟨(R u117 Z2787 117),(R Z7520 u52 52),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 (R u23 Z1036 23) 53),(R Z5317 u106 106),(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨(R u68 Z1864 68),Z6550,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2883 u64 64),Z7644,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z4392,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u57 Z1248 57),(R Z5499 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u112 Z2061 112),Z6934,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3232 u64 64),(R (R Z7764 u52 52) u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z464,(R (R Z4915 u15 15) u79 79),Z464,Z464⟩,⟨(R (R Z1442 u96 96) u124 124),Z5730,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2320,Z7119,Z2320,Z2320⟩,Z3527⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5028 u15 15) u79 79),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1614 32),Z6082,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2714 u120 120) u124 124),Z7423,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4130,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1093,Z5358,Z1093,Z1093⟩,⟨Z1919,(R (R Z6692 u110 110) u111 111),Z1919,Z1919⟩,⟨(R u121 Z2942 121),Z7667,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z269 78),Z4510,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1302,(R (R Z5547 u106 106) u120 120),Z1302,Z1302⟩,⟨(R Z2131 u106 106),(R Z6981 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3317,(R Z7805 u111 111),Z3317,Z3317⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4951 u15 15) u79 79),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1496,(R (R Z5785 u106 106) u120 120),Z1496,Z1496⟩,⟨Z2415,(R (R Z7168 u52 52) u110 110),Z2415,Z2415⟩,Z3575⟩,⟨⟨Z888,Z5074,Z888,Z888⟩,⟨(R u65 Z1700 65),Z6214,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2735 53),Z7444,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4275 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1122,(R Z5393 u120 120),Z1122,Z1122⟩,⟨Z1973,(R Z6791 u52 52),Z1973,Z1973⟩,⟨(R u57 Z3014 57),(R Z7694 u111 111),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4582 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1341,(R Z5582 u120 120),Z1341,Z1341⟩,⟨Z2196,(R Z7024 u111 111),Z2196,Z2196⟩,⟨Z3376,(R (R Z7830 u52 52) u111 111),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4974 u15 15) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u78 Z1532 78),(R Z5834 u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7243,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3637⟩,⟨⟨Z917,Z5107,Z917,Z917⟩,⟨Z1765,(R Z6334 u110 110),Z1765,Z1765⟩,⟨(R u53 Z2755 53),(R Z7477 u52 52),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4334,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 (R u23 Z1184 23) 32),(R Z5450 u120 120),(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z2010,(R Z6873 u64 64),Z2010,Z2010⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7721 u52 52),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4686,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,(R Z5683 u120 120),Z1389,Z1389⟩,⟨(R Z2240 u111 111),Z7057,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3430⟩,⟨⟨(R u78 Z635 78),(R (R Z5006 u15 15) u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 (R u23 Z1562 23) 32),Z6002,(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨Z2608,(R Z7305 u52 52),Z2608,Z2608⟩,Z3713⟩,⟨⟨(R u4 Z982 4),(R Z5156 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1818,Z6470,Z1818,Z1818⟩,⟨(R u53 Z2807 53),(R Z7576 u52 52),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4105 u15 15) u79 79) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1043 53),Z5325,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1885 53),(R Z6622 u52 52),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2921 57),(R Z7649 u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4413,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 Z1265 121),(R Z5522 u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2079 u120 120),(R Z6943 u111 111),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3237,(R Z7778 u110 110),Z3237,Z3237⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4920 u15 15) u79 79),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5752,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7124 u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3534⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z5034 u15 15) u79 79),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u32 Z1623 32),(R Z6098 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7430 u110 110),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4142,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1102,Z5368,Z1102,Z1102⟩,⟨Z1935,(R (R Z6702 u52 52) u111 111),Z1935,Z1935⟩,⟨(R u121 Z2977 121),(R Z7676 u52 52),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z303 u15 15),Z4520,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1312 u58 58),Z5554,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2141,(R Z6991 u64 64),Z2141,Z2141⟩,⟨Z3337,(R (R Z7812 u110 110) u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4957 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1500,Z5802,Z1500,Z1500⟩,⟨(R u112 Z2497 112),Z7174,(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3593⟩,⟨⟨Z895,Z5080,Z895,Z895⟩,⟨Z1720,Z6245,Z1720,Z1720⟩,⟨(R u117 Z2740 117),(R Z7451 u52 52),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4298 u120 120),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1126,Z5410,Z1126,Z1126⟩,⟨Z1977,Z6823,Z1977,Z1977⟩,⟨(R u121 Z3039 121),Z7699,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z361 68),Z4592,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1368,Z5655,Z1368,Z1368⟩,⟨Z2212,(R Z7030 u64 64),Z2212,Z2212⟩,⟨Z3385,(R Z7835 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4991 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1536 78),(R Z5858 u120 120),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7256 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3647⟩,⟨⟨Z945,Z5127,Z945,Z945⟩,⟨Z1787,(R Z6386 u110 110),Z1787,Z1787⟩,⟨(R u53 Z2759 53),(R (R Z7486 u52 52) u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4350,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 (R u23 Z1191 23) 32),(R (R Z5469 u106 106) u120 120),(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨(R Z2025 u111 111),(R (R Z6883 u52 52) u64 64),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R (R Z3179 u58 58) u64 64),(R Z7726 u64 64),(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4707,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1393,Z5697,Z1393,Z1393⟩,⟨(R u60 Z2258 60),(R Z7080 u52 52),(R u60 Z2258 60),(R u60 Z2258 60)⟩,Z3446⟩,⟨⟨(R u78 Z681 78),(R (R Z5011 u15 15) u79 79),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1592,(R Z6018 u111 111),Z1592,Z1592⟩,⟨(R Z2634 u52 52),(R Z7339 u110 110),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3727⟩,⟨⟨(R u68 Z1002 68),Z5166,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1831 4),(R Z6479 u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2817 53),(R Z7604 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4113 u15 15) u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R Z5330 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),(R Z6646 u52 52),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z7656 u110 110),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨Z244,(R Z4474 u106 106),Z244,Z244⟩,⟨(R u121 Z1274 121),(R Z5528 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2091 57),Z6964,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3255,(R Z7786 u64 64),Z3255,Z3255⟩⟩,⟨⟨Z517,(R (R Z4941 u15 15) u79 79),Z517,Z517⟩,⟨Z1469,(R Z5760 u106 106),Z1469,Z1469⟩,⟨Z2354,Z7138,Z2354,Z2354⟩,Z3540⟩,⟨⟨(R u65 Z840 65),(R (R Z5045 u15 15) u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 Z1631 32) u64 64),Z6150,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u53 Z2724 53),Z7434,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4174 u120 120),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1110,(R Z5376 u106 106),Z1110,Z1110⟩,⟨Z1949,Z6719,Z1949,Z1949⟩,⟨(R u60 (R u57 Z3000 57) 60),(R (R Z7683 u52 52) u110 110),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z4540 u120 120),(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨Z1328,Z5560,Z1328,Z1328⟩,⟨Z2151,(R Z7006 u111 111),Z2151,Z2151⟩,⟨Z3352,(R Z7820 u111 111),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4962 u15 15) u79 79) u120 120),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1505,Z5816,Z1505,Z1505⟩,⟨(R u112 (R (R Z2501 u110 110) u111 111) 112),(R Z7200 u52 52),(R u112 (R (R Z2501 u110 110) u111 111) 112),(R u112 (R (R Z2501 u110 110) u111 111) 112)⟩,Z3614⟩,⟨⟨Z903,Z5088,Z903,Z903⟩,⟨Z1736,(R Z6286 u52 52),Z1736,Z1736⟩,⟨(R u117 Z2745 117),(R Z7457 u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4310,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u23 Z1135 23),Z5422,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z1986,(R Z6847 u64 64),Z1986,Z1986⟩,⟨(R (R u60 (R (R Z3074 u52 52) u58 58) 60) u64 64),(R Z7704 u64 64),(R (R u60 (R (R Z3074 u52 52) u58 58) 60) u64 64),(R (R u60 (R (R Z3074 u52 52) u58 58) 60) u64 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4626,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1374,(R Z5663 u106 106),Z1374,Z1374⟩,⟨Z2224,(R (R Z7035 u64 64) u111 111),Z2224,Z2224⟩,⟨Z3415,(R (R Z7840 u52 52) u111 111),Z3415,Z3415⟩⟩,⟨⟨Z619,(R (R Z4996 u15 15) u79 79),Z619,Z619⟩,⟨(R u78 Z1546 78),(R Z5871 u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2582 u52 52) u58 58),(R Z7276 u52 52),(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3682⟩,⟨⟨(R Z966 u87 87),(R Z5134 u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1802,Z6450,Z1802,Z1802⟩,⟨(R u53 Z2763 53),Z7502,(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4374,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),Z5476,(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨(R Z2029 u111 111),(R Z6899 u52 52),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3183 u58 58),(R (R Z7732 u52 52) u64 64),(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨(R u65 Z427 65),Z4732,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u60 Z1398 60),(R Z5704 u120 120),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R (R Z2292 u106 106) u124 124),Z7109,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3472⟩,⟨⟨(R u78 Z689 78),(R (R (R Z5016 u15 15) u79 79) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),Z6030,(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2658,(R Z7352 u64 64),Z2658,Z2658⟩,Z3735⟩,⟨⟨(R u68 Z1010 68),Z5181,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),(R Z6492 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 (R u23 Z2821 23) 53),Z7634,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,(R (R Z4058 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4081 u15 15) u79 79) u106 106),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1023,Z5192,Z1023,Z1023⟩,⟨(R u68 Z1860 68),(R Z6526 u52 52),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R Z2857 u87 87) u120 120),(R Z7640 u111 111),(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z202 65),Z4386,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1235,Z5486,Z1235,Z1235⟩,⟨(R Z2052 u48 48),(R Z6916 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R Z3208 u110 110),(R Z7753 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z440,(R (R (R Z4911 u15 15) u79 79) u106 106),Z440,Z440⟩,⟨(R u60 (R u32 Z1413 32) 60),Z5723,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z2310,(R Z7115 u111 111),Z2310,Z2310⟩,Z3493⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5023 u15 15) u79 79),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u32 Z1609 32),Z6062,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2665,(R (R Z7397 u52 52) u64 64),Z2665,Z2665⟩,Z3749⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4119 u15 15) u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1087,Z5352,Z1087,Z1087⟩,⟨(R u117 Z1913 117),(R Z6670 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2936 121),Z7662,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4498 u120 120),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1288,(R Z5538 u120 120),Z1288,Z1288⟩,⟨(R u121 Z2125 121),(R Z6978 u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3263 u111 111),(R (R Z7795 u64 64) u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4947 u15 15) u79 79),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1485,(R Z5778 u106 106),Z1485,Z1485⟩,⟨(R (R Z2372 u14 14) u48 48),(R Z7160 u111 111),(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,Z3568⟩,⟨⟨Z882,(R (R (R Z5052 u15 15) u79 79) u120 120),Z882,Z882⟩,⟨(R u65 Z1692 65),Z6194,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2731 53),(R Z7441 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4260,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1119,Z5389,Z1119,Z1119⟩,⟨Z1966,(R Z6746 u52 52),Z1966,Z1966⟩,⟨(R u57 Z3011 57),Z7688,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4572 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1338,(R Z5573 u120 120),Z1338,Z1338⟩,⟨(R Z2161 u58 58),(R Z7020 u52 52),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨Z3372,(R (R Z7827 u110 110) u111 111),Z3372,Z3372⟩⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4969 u15 15) u79 79) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1515 32),Z5830,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u112 (R Z2506 u110 110) 112),Z7229,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,Z3620⟩,⟨⟨Z914,Z5103,Z914,Z914⟩,⟨(R Z1762 u106 106),Z6322,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2752 117),(R Z7472 u52 52),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4326,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u23 Z1151 23),Z5430,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2004,(R Z6862 u64 64),Z2004,Z2004⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7713,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4644,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1384,(R Z5671 u106 106),Z1384,Z1384⟩,⟨(R Z2237 u111 111),Z7041,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3424,(R (R (R Z7850 u64 64) u110 110) u111 111),Z3424,Z3424⟩⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5002 u15 15) u79 79) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1557 32),Z5970,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2602,(R (R Z7291 u64 64) u111 111),Z2602,Z2602⟩,Z3696⟩,⟨⟨(R u4 Z973 4),Z5147,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,Z6459,Z1815,Z1815⟩,⟨(R u117 Z2788 117),(R Z7521 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4088 u15 15) u79 79),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z5318,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1871,(R Z6554 u110 110),Z1871,Z1871⟩,⟨(R (R Z2884 u52 52) u64 64),Z7646,(R (R Z2884 u52 52) u64 64),(R (R Z2884 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z212 65),Z4398,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u57 Z1251 57),Z5501,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u112 Z2065 112),Z6936,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3233 u64 64),(R (R Z7765 u64 64) u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4916 u15 15) u79 79),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5731,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2321,Z7120,Z2321,Z2321⟩,Z3528⟩,⟨⟨Z758,(R (R Z5030 u15 15) u79 79),Z758,Z758⟩,⟨(R u32 Z1617 32),(R Z6086 u110 110),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2715 u120 120),Z7424,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4132,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1097,(R Z5359 u120 120),Z1097,Z1097⟩,⟨Z1924,(R (R Z6694 u52 52) u110 110),Z1924,Z1924⟩,⟨(R u121 Z2943 121),(R Z7670 u111 111),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z274 78),Z4512,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1305,(R Z5549 u106 106),Z1305,Z1305⟩,⟨Z2137,Z6985,Z2137,Z2137⟩,⟨Z3319,(R Z7806 u52 52),Z3319,Z3319⟩⟩,⟨⟨Z546,(R (R Z4954 u15 15) u79 79),Z546,Z546⟩,⟨Z1497,(R Z5788 u106 106),Z1497,Z1497⟩,⟨Z2418,(R (R Z7169 u64 64) u110 110),Z2418,Z2418⟩,Z3577⟩,⟨⟨Z891,Z5076,Z891,Z891⟩,⟨(R u65 Z1703 65),(R Z6222 u111 111),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2736 53),Z7447,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4276 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1123,Z5395,Z1123,Z1123⟩,⟨(R Z1974 u110 110),(R Z6805 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z3036 121),(R Z7695 u52 52),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4584 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1349,(R Z5583 u120 120),Z1349,Z1349⟩,⟨Z2198,(R Z7025 u52 52),Z2198,Z2198⟩,⟨Z3378,(R (R Z7831 u64 64) u111 111),Z3378,Z3378⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4975 u15 15) u79 79) u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1533,Z5837,Z1533,Z1533⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7245 u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3641⟩,⟨⟨Z926,(R Z5111 u120 120),Z926,Z926⟩,⟨Z1771,(R Z6338 u111 111),Z1771,Z1771⟩,⟨(R u53 Z2756 53),(R Z7481 u52 52),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4338,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u23 Z1186 23),Z5453,(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2013,(R (R Z6878 u110 110) u111 111),Z2013,Z2013⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7722 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4688,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,Z5686,Z1390,Z1390⟩,⟨(R Z2241 u111 111),Z7071,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3441⟩,⟨⟨(R Z651 u79 79),(R (R Z5007 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1566,Z6006,Z1566,Z1566⟩,⟨Z2609,Z7332,Z2609,Z2609⟩,Z3719⟩,⟨⟨(R u4 Z984 4),(R Z5161 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1822 4),Z6474,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2808 53),(R Z7577 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4106 u15 15) u79 79) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),Z5326,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1887 53),Z6630,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u57 Z2922 57),(R Z7650 u52 52),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4414,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 Z1268 121),Z5523,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,(R Z6944 u52 52),Z2083,Z2083⟩,⟨Z3242,(R Z7779 u111 111),Z3242,Z3242⟩⟩,⟨⟨Z493,(R (R Z4937 u15 15) u79 79),Z493,Z493⟩,⟨Z1447,(R Z5753 u106 106),Z1447,Z1447⟩,⟨(R Z2346 u110 110),(R Z7125 u111 111),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3536⟩,⟨⟨(R u1 Z814 1),(R (R Z5035 u15 15) u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z6100 u64 64),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2721 53),(R Z7431 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4144,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1105,(R Z5369 u120 120),Z1105,Z1105⟩,⟨Z1937,(R (R Z6705 u64 64) u111 111),Z1937,Z1937⟩,⟨(R u121 Z2979 121),(R Z7677 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4522,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1317,(R Z5555 u120 120),Z1317,Z1317⟩,⟨Z2143,Z6992,Z2143,Z2143⟩,⟨Z3339,(R (R Z7814 u64 64) u110 110),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4958 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1501 32),(R Z5807 u120 120),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 Z2498 112),Z7176,(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3594⟩,⟨⟨Z897,(R Z5084 u120 120),Z897,Z897⟩,⟨Z1726,Z6246,Z1726,Z1726⟩,⟨(R u117 Z2741 117),(R Z7452 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4300 u120 120),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1127,(R Z5414 u120 120),Z1127,Z1127⟩,⟨Z1981,(R Z6827 u52 52),Z1981,Z1981⟩,⟨(R u121 Z3040 121),(R Z7701 u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4600,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1370,Z5658,Z1370,Z1370⟩,⟨Z2217,(R (R Z7031 u110 110) u111 111),Z2217,Z2217⟩,⟨Z3386,(R (R Z7837 u110 110) u111 111),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4992 u15 15) u79 79) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u78 Z1543 78),(R Z5859 u120 120),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7261 u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3671⟩,⟨⟨Z952,(R Z5128 u106 106),Z952,Z952⟩,⟨Z1789,(R Z6394 u52 52),Z1789,Z1789⟩,⟨(R u53 Z2760 53),(R (R Z7487 u64 64) u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3864⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4354 u120 120),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1197 32),(R Z5471 u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2026,Z6889,Z2026,Z2026⟩,⟨(R (R Z3180 u58 58) u64 64),(R (R Z7728 u52 52) u110 110),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4714 u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1394,Z5700,Z1394,Z1394⟩,⟨(R Z2264 u48 48),Z7087,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3469⟩,⟨⟨(R u78 Z683 78),(R (R (R Z5012 u15 15) u79 79) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z6022 u52 52),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R Z2635 u52 52),(R Z7340 u111 111),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3729⟩,⟨⟨(R u68 Z1004 68),(R Z5168 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1833 4),(R Z6481 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2818 53),(R Z7616 u52 52),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4114 u15 15) u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1069 117),Z5332,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1905 117),Z6654,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2930 121),(R Z7657 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4476 u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u121 Z1276 121),Z5530,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2093 57),(R Z6970 u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3258 u111 111),(R Z7788 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z518 u15 15),(R (R (R Z4942 u15 15) u79 79) u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1470,(R (R Z5764 u106 106) u120 120),Z1470,Z1470⟩,⟨Z2356,Z7139,Z2356,Z2356⟩,Z3543⟩,⟨⟨(R u65 Z845 65),(R (R Z5046 u15 15) u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,(R Z6154 u110 110),Z1659,Z1659⟩,⟨(R u53 Z2725 53),Z7435,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4176 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1113,(R (R Z5378 u106 106) u120 120),Z1113,Z1113⟩,⟨Z1951,Z6725,Z1951,Z1951⟩,⟨(R u60 (R u57 Z3001 57) 60),(R (R Z7684 u64 64) u110 110),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z334,Z4551,Z334,Z334⟩,⟨Z1330,Z5561,Z1330,Z1330⟩,⟨Z2154,(R Z7008 u64 64),Z2154,Z2154⟩,⟨Z3353,(R Z7821 u52 52),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4964 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1507,Z5823,Z1507,Z1507⟩,⟨(R u112 (R (R Z2502 u110 110) u111 111) 112),Z7203,(R u112 (R (R Z2502 u110 110) u111 111) 112),(R u112 (R (R Z2502 u110 110) u111 111) 112)⟩,Z3615⟩,⟨⟨Z905,(R Z5092 u106 106),Z905,Z905⟩,⟨Z1744,Z6294,Z1744,Z1744⟩,⟨(R u117 Z2747 117),(R Z7458 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4312,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u23 Z1137 23),Z5423,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z1992,(R Z6852 u110 110),Z1992,Z1992⟩,⟨(R (R u60 (R Z3075 u58 58) 60) u64 64),Z7707,(R (R u60 (R Z3075 u58 58) 60) u64 64),(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),Z4628,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1375,(R Z5666 u106 106),Z1375,Z1375⟩,⟨Z2225,(R (R Z7036 u52 52) u64 64),Z2225,Z2225⟩,⟨Z3417,(R (R Z7841 u64 64) u111 111),Z3417,Z3417⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4997 u15 15) u79 79),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1548 u96 96),Z5954,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2585 u58 58),(R Z7280 u111 111),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3683⟩,⟨⟨Z967,Z5136,Z967,Z967⟩,⟨Z1805,Z6451,Z1805,Z1805⟩,⟨(R u117 Z2784 117),(R Z7510 u52 52),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4376,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1231 u87 87) u120 120),(R Z5477 u120 120),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2030,(R Z6900 u64 64),Z2030,Z2030⟩,⟨Z3199,Z7735,Z3199,Z3199⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4905 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u60 (R u32 Z1401 32) 60),Z5707,(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨Z2295,Z7110,Z2295,Z2295⟩,Z3475⟩,⟨⟨(R u78 Z690 78),(R (R (R (R Z5017 u15 15) u79 79) u106 106) u120 120),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),Z6034,(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2659,(R Z7361 u64 64),Z2659,Z2659⟩,Z3737⟩,⟨⟨(R u68 Z1012 68),Z5182,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),Z6493,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 (R u23 Z2822 23) 53),Z7635,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩,(R (R Z4060 u15 15) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26365 ok26365)
