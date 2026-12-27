import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s33607 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490133) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 8043699245025388494892) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161584323) (lf 1022421581634715708) (lf 14161584323) (lf 14161584323)) (node (lf 7047274597) (lf 855774095328395300) (lf 7047274597) (lf 7047274597))) (node (node (lf 1646761) (lf 112160789856261) (lf 1646761) (lf 1646761)) (node (lf 90673421238059478307651620) (lf 8486484158687564480566) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14698537163) (lf 6493974566855176880140) (lf 14698537163) (lf 14698537163)) (node (lf 17248936169) (lf 1044936275599802424) (lf 17248936169) (lf 17248936169))) (node (node (lf 3422773267) (lf 1035930177802911802) (lf 3422773267) (lf 3422773267)) (node (lf 11363464594523139899412) (lf 1022425976460066828) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1712273) (lf 846754801445732366) (lf 1712273) (lf 1712273)) (lf 206716105588792)) (node (node (lf 14698143899) (lf 963869286907691060) (lf 14698143899) (lf 14698143899)) (node (lf 11584834534455803985946) (lf 846764697520144416) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 137453651968154) (lf 6789140491931134230550) (lf 137453651968154) (lf 137453651968154)) (lf 3326231))) (node (node (node (lf 1204363) (lf 3424613) (lf 1204363) (lf 1204363)) (node (lf 6912663591) (lf 9371981911925203976236) (lf 6912663591) (lf 6912663591)) (node (lf 1630279) (lf 1022424880303865918) (lf 1630279) (lf 1630279)) (node (lf 909411) (lf 846773493143404592) (lf 909411) (lf 909411))) (node (node (lf 1155085) (lf 139648581034110) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486564) (lf 8412679170193105797178) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114897932) (lf 828739303424589836) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1153052362061512880) (lf 140750105591868) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1237015) (lf 963883579015348302) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 140752723230734) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973254165) (lf 7969930266636251168782) (lf 5973254165) (lf 5973254165)) (lf 1720444884026638398)) (node (node (lf 12684845205) (lf 1026922980225876026) (lf 12684845205) (lf 12684845205)) (node (lf 4094124077) (lf 1022424878559035428) (lf 4094124077) (lf 4094124077)) (node (lf 14564335777) (lf 140747555454998) (lf 14564335777) (lf 14564335777)) (lf 3162407))) (node (node (node (lf 122887) (lf 3424627) (lf 122887) (lf 122887)) (node (lf 3825541157) (lf 7600977391653600460852) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489772093574) (lf 1044959921408114758) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859787) (lf 1153049059767681072) (lf 1859787) (lf 1859787))) (node (node (lf 113810124955787) (lf 918833288956182580) (lf 113810124955787) (lf 113810124955787)) (node (lf 401449) (lf 8486484170782192386124) (lf 401449) (lf 401449)) (node (lf 52232238784527) (lf 1153035863212032012) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023603) (lf 891820484667686980) (lf 2023603) (lf 2023603))) (node (node (lf 7896026205551489900678) (lf 1026940570868416602) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107859607) (lf 1044959918052671508) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511405016791359471638) (lf 6936696429023057936404) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3416479)) (node (node (lf 105014166282391) (lf 1035945572643422294) (lf 105014166282391) (lf 105014166282391)) (node (lf 1040447) (lf 124805710594086) (lf 1040447) (lf 1040447)) (node (lf 1859747) (lf 1153018272367902752) (lf 1859747) (lf 1859747)) (lf 3359035))) (node (node (node (lf 598057) (lf 3506557) (lf 598057) (lf 598057)) (node (lf 368683) (lf 7600896327959819272246) (lf 368683) (lf 368683)) (node (lf 15638012103) (lf 127558583386206) (lf 15638012103) (lf 15638012103)) (node (lf 15906676941) (lf 7969876246530466807864) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436219409) (lf 981884783385329718) (lf 5436219409) (lf 5436219409)) (node (lf 12148170915) (lf 9371981937213971415130) (lf 12148170915) (lf 12148170915)) (node (lf 12396576851988690042896) (lf 1153009475066789902) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800663) (lf 8560262142076933308496) (lf 8523800663) (lf 8523800663))) (node (node (lf 14563877015) (lf 1144040757645852679) (lf 14563877015) (lf 14563877015)) (node (lf 466985) (lf 1022405086678351898) (lf 466985) (lf 466985)) (node (lf 729175) (lf 7010609506107596963860) (lf 729175) (lf 729175)) (lf 3162383)) (node (node (lf 1319057) (lf 7527091331768779194412) (lf 1319057) (lf 1319057)) (node (lf 4228325425) (lf 140754334122032) (lf 4228325425) (lf 4228325425)) (node (lf 9003074083391570215076) (lf 87967239208992) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3162439)))) (node (node (node (node (lf 286731) (lf 3440987) (lf 286731) (lf 286731)) (node (lf 99517413499043) (lf 7896134299634698403884) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 1022425979681292348) (lf 1613893) (lf 1613893)) (node (lf 7047258153) (lf 8560136018197622521894) (lf 7047258153) (lf 7047258153))) (node (node (lf 1812045835) (lf 113260301500423) (lf 1812045835) (lf 1812045835)) (node (lf 103915728511147) (lf 9371981917422762115126) (lf 103915728511147) (lf 103915728511147)) (node (lf 8043708269824413548682) (lf 1153011673955860492) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17248919785) (lf 7969876248729490063420) (lf 17248919785) (lf 17248919785))) (node (node (lf 12013723795) (lf 1144016568389681159) (lf 12013723795) (lf 12013723795)) (node (lf 99517816152213) (lf 124803965763596) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107619411) (lf 855762000700489742) (lf 6107619411) (lf 6107619411)) (lf 2056379)) (node (node (lf 14698111115) (lf 837769596852715574) (lf 14698111115) (lf 14698111115)) (node (lf 105015911211163) (lf 1022425977802244128) (lf 105015911211163) (lf 105015911211163)) (node (lf 761947) (lf 7010591492808599076886) (lf 761947) (lf 761947)) (lf 3277083))) (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 7896026217641687826484) (lf 127005875298467) (lf 127005875298467)) (node (lf 98531217821732469624815622) (lf 1022425980218163268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811051) (lf 855780692398161968) (lf 811051) (lf 811051))) (node (node (lf 81000834017446539126980612) (lf 837764097751072812) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488437388) (lf 8486484160886587736122) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306155323589) (lf 846753701934104588) (lf 130306155323589) (lf 130306155323589)) (node (lf 974899) (lf 891817185998585918) (lf 974899) (lf 974899))) (node (node (lf 10256777044238889312262) (lf 1144027563976278094) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9002857885867424645268) (lf 1022405086275698708) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1531272257321074708) (lf 1153035863346249742) (lf 1531272257321074708) (lf 1531272257321074708)) (lf 9445881521099734106302)) (node (node (lf 12684894349) (lf 963882481047224396) (lf 12684894349) (lf 12684894349)) (node (lf 4094074925) (lf 124805576376356) (lf 4094074925) (lf 4094074925)) (node (lf 14497218720) (lf 846761398515499034) (lf 14497218720) (lf 14497218720)) (lf 3457325))) (node (node (node (lf 1171591) (lf 3408249) (lf 1171591) (lf 1171591)) (node (lf 7046897705) (lf 7896134304032744914996) (lf 7046897705) (lf 7046897705)) (node (lf 5436416071) (lf 124808529166416) (lf 5436416071) (lf 5436416071)) (node (lf 1663147) (lf 7969840217733447778360) (lf 1663147) (lf 1663147))) (node (node (lf 927828394321764486) (lf 1026919680013271092) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318323159184) (lf 8412679181188222074958) (lf 97318323159184) (lf 97318323159184)) (node (lf 131405666967751) (lf 1044912086343974924) (lf 131405666967751) (lf 131405666967751)) (node (lf 1859795) (lf 107758448508996) (lf 1859795) (lf 1859795))) (node (node (lf 2214797335) (lf 1144034160575987717) (lf 2214797335) (lf 2214797335)) (node (lf 135802505322647) (lf 1022407285433204758) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415303) (lf 738671708923527188) (lf 135804250415303) (lf 135804250415303)) (lf 3178761)) (node (node (lf 105014031999119) (lf 1144034162723766362) (lf 105014031999119) (lf 105014031999119)) (node (lf 8523341879) (lf 846773493613166640) (lf 8523341879) (lf 8523341879)) (node (lf 57731139018789) (lf 828750298540867616) (lf 57731139018789) (lf 57731139018789)) (lf 3506491))) (node (node (node (lf 1253511) (lf 3408255) (lf 1253511) (lf 1253511)) (node (lf 11611234467) (lf 9371783759039157452854) (lf 11611234467) (lf 11611234467)) (node (lf 14564335817) (lf 6493893502061884063756) (lf 14564335817) (lf 14564335817)) (node (lf 8523735143) (lf 1153029269094957112) (lf 8523735143) (lf 8523735143))) (node (node (lf 14026940559) (lf 1144014369836744758) (lf 14026940559) (lf 14026940559)) (node (lf 12282388627) (lf 1022398488668962828) (lf 12282388627) (lf 12282388627)) (node (lf 14027448525) (lf 7305658328797149446158) (lf 14027448525) (lf 14027448525)) (node (lf 7986667575) (lf 140751447769168) (lf 7986667575) (lf 7986667575))) (node (node (lf 12416458905) (lf 837764099294576684) (lf 12416458905) (lf 12416458905)) (node (lf 833265998702641304) (lf 846761398985261082) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14564384921) (lf 846758100114833428) (lf 14564384921) (lf 14564384921)) (lf 3326223)) (node (node (lf 11208532131) (lf 8412535047308448284716) (lf 11208532131) (lf 11208532131)) (node (lf 4094107681) (lf 1022421581366280248) (lf 4094107681) (lf 4094107681)) (node (lf 108203214782563847118798886) (lf 1153012775078117412) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3293511)))) (node (node (node (node (lf 1138821) (lf 3211615) (lf 1138821) (lf 1138821)) (node (lf 125905692598437) (lf 8043744281021662281772) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 103360737542204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257833) (lf 1153030367398641702) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403029131) (lf 119857371717722) (lf 10403029131) (lf 10403029131)) (node (lf 97318390243469) (lf 8412634134196832010298) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388872717) (lf 7010555458514021908492) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248886993) (lf 1153030368875036732) (lf 17248886993) (lf 17248886993))) (node (node (lf 7748434236364146507923) (lf 981896878013235276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 1022405085873045518) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569923) (lf 7674728318260832927758) (lf 14698569923) (lf 14698569923)) (lf 25502122044)) (node (node (lf 102815008776331) (lf 981884784928833590) (lf 102815008776331) (lf 102815008776331)) (node (lf 9224218816401005428890) (lf 124805307940896) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451415) (lf 828744801116946454) (lf 69825364451415) (lf 69825364451415)) (lf 3277089))) (node (node (node (lf 106501) (lf 3342697) (lf 106501) (lf 106501)) (node (lf 1035927981128999046) (lf 9371765743541136310324) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 127007486189767) (lf 124807723843652) (lf 127007486189767) (lf 127007486189767)) (node (lf 1941731) (lf 1153030368069730352) (lf 1941731) (lf 1941731))) (node (node (lf 13758472331) (lf 1026915282100977708) (lf 13758472331) (lf 13758472331)) (node (lf 7449485351) (lf 9371981919621785370682) (lf 7449485351) (lf 7449485351)) (node (lf 8707800064226900869260) (lf 882782499087351820) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1666396739890462770) (lf 972881979291402302) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118209782161559) (lf 981902375571374166) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638307581975) (lf 1022418280415428628) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587159) (lf 140747018567694) (lf 48934106587159) (lf 48934106587159)) (lf 2105599)) (node (node (lf 103364831690900) (lf 1144026466142371916) (lf 103364831690900) (lf 103364831690900)) (node (lf 12685058221) (lf 846767996055027750) (lf 12685058221) (lf 12685058221)) (node (lf 140751985574048) (lf 6789140497428692369440) (lf 140751985574048) (lf 140751985574048)) (lf 3162419))) (node (node (node (lf 139271) (lf 3539321) (lf 139271) (lf 139271)) (node (lf 15637749927) (lf 9371909858729212428340) (lf 15637749927) (lf 15637749927)) (node (lf 5973286981) (lf 124809066037336) (lf 5973286981) (lf 5973286981)) (node (lf 7315693645) (lf 7231979461982978293816) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731791) (lf 1144013270325116980) (lf 2214731791) (lf 2214731791)) (node (lf 3959873587) (lf 9371972923417646891086) (lf 3959873587) (lf 3959873587)) (node (lf 131405532684431) (lf 666610816484802574) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443547829) (lf 936857580318883910) (lf 16443547829) (lf 16443547829))) (node (node (lf 3825410069) (lf 1035953265466703877) (lf 3825410069) (lf 3825410069)) (node (lf 9076626847213796245654) (lf 846759199962005526) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804116066455) (lf 6936804515414115024916) (lf 135804116066455) (lf 135804116066455)) (lf 3293449)) (node (node (lf 855771900802154638) (lf 6715425585324827770924) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 140200551833759) (lf 1022425978875985968) (lf 140200551833759) (lf 140200551833759)) (node (lf 130307766132933) (lf 846764697184600096) (lf 130307766132933) (lf 130307766132933)) (lf 3408193))) (node (node (node (lf 1253509) (lf 3539327) (lf 1253509) (lf 1253509)) (node (lf 12550758539) (lf 9371864823832450269238) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 8559928838321111941132) (lf 5302231115) (lf 5302231115)) (node (lf 1040495) (lf 1153030368606601272) (lf 1040495) (lf 1040495))) (node (node (lf 11879587985) (lf 918836587625283642) (lf 11879587985) (lf 11879587985)) (node (lf 31339638579221) (lf 1022407284762116108) (lf 31339638579221) (lf 31339638579221)) (node (lf 1712335) (lf 1153018271159943182) (lf 1712335) (lf 1712335)) (node (lf 16577781975) (lf 17180639324) (lf 16577781975) (lf 16577781975))) (node (node (lf 50031738707979) (lf 981879287370694700) (lf 50031738707979) (lf 50031738707979)) (node (lf 101717040758936) (lf 1022435873004388378) (lf 101717040758936) (lf 101717040758936)) (node (lf 52233044189211) (lf 882786897133862932) (lf 52233044189211) (lf 52233044189211)) (lf 3277077)) (node (node (lf 8338730055520019054755) (lf 7600896322462261133356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1441185969646010400) (lf 1022431476971077688) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 135805324288167) (lf 7010591500505180471332) (lf 135805324288167) (lf 135805324288167)) (lf 3178833)))) (node (node (node (node (lf 1138823) (lf 3342687) (lf 1138823) (lf 1138823)) (node (lf 8412490009117514285188) (lf 8486484153190006341676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412634141899923931268) (lf 1044959920737026108) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 909421) (lf 140748629196838) (lf 909421) (lf 909421))) (node (node (lf 11476787339) (lf 126454441500774) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 8412643141396086767674) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 7231952416195958210572) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1153052362330144976) (lf 1153040264479834172) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 10268876947) (lf 1144026463994478597) (lf 10268876947) (lf 10268876947)) (node (lf 134702859460773) (lf 1022424877082640398) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973368853) (lf 7969885230639977381902) (lf 5973368853) (lf 5973368853)) (lf 2089087)) (node (node (lf 10805797013) (lf 918836589168787514) (lf 10805797013) (lf 10805797013)) (node (lf 4094124077) (lf 1022418281489170468) (lf 4094124077) (lf 4094124077)) (node (lf 1576329145188302934) (lf 855766398747000854) (lf 1576329145188302934) (lf 1576329145188302934)) (lf 3195173))) (node (node (node (lf 1155205) (lf 3285391) (lf 1155205) (lf 1155205)) (node (lf 3288670247) (lf 8043618184630142189620) (lf 3288670247) (lf 3288670247)) (node (lf 127008023109831) (lf 1022431477910601798) (lf 127008023109831) (lf 127008023109831)) (node (lf 1958115) (lf 1153040263674527792) (lf 1958115) (lf 1958115))) (node (node (lf 7527046280383705464964) (lf 1144008871808172039) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142328850567661961254) (lf 8412679180088710447180) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 1695823) (lf 7969930265536739541004) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 1044939574134669374) (lf 2007251) (lf 2007251))) (node (node (lf 118209782210711) (lf 1035945571099918422) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107957911) (lf 1022431474555158548) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 5903633724897170210836) (lf 48934106488855) (lf 48934106488855)) (lf 3227907)) (node (node (lf 88521357615255) (lf 1035941174596911182) (lf 88521357615255) (lf 88521357615255)) (node (lf 516155) (lf 1022425978204897318) (lf 516155) (lf 516155)) (node (lf 811043) (lf 1153012774809681952) (lf 811043) (lf 811043)) (lf 3522869))) (node (node (node (lf 335889) (lf 3391869) (lf 335889) (lf 335889)) (node (lf 12416589993) (lf 8486529193584326639668) (lf 12416589993) (lf 12416589993)) (node (lf 7047159881) (lf 127558583386204) (lf 7047159881) (lf 7047159881)) (node (lf 7315497005) (lf 855785090578890808) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473613) (lf 837769595309211702) (lf 3288473613) (lf 3288473613)) (node (lf 3959840787) (lf 9371972927815693402198) (lf 3959840787) (lf 3959840787)) (node (lf 1071971074416656526) (lf 1153003977508569102) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 974951) (lf 140750776664134) (lf 974951) (lf 974951))) (node (node (lf 5973155865) (lf 1144039658134208519) (lf 5973155865) (lf 5973155865)) (node (lf 31339772813353) (lf 1022435872735952918) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076770979996205891734) (lf 7969822183543728963604) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244301)) (node (node (lf 10805829785) (lf 8043591158634331406380) (lf 10805829785) (lf 10805829785)) (node (lf 139650796044446) (lf 124806381682736) (lf 139650796044446) (lf 139650796044446)) (node (lf 9003074085041039229124) (lf 7305793446681575456800) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3195205))) (node (node (node (lf 1384593) (lf 98966650789940) (lf 1384593) (lf 1384593)) (node (lf 33538393350181) (lf 8043744286519220420662) (lf 33538393350181) (lf 33538393350181)) (node (lf 13758980291) (lf 7969660049559096819724) (lf 13758980291) (lf 13758980291)) (node (lf 1958095) (lf 972878680756518968) (lf 1958095) (lf 1958095))) (node (node (lf 1543675923) (lf 981886982274367546) (lf 1543675923) (lf 1543675923)) (node (lf 31339638464533) (lf 846753702403866636) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432137) (lf 7674674275065304383502) (lf 14027432137) (lf 14027432137)) (lf 7986683961)) (node (node (lf 1270064576834265098) (lf 819754098831573044) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 33539064487963) (lf 1022408385615937568) (lf 33539064487963) (lf 33539064487963)) (node (lf 12765561280206010400794) (lf 936830092662407188) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3211543)) (node (node (lf 55528357437477) (lf 8486340038001930223660) (lf 55528357437477) (lf 55528357437477)) (node (lf 1597507) (lf 1044959920468590648) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 7010609514903689986084) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342673))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 90119) (lf 90119)) (node (lf 88255274414891845003001860) (lf 8412634126500250615852) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624729795) (lf 882808887701962812) (lf 13624729795) (lf 13624729795)) (node (lf 7047274569) (lf 792724800056721446) (lf 7047274569) (lf 7047274569))) (node (node (lf 7379454317793767374980) (lf 112160789856263) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 90673421238059478307651596) (lf 9371927874227233570870) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13893197963) (lf 6789122472035066576908) (lf 13893197963) (lf 13893197963)) (node (lf 17248936145) (lf 140749837156408) (lf 17248936145) (lf 17248936145))) (node (node (lf 10134659219) (lf 1035930177937129530) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 1022431474018287628) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728595) (lf 1153024868229808142) (lf 1728595) (lf 1728595)) (lf 206715166064696)) (node (node (lf 12550627475) (lf 981883685417205812) (lf 12550627475) (lf 12550627475)) (node (lf 11584825526706189451290) (lf 1022420480244023328) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1126020317460381850) (lf 6936714444521079078934) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162395))) (node (node (node (lf 1335435) (lf 3457381) (lf 1335435) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 6863008549512073887796) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687948871) (lf 1022431477373730878) (lf 56630687948871) (lf 56630687948871)) (node (lf 909387) (lf 846773493277622320) (lf 909387) (lf 909387))) (node (node (lf 42334217707533) (lf 810742499852582956) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707655931444491223180) (lf 8486466146488078221370) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912724082885) (lf 828739303558807564) (lf 114912724082885) (lf 114912724082885)) (node (lf 1153051262549885104) (lf 1153049060572987452) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 10256632912558071889926) (lf 981897977524863054) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9002857885867424759956) (lf 140754333843470) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241689621) (lf 936826793993306126) (lf 6241689621) (lf 6241689621)) (lf 14093884494345342271550)) (node (node (lf 12684845197) (lf 1035930179480633402) (lf 12684845197) (lf 12684845197)) (node (lf 4094074925) (lf 1022425978070679588) (lf 4094074925) (lf 4094074925)) (node (lf 17248755873) (lf 1153018271965249562) (lf 17248755873) (lf 17248755873)) (lf 3211559))) (node (node (node (lf 188423) (lf 3539315) (lf 188423) (lf 188423)) (node (lf 7046766629) (lf 7896125296833490157620) (lf 7046766629) (lf 7046766629)) (node (lf 8486466157489704943750) (lf 140752723689542) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859755) (lf 7010609525898806263864) (lf 1859755) (lf 1859755))) (node (node (lf 711647915559436422) (lf 918833289090400308) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 401425) (lf 9371927886321861476428) (lf 401425) (lf 401425)) (node (lf 52232104501263) (lf 972854491634925580) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056419) (lf 8560181070686570725444) (lf 2056419) (lf 2056419))) (node (node (lf 7896026205551422750854) (lf 1035947767908483077) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 135802102669463) (lf 140752723279892) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038389123694614) (lf 720657310548230164) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3514795)) (node (node (lf 87421577519247) (lf 1144031963700510806) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228341815) (lf 1044959919260631078) (lf 4228341815) (lf 4228341815)) (node (lf 1876069) (lf 6936804522011184791584) (lf 1876069) (lf 1876069)) (lf 3391803))) (node (node (node (lf 79791760605869320014184452) (lf 3539325) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 8043618185729653817398) (lf 3959791659) (lf 3959791659)) (node (lf 14027399365) (lf 17181728862) (lf 14027399365) (lf 14027399365)) (node (lf 15906676909) (lf 882806688208945208) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956877) (lf 1026920777309929477) (lf 9731956877) (lf 9731956877)) (node (lf 12148170899) (lf 9371981942711529554020) (lf 12148170899) (lf 12148170899)) (node (lf 12396576851988690042896) (lf 6789140487533087719438) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523800631) (lf 114355518275664) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805780629) (lf 1144040758250029158) (lf 10805780629) (lf 10805780629)) (node (lf 466969) (lf 1022408385213284378) (lf 466969) (lf 466969)) (node (lf 729161) (lf 7231970434992514236436) (lf 729161) (lf 729161)) (lf 3211535)) (node (node (lf 1335331) (lf 7600878308063751618604) (lf 1335331) (lf 1335331)) (node (lf 4228325409) (lf 846777891659677752) (lf 4228325409) (lf 4228325409)) (node (lf 1892455) (lf 140748226527264) (lf 1892455) (lf 1892455)) (lf 3211591)))) (node (node (node (node (lf 548875) (lf 3473755) (lf 548875) (lf 548875)) (node (lf 125905692565667) (lf 8043708252224643252268) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167947843) (lf 936852083230507068) (lf 5167947843) (lf 5167947843)) (node (lf 13282128667113555558440) (lf 1153024869840420902) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1812062219) (lf 113260301967438) (lf 1812062219) (lf 1812062219)) (node (lf 97318390292621) (lf 7600977394952135344186) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 6789149493632830849036) (lf 1679437) (lf 1679437)) (node (lf 17248919761) (lf 882808887232200764) (lf 17248919761) (lf 17248919761))) (node (node (lf 14161207443) (lf 1144016568994218042) (lf 14161207443) (lf 14161207443)) (node (lf 103916265447589) (lf 1044959917515800588) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698602707) (lf 855762000834707470) (lf 14698602707) (lf 14698602707)) (lf 7315628093)) (node (node (lf 14698373275) (lf 918834390145531958) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029098) (lf 1022431475360464928) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241869901) (lf 7305739397988488773654) (lf 6241869901) (lf 6241869901)) (lf 3178785))) (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (node (lf 819747502366670982) (lf 8043600170231632674868) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 98531217821735768226848774) (lf 1022431477776384068) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 614443) (lf 1153025970023153712) (lf 614443) (lf 614443))) (node (node (lf 9887797121270128132100) (lf 918828890909671468) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3288686631) (lf 9371927876426256826426) (lf 3288686631) (lf 3288686631)) (node (lf 114912724033677) (lf 846753702068322316) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 891817186132803646) (lf 811091) (lf 811091))) (node (node (lf 10256777044238822162438) (lf 1144027563506122759) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1499191) (lf 1022407285298987028) (lf 1499191) (lf 1499191)) (node (lf 1531274456344330260) (lf 972855591146553358) (lf 1531274456344330260) (lf 1531274456344330260)) (lf 1153061709118619838)) (node (node (lf 12684796045) (lf 981896879556739148) (lf 12684796045) (lf 12684796045)) (node (lf 103916399665325) (lf 1044959919126413348) (lf 103916399665325) (lf 103916399665325)) (node (lf 17181638816) (lf 1153024869035114522) (lf 17181638816) (lf 17181638816)) (lf 3522861))) (node (node (node (lf 1237127) (lf 3424633) (lf 1237127) (lf 1237127)) (node (lf 11342766245) (lf 8043708256622689763380) (lf 11342766245) (lf 11342766245)) (node (lf 5973286983) (lf 1044959922079203408) (lf 5973286983) (lf 5973286983)) (node (lf 9224444023323630321834) (lf 846777891189915704) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 927828394254614662) (lf 1035926877187244037) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466419) (lf 9371909873022863589454) (lf 1466419) (lf 1466419)) (node (lf 114912858267791) (lf 140746884349964) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859763) (lf 140750642446404) (lf 1859763) (lf 1859763))) (node (node (lf 3825410071) (lf 1144034161046044762) (lf 3825410071) (lf 3825410071)) (node (lf 135801968320663) (lf 1022408384944848918) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 8560027921910960783380) (lf 119311441649815) (lf 119311441649815)) (lf 3211529)) (node (node (lf 720663361889681550) (lf 1035953269224816740) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 105015911309471) (lf 1022420481317765168) (lf 105015911309471) (lf 105015911309471)) (node (lf 13134568226422340206660) (lf 828750298675085344) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3522875))) (node (node (node (lf 1384583) (lf 3441023) (lf 1384583) (lf 1384583)) (node (lf 12550774955) (lf 7896125297933001785398) (lf 12550774955) (lf 12550774955)) (node (lf 15638077641) (lf 6789041407241773760524) (lf 15638077641) (lf 15638077641)) (node (lf 7449927759) (lf 7674737348549831868472) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805715085) (lf 1144014369366392839) (lf 10805715085) (lf 10805715085)) (node (lf 12550824099) (lf 1022399588180606988) (lf 12550824099) (lf 12550824099)) (node (lf 14027448525) (lf 747675609643401230) (lf 14027448525) (lf 14027448525)) (node (lf 17114783975) (lf 1044953867785830488) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563942553) (lf 918828892587393068) (lf 14563942553) (lf 14563942553)) (node (lf 101717040857256) (lf 1022421579353014298) (lf 101717040857256) (lf 101717040857256)) (node (lf 119311374549144) (lf 1153024868632461332) (lf 119311374549144) (lf 119311374549144)) (lf 3178773)) (node (node (lf 12013838499) (lf 8486322023603420708908) (lf 12013838499) (lf 12013838499)) (node (lf 4094042145) (lf 1130507972423172152) (lf 4094042145) (lf 4094042145)) (node (lf 108203214782563297027211302) (lf 6789194542823244169252) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3244383) (lf 1204357) (lf 1204357)) (node (lf 125906229469349) (lf 8412679162496524402732) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840311491) (lf 124807186972732) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638241481) (lf 972868785286086694) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476770955) (lf 119857371365383) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 8486421110491804434490) (lf 130304007577765) (lf 130304007577765)) (node (lf 59929625501773) (lf 792710506539778060) (lf 59929625501773) (lf 59929625501773)) (node (lf 17248886961) (lf 936852082760745020) (lf 17248886961) (lf 17248886961))) (node (node (lf 1220629) (lf 1026932874152804428) (lf 1220629) (lf 1220629)) (node (lf 134702591025317) (lf 1022413881966198798) (lf 134702591025317) (lf 134702591025317)) (node (lf 14698569875) (lf 882783598598979598) (lf 14698569875) (lf 14698569875)) (lf 208914457788476)) (node (node (lf 120407194820747) (lf 1026920781202620470) (lf 120407194820747) (lf 120407194820747)) (node (lf 9224227823600260169882) (lf 1044959918857977888) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451407) (lf 1153022669743390742) (lf 69825364451407) (lf 69825364451407)) (lf 3293473))) (node (node (node (lf 172037) (lf 3359083) (lf 172037) (lf 172037)) (node (lf 1035927981061849222) (lf 7527109350565335220276) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 127008023060679) (lf 124807723860036) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056429) (lf 1153035865627951152) (lf 2056429) (lf 2056429))) (node (node (lf 11611021453) (lf 1035922479140667397) (lf 11611021453) (lf 11611021453)) (node (lf 4228259855) (lf 8043708269816829296716) (lf 4228259855) (lf 4228259855)) (node (lf 1062963875027697804) (lf 1153029266142167052) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023669) (lf 972881979425620030) (lf 2023669) (lf 2023669))) (node (node (lf 100615985488019) (lf 1026938369496236039) (lf 100615985488019) (lf 100615985488019)) (node (lf 93696104730989123407855654) (lf 846758100450377748) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232775721031) (lf 1044913185855619086) (lf 52232775721031) (lf 52232775721031)) (lf 3162371)) (node (node (lf 103364831690892) (lf 963883580558852174) (lf 103364831690892) (lf 103364831690892)) (node (lf 103916332548268) (lf 1022420480646676518) (lf 103916332548268) (lf 103916332548268)) (node (lf 827491) (lf 6936714450018637217824) (lf 827491) (lf 827491)) (lf 3195187))) (node (node (node (lf 204807) (lf 3187075) (lf 204807) (lf 204807)) (node (lf 11879653541) (lf 8412697181293080428596) (lf 11879653541) (lf 11879653541)) (node (lf 7047028805) (lf 1044959922616074328) (lf 7047028805) (lf 7047028805)) (node (lf 7315693613) (lf 7674701319752812838968) (lf 7315693613) (lf 7315693613))) (node (node (lf 3288473615) (lf 1144013269854748679) (lf 3288473615) (lf 3288473615)) (node (lf 3691405347) (lf 9371981930616901648462) (lf 3691405347) (lf 3691405347)) (node (lf 1071971074416656582) (lf 1153002877996924942) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 16443539636) (lf 1153035867104346182) (lf 16443539636) (lf 16443539636))) (node (node (lf 5972893717) (lf 1035953267547095140) (lf 5972893717) (lf 5972893717)) (node (lf 9076653868811560468630) (lf 1022424877619511318) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108004270019068102) (lf 7010591491709087449108) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3326217)) (node (node (lf 855771350710796430) (lf 6862999537914772619308) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 105015844192414) (lf 1022431476434206768) (lf 105015844192414) (lf 105015844192414)) (node (lf 134705812644037) (lf 1153024869437767712) (lf 134705812644037) (lf 134705812644037)) (lf 3522881))) (node (node (node (lf 1384581) (lf 94566925828103) (lf 1384581) (lf 1384581)) (node (lf 837764100167843978) (lf 8043708257722201391158) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107537483) (lf 1152999579327774732) (lf 6107537483) (lf 6107537483)) (node (lf 909391) (lf 7969930289725995352120) (lf 909391) (lf 909391))) (node (node (lf 14027071633) (lf 927843786745823290) (lf 14027071633) (lf 14027071633)) (node (lf 29140480991253) (lf 1022408384273760268) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448465) (lf 6936804512115580141582) (lf 14027448465) (lf 14027448465)) (node (lf 16577781943) (lf 140753058463836) (lf 16577781943) (lf 16577781943))) (node (node (lf 1270046982567772170) (lf 1026915283644481580) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 101716906541208) (lf 124804905271322) (lf 101716906541208) (lf 101716906541208)) (node (lf 52232909840411) (lf 891794096388620308) (lf 52232909840411) (lf 52232909840411)) (lf 3293461)) (node (node (lf 1351717) (lf 7896044227642150830124) (lf 1351717) (lf 1351717)) (node (lf 1441185969645944864) (lf 101161714286648) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 128108608413863) (lf 7231952429390097743908) (lf 128108608413863) (lf 128108608413863)) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 8412526037914533249156) (lf 9371927868729675431980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1026930679425286276) (lf 140750105632828) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893027) (lf 828759094633889840) (lf 893027) (lf 893027))) (node (node (lf 13624270987) (lf 139648580960261) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 8486430117691059191866) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 7305739392490930634764) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1153052362330144944) (lf 103360401997884) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 12147925139) (lf 1144026464464650316) (lf 12147925139) (lf 12147925139)) (node (lf 134702859460757) (lf 1022431474152505358) (lf 134702859460757) (lf 134702859460757)) (node (lf 6241804309) (lf 891790797719519246) (lf 6241804309) (lf 6241804309)) (lf 1720444884563640414)) (node (node (lf 10805797005) (lf 927843788423544890) (lf 10805797005) (lf 10805797005)) (node (lf 499771) (lf 846766896543399972) (lf 499771) (lf 499771)) (node (lf 1576329145188302926) (lf 891795195900248086) (lf 1576329145188302926) (lf 1576329145188302926)) (lf 3227941))) (node (node (node (lf 1220741) (lf 3482023) (lf 1220741) (lf 1220741)) (node (lf 3825541159) (lf 8412553066105004310580) (lf 3825541159) (lf 3825541159)) (node (lf 7896134315035445444742) (lf 1022435875957178438) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056431) (lf 96763332231216) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 1144008872412823596) (lf 1171471) (lf 1171471)) (node (lf 11142328850567661961230) (lf 8486466156383682871372) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 52232238784583) (lf 936825694481678348) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007219) (lf 140750239793214) (lf 2007219) (lf 2007219))) (node (node (lf 6715326495144419672198) (lf 1144031962022789206) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091751) (lf 1022435872601735188) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 6789077440436839301140) (lf 52232641372183) (lf 52232641372183)) (lf 3260675)) (node (node (lf 88521357615247) (lf 1144027565653999694) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341883) (lf 1022431475763118118) (lf 8523341883) (lf 8523341883)) (node (lf 1876195) (lf 6789194540624220913696) (lf 1876195) (lf 1876195)) (lf 3408183))) (node (node (node (lf 598033) (lf 3416479) (lf 598033) (lf 598033)) (node (lf 15637815465) (lf 9371972909123995729972) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 17180680284) (lf 13490512069) (lf 13490512069)) (node (lf 1941733) (lf 8560145035292481929272) (lf 1941733) (lf 1941733))) (node (node (lf 5435957261) (lf 918834388467810358) (lf 5435957261) (lf 5435957261)) (node (lf 92484965266054652776169490) (lf 9371981935014948159574) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1071971074416623758) (lf 1153006176531857422) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 974935) (lf 140750776680518) (lf 974935) (lf 974935))) (node (node (lf 10268893333) (lf 1144039658738401380) (lf 10268893333) (lf 10268893333)) (node (lf 3825655861) (lf 124804636835862) (lf 3825655861) (lf 3825655861)) (node (lf 1108004270018969750) (lf 828743701471100948) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3260685)) (node (node (lf 10805829777) (lf 8412526040109193527340) (lf 10805829777) (lf 10805829777)) (node (lf 139650796011678) (lf 1044959919931719728) (lf 139650796011678) (lf 139650796011678)) (node (lf 9003074085041039229092) (lf 8560172043696106668064) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227973))) (node (node (node (lf 1646737) (lf 100066162434102) (lf 1646737) (lf 1646737)) (node (lf 26941055082509) (lf 8412679167994082541622) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698520779) (lf 8559955859918876213260) (lf 14698520779) (lf 14698520779)) (node (lf 17114718439) (lf 972878680890736696) (lf 17114718439) (lf 17114718439))) (node (node (lf 1812111379) (lf 981886982408585274) (lf 1812111379) (lf 1812111379)) (node (lf 33538661720085) (lf 1022420478901846028) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712333) (lf 828740403070435342) (lf 1712333) (lf 1712333)) (lf 7047159865)) (node (node (lf 10671579283) (lf 837768497341087796) (lf 10671579283) (lf 10671579283)) (node (lf 33539064422427) (lf 1022413883174158368) (lf 33539064422427) (lf 33539064422427)) (node (lf 12765570287405265141786) (lf 8560226080294565445652) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227927)) (node (node (lf 55528894308389) (lf 9371783753541599313964) (lf 55528894308389) (lf 55528894308389)) (node (lf 4765294659) (lf 140749837197368) (lf 4765294659) (lf 4765294659)) (node (lf 9076843046387410583718) (lf 846766896073637924) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391829))))) (node (node (node (node (node (lf 155655) (lf 3359067) (lf 155655) (lf 155655)) (node (lf 99517145063587) (lf 8486421102795223040044) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161600707) (lf 1022424880169648188) (lf 14161600707) (lf 14161600707)) (node (lf 7047274537) (lf 1153018272770555942) (lf 7047274537) (lf 7047274537))) (node (node (lf 1138699) (lf 112160790339660) (lf 1138699) (lf 1138699)) (node (lf 90673421238057828838834188) (lf 8486529194683838267446) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698504387) (lf 7010483400919983849484) (lf 14698504387) (lf 14698504387)) (node (lf 17248936113) (lf 855787289467928636) (lf 17248936113) (lf 17248936113))) (node (node (lf 10403094675) (lf 1144016568389681157) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 1022435872064864268) (lf 101716973740181) (lf 101716973740181)) (node (lf 712787) (lf 7305766415188206534670) (lf 712787) (lf 712787)) (lf 2089211)) (node (node (lf 14698111123) (lf 1035926880945750068) (lf 14698111123) (lf 14698111123)) (node (lf 105016045559963) (lf 1022421579755667488) (lf 105016045559963) (lf 105016045559963)) (node (lf 1126020317460381850) (lf 1153018271696814102) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3195163))) (node (node (node (lf 1597579) (lf 3506533) (lf 1597579) (lf 1597579)) (node (lf 100616656707747) (lf 7527091336166825705524) (lf 100616656707747) (lf 100616656707747)) (node (lf 98530627489893313900199942) (lf 138001460723774) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909355) (lf 1153024870511509552) (lf 909355) (lf 909355))) (node (node (lf 9887652990688889487364) (lf 810742499986800684) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486540) (lf 9371909862027747311674) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 8560117989505461846028) (lf 114912724082829) (lf 114912724082829)) (node (lf 974947) (lf 882809986878046270) (lf 974947) (lf 974947))) (node (node (lf 10256777027746147745798) (lf 1035941170838618117) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9002839869819446395028) (lf 1022399588717477908) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1531274456747098180) (lf 936826794127523854) (lf 1531274456747098180) (lf 1531274456747098180)) (lf 140204310388927)) (node (node (lf 10805747853) (lf 1144016570537721914) (lf 10805747853) (lf 10805747853)) (node (lf 499765) (lf 1022431475628900388) (lf 499765) (lf 499765)) (node (lf 17248690337) (lf 828747000005984282) (lf 17248690337) (lf 17248690337)) (lf 3309863))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 3825606697) (lf 8043699249423435006004) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 1022435876628267088) (lf 1646665) (lf 1646665)) (node (lf 2056395) (lf 7231970454783723536440) (lf 2056395) (lf 2056395))) (node (node (lf 7600770206283894702214) (lf 963869285229969460) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879686313) (lf 9371972922318135263308) (lf 11879686313) (lf 11879686313)) (node (lf 114912858300615) (lf 8560262104693537964044) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056403) (lf 936856480941473860) (lf 2056403) (lf 2056403))) (node (node (lf 1253401) (lf 1035947769988956250) (lf 1253401) (lf 1253401)) (node (lf 100617327796375) (lf 1022401787874983958) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 6789140490831622602772) (lf 119311441748167) (lf 119311441748167)) (lf 3547567)) (node (node (lf 105014032031895) (lf 1026940572411920474) (lf 105014032031895) (lf 105014032031895)) (node (lf 69823216705591) (lf 140752723427366) (lf 69823216705591) (lf 69823216705591)) (node (lf 59930430971973) (lf 7010591498306157215776) (lf 59930430971973) (lf 59930430971973)) (lf 3440955))) (node (node (node (lf 1106053) (lf 3359103) (lf 1106053) (lf 1106053)) (node (lf 483371) (lf 8412553067204515938358) (lf 483371) (lf 483371)) (node (lf 14564270277) (lf 140753059471464) (lf 14564270277) (lf 14564270277)) (node (lf 15906480301) (lf 882806688343162936) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715087) (lf 1026920779524898870) (lf 10805715087) (lf 10805715087)) (node (lf 12550856883) (lf 138001326563388) (lf 12550856883) (lf 12550856883)) (node (lf 1513254010252492816) (lf 1153011674090078222) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986798679) (lf 1044949469739319376) (lf 7986798679) (lf 7986798679))) (node (node (lf 12416393365) (lf 810742501530304556) (lf 12416393365) (lf 12416393365)) (node (lf 101717107974313) (lf 1022413882771505178) (lf 101717107974313) (lf 101717107974313)) (node (lf 729113) (lf 7969840197942238478356) (lf 729113) (lf 729113)) (lf 3244303)) (node (node (lf 2617548835) (lf 7896026213243641315372) (lf 2617548835) (lf 2617548835)) (node (lf 4228259873) (lf 1022420481854636088) (lf 4228259873) (lf 4228259873)) (node (lf 57731273252903) (lf 140748226543648) (lf 57731273252903) (lf 57731273252903)) (lf 3227975)))) (node (node (node (node (lf 286739) (lf 3490139) (lf 286739) (lf 286739)) (node (lf 125906229436579) (lf 8412643133699505373228) (lf 125906229436579) (lf 125906229436579)) (node (lf 6778593349) (lf 1022431477239513148) (lf 6778593349) (lf 6778593349)) (node (lf 15638257893) (lf 855775194840023078) (lf 15638257893) (lf 15638257893))) (node (node (lf 2885804043) (lf 117658348478550) (lf 2885804043) (lf 2885804043)) (node (lf 103915460059277) (lf 7896125300132025040954) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132727140427) (lf 7674593209172499939340) (lf 51132727140427) (lf 51132727140427)) (node (lf 17248919729) (lf 882808887366418492) (lf 17248919729) (lf 17248919729))) (node (node (lf 12013756563) (lf 963882479503720524) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447573) (lf 140752723214348) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134467) (lf 1153025967741452302) (lf 14430134467) (lf 14430134467)) (lf 25502253148)) (node (node (lf 102815008776339) (lf 927841589400289334) (lf 102815008776339) (lf 102815008776339)) (node (lf 9224227824150620029082) (lf 1022435873407041568) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 761933) (lf 7969822184643240591382) (lf 761933) (lf 761933)) (lf 3211553))) (node (node (node (lf 7158066364012550996100) (lf 3260777) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035920284480454790) (lf 8412535051706494795828) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217821735768159698950) (lf 1022435875822960708) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355938164704931299370) (lf 882802290296651824) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 9887797121270329483268) (lf 981879285692973100) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 4228259879) (lf 8486529196882861523002) (lf 4228259879) (lf 4228259879)) (node (lf 1062963875027697860) (lf 1153024868095590412) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 811059) (lf 936853182272372798) (lf 811059) (lf 811059))) (node (node (lf 100615985504407) (lf 1144027564110495822) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772698647) (lf 1022408384810631188) (lf 31339772698647) (lf 31339772698647)) (node (lf 1531274456746983444) (lf 1153040261392826382) (lf 1531274456746983444) (lf 1531274456746983444)) (lf 1153061709118554302)) (node (node (lf 846764701211852940) (lf 1026932875830526028) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12685107381) (lf 140752723410980) (lf 12685107381) (lf 12685107381)) (node (lf 17181573280) (lf 140747823874074) (lf 17181573280) (lf 17181573280)) (lf 3408175))) (node (node (node (lf 1368199) (lf 3449251) (lf 1368199) (lf 1368199)) (node (lf 11879653543) (lf 9371873829932193398836) (lf 11879653543) (lf 11879653543)) (node (lf 7047028807) (lf 140752723771472) (lf 7047028807) (lf 7047028807)) (node (lf 1941613) (lf 846777891324133432) (lf 1941613) (lf 1941613))) (node (node (lf 1187857) (lf 1035926879268028468) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 8486484171881704013902) (lf 3691421747) (lf 3691421747)) (node (lf 131405666967695) (lf 7674512145478718750734) (lf 131405666967695) (lf 131405666967695)) (node (lf 1728691) (lf 140750642462788) (lf 1728691) (lf 1728691))) (node (node (lf 5972893719) (lf 1144034160575987719) (lf 5972893719) (lf 5972893719)) (node (lf 9076653869361651925158) (lf 1022413882503069718) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415255) (lf 7010555462912068419604) (lf 135804250415255) (lf 135804250415255)) (lf 3227913)) (node (node (lf 855771900802187414) (lf 1144039660281905252) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 140200551866551) (lf 1022421580829409328) (lf 140200551866551) (lf 140200551866551)) (node (lf 13134568226422340206628) (lf 1153022670414479392) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3350935))) (node (node (node (lf 1646727) (lf 3473791) (lf 1646727) (lf 1646727)) (node (lf 11611234443) (lf 8043699250522946633782) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 7969633027961332547596) (lf 15638143177) (lf 15638143177)) (node (lf 909415) (lf 7969885253729721565240) (lf 909415) (lf 909415))) (node (node (lf 11879456909) (lf 1144014369970962486) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 1022401787203895308) (lf 12550824083) (lf 12550824083)) (node (lf 114912858316945) (lf 1153012773601722382) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114783959) (lf 140751984623704) (lf 17114783959) (lf 17114783959))) (node (node (lf 14564139161) (lf 927836091842150444) (lf 14564139161) (lf 14564139161)) (node (lf 101717040857240) (lf 1022424877887946778) (lf 101717040857240) (lf 101717040857240)) (node (lf 1794139) (lf 855765299235373076) (lf 1794139) (lf 1794139)) (lf 3195157)) (node (node (lf 11476983971) (lf 9371765739143089799212) (lf 11476983971) (lf 11476983971)) (node (lf 3825606689) (lf 1022424879901212728) (lf 3825606689) (lf 3825606689)) (node (lf 131407277777095) (lf 792723700679311396) (lf 131407277777095) (lf 131407277777095)) (lf 3457357)))) (node (node (node (node (lf 1335429) (lf 3277151) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 9371909854331165917228) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907840344261) (lf 103360737558588) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241449) (lf 91265774092326) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624254603) (lf 119857371734106) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511117) (lf 9371864826031473524794) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132727140365) (lf 1153018271025725452) (lf 51132727140365) (lf 51132727140365)) (node (lf 15638077617) (lf 1153035866433257532) (lf 15638077617) (lf 15638077617))) (node (node (lf 3556941843) (lf 1035940071326973957) (lf 3556941843) (lf 3556941843)) (node (lf 134702591025301) (lf 846754801915494414) (lf 134702591025301) (lf 134702591025301)) (node (lf 981902380672499858) (lf 8560172033800502018062) (lf 981902380672499858) (lf 981902380672499858)) (lf 208914457788476)) (node (node (lf 120409073901723) (lf 1035927980457377846) (lf 120409073901723) (lf 120409073901723)) (node (lf 1548349) (lf 140752723378208) (lf 1548349) (lf 1548349)) (node (lf 69825364418639) (lf 846759199626461206) (lf 69825364418639) (lf 69825364418639)) (lf 3326241))) (node (node (node (lf 303109) (lf 3391851) (lf 303109) (lf 303109)) (node (lf 1384489) (lf 7600896326860307644468) (lf 1384489) (lf 1384489)) (node (lf 118211393151171) (lf 1044959921273897028) (lf 118211393151171) (lf 118211393151171)) (node (lf 1941707) (lf 972874282710007856) (lf 1941707) (lf 1941707))) (node (node (lf 13758505101) (lf 1144008871808172037) (lf 13758505101) (lf 13758505101)) (node (lf 4228177935) (lf 8412643151291691417676) (lf 4228177935) (lf 4228177935)) (node (lf 1062962225558880396) (lf 7674737324360576057356) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056437) (lf 1153040264614051902) (lf 2056437) (lf 2056437))) (node (node (lf 118208171532435) (lf 1026938371845161046) (lf 118208171532435) (lf 118208171532435)) (node (lf 93696104730989123407855638) (lf 1022424877485293588) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 65427317923927) (lf 140747018584078) (lf 65427317923927) (lf 65427317923927)) (lf 3187075)) (node (node (lf 103364428988556) (lf 981897979068366926) (lf 103364428988556) (lf 103364428988556)) (node (lf 1564735) (lf 1022421580158320678) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 1153011675298037792) (lf 843875) (lf 843875)) (lf 3375413))) (node (node (node (lf 204805) (lf 3219847) (lf 204805) (lf 204805)) (node (lf 12416524453) (lf 8486484157588052852788) (lf 12416524453) (lf 12416524453)) (node (lf 5973352521) (lf 140752723837016) (lf 5973352521) (lf 5973352521)) (node (lf 893005) (lf 7969849224932702535736) (lf 893005) (lf 893005))) (node (node (lf 5435957263) (lf 1144013270459334708) (lf 5435957263) (lf 5435957263)) (node (lf 3691405331) (lf 9371927891819419615318) (lf 3691405331) (lf 3691405331)) (node (lf 936862535504150670) (lf 7305586271203111387150) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2023543) (lf 972886377472131142) (lf 2023543) (lf 2023543))) (node (node (lf 3825475609) (lf 1144039658134208517) (lf 3825475609) (lf 3825475609)) (node (lf 1515577) (lf 1022425977131155478) (lf 1515577) (lf 1515577)) (node (lf 972895731106496662) (lf 7231952420594004721684) (lf 972895731106496662) (lf 972895731106496662)) (lf 3178765)) (node (node (lf 1318945) (lf 7527082324569524437036) (lf 1318945) (lf 1318945)) (node (lf 139650796044470) (lf 1022435874480783408) (lf 139650796044470) (lf 139650796044470)) (node (lf 134705812644005) (lf 855771896305139744) (lf 134705812644005) (lf 134705812644005)) (lf 3547567))) (node (node (node (lf 1646725) (lf 126452897726469) (lf 1646725) (lf 1646725)) (node (lf 1417261) (lf 8412643139197063512118) (lf 1417261) (lf 1417261)) (node (lf 6107553867) (lf 6051198665889813790732) (lf 6107553867) (lf 6107553867)) (node (lf 1958119) (lf 936849883737489464) (lf 1958119) (lf 1958119))) (node (node (lf 14027202705) (lf 927843786880041018) (lf 14027202705) (lf 14027202705)) (node (lf 33538930286629) (lf 1022413881831981068) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027448465) (lf 7010591488410552565774) (lf 14027448465) (lf 14027448465)) (node (lf 16577650871) (lf 140753058463838) (lf 16577650871) (lf 16577650871))) (node (node (lf 1270064574753816586) (lf 1035922482899238956) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1531963) (lf 124804905287706) (lf 1531963) (lf 1531963)) (node (lf 12765570287955625001034) (lf 7969930269934786052116) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3326229)) (node (node (lf 55528357404707) (lf 8043618180232095678508) (lf 55528357404707) (lf 55528357404707)) (node (lf 1441185969377509408) (lf 124806918537272) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 135805189808295) (lf 828752497564123172) (lf 135805189808295) (lf 135805189808295)) (lf 3244369)))) (node (node (node (node (lf 1335431) (lf 3375461) (lf 1335431) (lf 1335431)) (node (lf 8412526040113556504708) (lf 8486529189186280128556) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026932878448541828) (lf 140752723607612) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 893003) (lf 828759094768107568) (lf 893003) (lf 893003))) (node (node (lf 13624369291) (lf 139648581017726) (lf 13624369291) (lf 13624369291)) (node (lf 130304812884109) (lf 9371873833230728282170) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939109294114947084) (lf 7674674273965792755724) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1071986469257216176) (lf 140750105575484) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 12147957909) (lf 1144026463994478599) (lf 12147957909) (lf 12147957909)) (node (lf 134702322458773) (lf 1022435872199081998) (lf 134702322458773) (lf 134702322458773)) (node (lf 6241853509) (lf 8560181040999756775438) (lf 6241853509) (lf 6241853509)) (lf 1720444884563640382)) (node (node (lf 12684894363) (lf 963872585442574394) (lf 12684894363) (lf 12684894363)) (node (lf 33539064504365) (lf 1022420480512458788) (lf 33539064504365) (lf 33539064504365)) (node (lf 1576329145188270158) (lf 936831192174034966) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3260709))) (node (node (node (lf 1351813) (lf 3359091) (lf 1351813) (lf 1351813)) (node (lf 7046766631) (lf 8486340042399976734772) (lf 7046766631) (lf 7046766631)) (node (lf 8486430125394151096454) (lf 124807858061382) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958091) (lf 140749300269104) (lf 1958091) (lf 1958091))) (node (node (lf 9961593089371192508422) (lf 819754097153851444) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1450033) (lf 9371909871923351961676) (lf 1450033) (lf 1450033)) (node (lf 44535523106831) (lf 936825694615896076) (lf 44535523106831) (lf 44535523106831)) (node (lf 2023651) (lf 140750239809598) (lf 2023651) (lf 2023651))) (node (node (lf 7895918115861830975622) (lf 1144031961552699399) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015777091735) (lf 124804502618132) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511432038939215151174) (lf 6051252713483388846100) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3293443)) (node (node (lf 105014166282395) (lf 981902377114878038) (lf 105014166282395) (lf 105014166282395)) (node (lf 516151) (lf 1022435873809694758) (lf 516151) (lf 516151)) (node (lf 1892579) (lf 792721501521838112) (lf 1892579) (lf 1892579)) (lf 3424567))) (node (node (node (lf 335897) (lf 3441021) (lf 335897) (lf 335897)) (node (lf 15637881001) (lf 9371981916323250487348) (lf 15637881001) (lf 15637881001)) (node (lf 14027399367) (lf 17181728860) (lf 14027399367) (lf 14027399367)) (node (lf 1941709) (lf 1153025970560024632) (lf 1941709) (lf 1941709))) (node (node (lf 3288604689) (lf 918834388602028086) (lf 3288604689) (lf 3288604689)) (node (lf 12282405043) (lf 8486529214475047567450) (lf 12282405043) (lf 12282405043)) (node (lf 1071970524325265550) (lf 6493974567954688507918) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974903) (lf 972891874896052304) (lf 974903) (lf 974903))) (node (node (lf 10805780631) (lf 1144040757645852677) (lf 10805780631) (lf 10805780631)) (node (lf 466999) (lf 124804636852246) (lf 466999) (lf 466999)) (node (lf 1108003719927611542) (lf 8560117993903508357140) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3293453)) (node (node (lf 1319071) (lf 9371756731943835041836) (lf 1319071) (lf 1319071)) (node (lf 4228358193) (lf 140749300326448) (lf 4228358193) (lf 4228358193)) (node (lf 8707908163813707907236) (lf 8560181050895361425440) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3293509))) (node (node (node (lf 1384601) (lf 102265185673274) (lf 1384601) (lf 1384601)) (node (lf 33538393350157) (lf 9371909859828724056118) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980235) (lf 6789077436038792790028) (lf 13758980235) (lf 13758980235)) (node (lf 16040911055) (lf 1153040264211398712) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570207763) (lf 1026922978548154426) (lf 5570207763) (lf 5570207763)) (node (lf 11363464596172608782372) (lf 1022421578413490188) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14027432081) (lf 8560117990604973473806) (lf 14027432081) (lf 14027432081)) (lf 206716105719896)) (node (node (lf 10671579275) (lf 918833290633904180) (lf 10671579275) (lf 10671579275)) (node (lf 11584834534455804051498) (lf 828750299010629664) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 137453652033738) (lf 140747421220884) (lf 137453652033738) (lf 137453652033738)) (lf 3277079)) (node (node (lf 55528894341157) (lf 7600977387255553949740) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356277955) (lf 140752723574840) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 846766896207855652) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424597))))) (node (node (node (node (node (lf 155659) (lf 3391835) (lf 155659) (lf 155659)) (node (lf 125905424130211) (lf 9371864818334892130348) (lf 125905424130211) (lf 125905424130211)) (node (lf 8338874188302428700867) (lf 891816086956720188) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047258185) (lf 1153022670817132582) (lf 7047258185) (lf 7047258185))) (node (node (lf 1006739467) (lf 113260301500421) (lf 1006739467) (lf 1006739467)) (node (lf 97318390292645) (lf 9371972910223507357750) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504331) (lf 738667311011233804) (lf 14698504331) (lf 14698504331)) (node (lf 16040730801) (lf 1153025970828460092) (lf 16040730801) (lf 16040730801))) (node (node (lf 10403111059) (lf 1144016568860000314) (lf 10403111059) (lf 10403111059)) (node (lf 103915996995733) (lf 124803965747212) (lf 103915996995733) (lf 103915996995733)) (node (lf 745555) (lf 7674701296663068655630) (lf 745555) (lf 745555)) (lf 2056411)) (node (node (lf 12550627467) (lf 1144013272002838580) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648939) (lf 1022424878290599968) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869901) (lf 6936804516513626652694) (lf 6241869901) (lf 6241869901)) (lf 3244315))) (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (node (lf 127005875314855) (lf 7600878312461798129716) (lf 127005875314855) (lf 127005875314855)) (node (lf 98531217785703672605851654) (lf 140752723623998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811083) (lf 7969849220534656024624) (lf 811083) (lf 811083))) (node (node (lf 9887797105876965343236) (lf 837764097616855084) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709974640019669132) (lf 8412697184591615311930) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1153022669072302092) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 7674737351848366751806) (lf 974931) (lf 974931))) (node (node (lf 84023517546404981246148614) (lf 1035941173053407310) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857884217955877012) (lf 1022401787740766228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1531274456747098132) (lf 8560226076996030562318) (lf 1531274456747098132) (lf 1531274456747098132)) (lf 1153061709118619886)) (node (node (lf 12684894357) (lf 927853684028194892) (lf 12684894357) (lf 12684894357)) (node (lf 499757) (lf 124805576359972) (lf 499757) (lf 499757)) (node (lf 17181638864) (lf 1153022670011826202) (lf 17181638864) (lf 17181638864)) (lf 3326247))) (node (node (node (lf 581639) (lf 3375481) (lf 581639) (lf 581639)) (node (lf 7046832169) (lf 9371864822732938641460) (lf 7046832169) (lf 7046832169)) (node (lf 4899528773) (lf 124808529150032) (lf 4899528773) (lf 4899528773)) (node (lf 2056363) (lf 7305757431078695960632) (lf 2056363) (lf 2056363))) (node (node (lf 927820697673220230) (lf 981883683739484212) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11879686289) (lf 9371981929517390020684) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300559) (lf 76972122931212) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056371) (lf 1153035866970128452) (lf 2056371) (lf 2056371))) (node (node (lf 1677910037) (lf 1035947770123173978) (lf 1677910037) (lf 1677910037)) (node (lf 105015642742935) (lf 1022405086409916438) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 7010501419716539875348) (lf 119311441748119) (lf 119311441748119)) (lf 3383707)) (node (node (lf 105014032031887) (lf 1035947771666677850) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 1022418282294476848) (lf 8523341883) (lf 8523341883)) (node (lf 59930430971941) (lf 7305739403486046912544) (lf 59930430971941) (lf 59930430971941)) (lf 3473723))) (node (node (node (lf 1187975) (lf 3383707) (lf 1187975) (lf 1187975)) (node (lf 3959775243) (lf 8486340043499488362550) (lf 3959775243) (lf 3959775243)) (node (lf 15638012101) (lf 5903597691702104670220) (lf 15638012101) (lf 15638012101)) (node (lf 1957999) (lf 8560172056890246201400) (lf 1957999) (lf 1957999))) (node (node (lf 11879456911) (lf 1026920777309929479) (lf 11879456911) (lf 11879456911)) (node (lf 12282388643) (lf 1022395190134030348) (lf 12282388643) (lf 12282388643)) (node (lf 1513254010118275088) (lf 6789149494732342476814) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7986798647) (lf 140751447752784) (lf 7986798647) (lf 7986798647))) (node (node (lf 14563877013) (lf 819749700785061932) (lf 14563877013) (lf 14563877013)) (node (lf 101717107974297) (lf 1022418280818081818) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564384969) (lf 846758099980615700) (lf 14564384969) (lf 14564384969)) (lf 3260687)) (node (node (lf 3422855203) (lf 8043600165833586163756) (lf 3422855203) (lf 3422855203)) (node (lf 4094107697) (lf 1130506872911527992) (lf 4094107697) (lf 4094107697)) (node (lf 108203214782563847118798918) (lf 1153049058693939232) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3260743)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162463) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517413531813) (lf 9371873825534146887724) (lf 99517413531813) (lf 99517413531813)) (node (lf 6778626117) (lf 972880880249536572) (lf 6778626117) (lf 6778626117)) (node (lf 15638257865) (lf 1153025969352065062) (lf 15638257865) (lf 15638257865))) (node (node (lf 9597722763) (lf 119857371365381) (lf 9597722763) (lf 9597722763)) (node (lf 103915728511141) (lf 8043699252721969889338) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132727140421) (lf 6789194529629104635916) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906513073) (lf 1153029269363392572) (lf 15906513073) (lf 15906513073))) (node (node (lf 14161240211) (lf 981896877879017548) (lf 14161240211) (lf 14161240211)) (node (lf 134702859493557) (lf 1022398488803180558) (lf 134702859493557) (lf 134702859493557)) (node (lf 14430134419) (lf 7305793436785970806798) (lf 14430134419) (lf 14430134419)) (lf 25502253116)) (node (node (lf 120407194820755) (lf 963870386419318838) (lf 120407194820755) (lf 120407194820755)) (node (lf 9224227824150619963546) (lf 124805307924512) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 52232909938767) (lf 828744800982728726) (lf 52232909938767) (lf 52232909938767)) (lf 3244321))) (node (node (node (lf 1089541) (lf 3309929) (lf 1089541) (lf 1089541)) (node (lf 8486322021408760414342) (lf 8486322028001467220020) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118211393167559) (lf 107758784053316) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958125) (lf 1153029268558086192) (lf 1958125) (lf 1958125))) (node (node (lf 11610988683) (lf 1026915281966759980) (lf 11610988683) (lf 11610988683)) (node (lf 3288653839) (lf 9371972912422530613306) (lf 3288653839) (lf 3288653839)) (node (lf 936861435992506508) (lf 855760901188861964) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 679987) (lf 936853182406590526) (lf 679987) (lf 679987))) (node (node (lf 118208171548823) (lf 981902375437156438) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638307680295) (lf 1022413882368851988) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 78071634558990) (lf 1761367) (lf 1761367)) (lf 1148555360443678910)) (node (node (lf 87971266199692) (lf 1035940075085283404) (lf 87971266199692) (lf 87971266199692)) (node (lf 12685107373) (lf 1022418281623388198) (lf 12685107373) (lf 12685107373)) (node (lf 140751985574048) (lf 1153049058291286042) (lf 140751985574048) (lf 140751985574048)) (lf 3457327))) (node (node (node (lf 1630343) (lf 3473785) (lf 1630343) (lf 1630343)) (node (lf 12416524455) (lf 8043744285419708792884) (lf 12416524455) (lf 12416524455)) (node (lf 5436416069) (lf 124809066020952) (lf 5436416069) (lf 5436416069)) (node (lf 893029) (lf 1153024871048380472) (lf 893029) (lf 893029))) (node (node (lf 1140973581) (lf 1035926879402246196) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 9371927887421373104206) (lf 3959857203) (lf 3959857203)) (node (lf 113813078204559) (lf 666610816350584846) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056518695862450) (lf 7969930297422576746566) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214797333) (lf 1144034161180262490) (lf 2214797333) (lf 2214797333)) (node (lf 9076653869361651925142) (lf 1022418280549646358) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 1153018271562596372) (lf 118211661586583) (lf 118211661586583)) (lf 3260681)) (node (node (lf 855771900802187406) (lf 1144040759793533030) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 140200551866527) (lf 1022424879364341808) (lf 140200551866527) (lf 140200551866527)) (node (lf 13134568224772871192612) (lf 846764697050382368) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3375425))) (node (node (node (lf 1187973) (lf 3506559) (lf 1187973) (lf 1187973)) (node (lf 12550758563) (lf 8412634131997808754742) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 639588119208902668) (lf 1663051) (lf 1663051)) (node (lf 8523735119) (lf 891813887597920312) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026940557) (lf 918836587491065914) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 1022405085738827788) (lf 1482805) (lf 1482805)) (node (lf 14027448521) (lf 792711605917188110) (lf 14027448521) (lf 14027448521)) (node (lf 17114783927) (lf 140751984640088) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 963864888861179948) (lf 1269787) (lf 1269787)) (node (lf 833265998702641304) (lf 1022425977399590938) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 52233044189267) (lf 855765299369590804) (lf 52233044189267) (lf 52233044189267)) (lf 3227925)) (node (node (lf 12013854883) (lf 7527109346167288709164) (lf 12013854883) (lf 12013854883)) (node (lf 1441185969646010416) (lf 1022425979412856888) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 131407277777063) (lf 1153018272636338212) (lf 131407277777063) (lf 131407277777063)) (lf 3490125)))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 8412697176895033917484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 918844288368394372) (lf 1044938474623098940) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1049465172316979368) (lf 140748629180454) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10403045515) (lf 126454441230341) (lf 10403045515) (lf 10403045515)) (node (lf 130304812916909) (lf 8043708259921224646714) (lf 130304812916909) (lf 130304812916909)) (node (lf 51132458639373) (lf 7010591487311040937996) (lf 51132458639373) (lf 51132458639373)) (node (lf 17248690353) (lf 972880879779774524) (lf 17248690353) (lf 17248690353))) (node (node (lf 10182836929063844724740) (lf 1035940073541779532) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 1022421578547707918) (lf 103915996881045) (lf 103915996881045)) (node (lf 6241853523) (lf 1153029266276384782) (lf 6241853523) (lf 6241853523)) (lf 208914457788476)) (node (node (lf 8043618172539877081226) (lf 1144014371514466358) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094124085) (lf 1022408385884373028) (lf 4094124085) (lf 4094124085)) (node (lf 1576312102422495310) (lf 1153024868766679062) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3178789))) (node (node (node (lf 565253) (lf 3457387) (lf 565253) (lf 565253)) (node (lf 2751782949) (lf 7896044232040197341236) (lf 2751782949) (lf 2751782949)) (node (lf 127008023044291) (lf 140752723673156) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941675) (lf 972874282844225584) (lf 1941675) (lf 1941675))) (node (node (lf 13758734477) (lf 1144008872278605868) (lf 13758734477) (lf 13758734477)) (node (lf 11142112670088564097038) (lf 9371873843126332932172) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 1062963875027648652) (lf 7969885229540465754124) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007267) (lf 104459913625662) (lf 2007267) (lf 2007267))) (node (node (lf 118209782145171) (lf 1035945568885194757) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407757334) (lf 1022425976996937748) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232775720983) (lf 1153049057485979662) (lf 52232775720983) (lf 52232775720983)) (lf 3195139)) (node (node (lf 103364831641740) (lf 1026933975342153806) (lf 103364831641740) (lf 103364831641740)) (node (lf 4228341815) (lf 1022424878693253158) (lf 4228341815) (lf 4228341815)) (node (lf 811075) (lf 6789149504627947126816) (lf 811075) (lf 811075)) (lf 3424565))) (node (node (node (lf 204817) (lf 3375485) (lf 204817) (lf 204817)) (node (lf 15637749925) (lf 9371927873127721943092) (lf 15637749925) (lf 15637749925)) (node (lf 7047094345) (lf 15234482268) (lf 7047094345) (lf 7047094345)) (node (lf 892973) (lf 855785090444673080) (lf 892973) (lf 892973))) (node (node (lf 2214731789) (lf 837769595174993974) (lf 2214731789) (lf 2214731789)) (node (lf 3959840803) (lf 8486529212276024311894) (lf 3959840803) (lf 3959840803)) (node (lf 8781587041621250719886) (lf 675618015739559950) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1040503) (lf 108857960136774) (lf 1040503) (lf 1040503))) (node (node (lf 5972959257) (lf 1144039658604183652) (lf 5972959257) (lf 5972959257)) (node (lf 3825655861) (lf 1022431474689376278) (lf 3825655861) (lf 3825655861)) (node (lf 1108004270019068054) (lf 7674674278363839266836) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3195149)) (node (node (lf 158331889188880) (lf 7600869300864496861228) (lf 158331889188880) (lf 158331889188880)) (node (lf 1144019321196298398) (lf 124806381666352) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 128108474179749) (lf 1153025968949411872) (lf 128108474179749) (lf 128108474179749)) (lf 3178821))) (node (node (node (lf 1253521) (lf 94568604295212) (lf 1253521) (lf 1253521)) (node (lf 24741897609229) (lf 9371873831031705026614) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893214411) (lf 6789068428839538032652) (lf 13893214411) (lf 13893214411)) (node (lf 2089199) (lf 936849883871707192) (lf 2089199) (lf 2089199))) (node (node (lf 1204243) (lf 963872583899070522) (lf 1204243) (lf 1204243)) (node (lf 33538930286613) (lf 1022418279878557708) (lf 33538930286613) (lf 33538930286613)) (node (lf 14027432137) (lf 7305739393590442262542) (lf 14027432137) (lf 14027432137)) (lf 7986815065)) (node (node (lf 1270064576834265106) (lf 1144008873956327468) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 34638710399003) (lf 1022407286104293408) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765570287955624935450) (lf 936830092528189460) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3162391)) (node (node (lf 29140078370853) (lf 8412553061706957799468) (lf 29140078370853) (lf 29140078370853)) (node (lf 1441184869865881632) (lf 124806918553656) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 9076870068535266394310) (lf 1153022670682914852) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260753)))) (node (node (node (node (lf 1597575) (lf 3391845) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 9371972904725949218860) (lf 1368103) (lf 1368103)) (node (lf 1026932878649892996) (lf 140754334220348) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 892971) (lf 1153022671488221232) (lf 892971) (lf 892971))) (node (node (lf 7453250302387237781643) (lf 139648580960263) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 8043744288718243676218) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939107644646129676) (lf 7969822179145682452492) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1153052362329948336) (lf 1044938474623057980) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 810731505810817156) (lf 1144026464598868044) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 6936804533563976614036) (lf 124804099964942) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6241853461) (lf 1153030365788028942) (lf 6241853461) (lf 6241853461)) (lf 1720444884563509310)) (node (node (lf 10403094669) (lf 981886983952089146) (lf 10403094669) (lf 10403094669)) (node (lf 4094124085) (lf 1022421580024102948) (lf 4094124085) (lf 4094124085)) (node (lf 17248755921) (lf 140747555438614) (lf 17248755921) (lf 17248755921)) (lf 3309861))) (node (node (node (lf 1613957) (lf 3391859) (lf 1613957) (lf 1613957)) (node (lf 3288670245) (lf 9371783757939645825076) (lf 3288670245) (lf 3288670245)) (node (lf 8486466154191170060422) (lf 124807858077766) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958059) (lf 140749300285488) (lf 1958059) (lf 1958059))) (node (node (lf 113810124972175) (lf 837768495663366196) (lf 113810124972175) (lf 113810124972175)) (node (lf 401453) (lf 8412697194487219961932) (lf 401453) (lf 401453)) (node (lf 61029271347279) (lf 8560226075896518934540) (lf 61029271347279) (lf 61029271347279)) (node (lf 2023635) (lf 7674737355146901635140) (lf 2023635) (lf 2023635))) (node (node (lf 7896026202252887867526) (lf 1026940570734198874) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 135802505339063) (lf 124804502634516) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151126) (lf 6789122476433113088020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3326211)) (node (node (lf 88521357582479) (lf 1026938373388664918) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341879) (lf 124805710577702) (lf 8523341879) (lf 8523341879)) (node (lf 1859779) (lf 792721501656055840) (lf 1859779) (lf 1859779)) (lf 3473719))) (node (node (node (lf 598041) (lf 3473789) (lf 598041) (lf 598041)) (node (lf 1400875) (lf 7527109351664846848054) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 17181925468) (lf 14564270279) (lf 14564270279)) (node (lf 1941677) (lf 7674728341350577111096) (lf 1941677) (lf 1941677))) (node (node (lf 5436088337) (lf 981884783251111990) (lf 5436088337) (lf 5436088337)) (node (lf 12550840499) (lf 9371972930014716657754) (lf 12550840499) (lf 12550840499)) (node (lf 1712209) (lf 6789122473134578204686) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 972891875030270032) (lf 8523800679) (lf 8523800679))) (node (node (lf 12416393367) (lf 1144040758115811430) (lf 12416393367) (lf 12416393367)) (node (lf 466997) (lf 1044959918186889238) (lf 466997) (lf 466997)) (node (lf 1777753) (lf 1153022669609173012) (lf 1777753) (lf 1777753)) (lf 3326221)) (node (node (lf 1319065) (lf 6863008545114027376684) (lf 1319065) (lf 1319065)) (node (lf 4228358177) (lf 140752723509296) (lf 4228358177) (lf 4228358177)) (node (lf 9003056068993060733092) (lf 972865486751203360) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3342661))) (node (node (node (lf 1646745) (lf 102265185689658) (lf 1646745) (lf 1646745)) (node (lf 33538124849165) (lf 8412697182392592056374) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893198019) (lf 675616916227932172) (lf 13893198019) (lf 13893198019)) (node (lf 17114718415) (lf 140749837140024) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812127763) (lf 1026922978682372154) (lf 1812127763) (lf 1812127763)) (node (lf 11363464596172608782356) (lf 1022424876948422668) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 1712329) (lf 1153022669206519822) (lf 1712329) (lf 1712329)) (lf 206716105719864)) (node (node (lf 12550660251) (lf 927840489888661556) (lf 12550660251) (lf 12550660251)) (node (lf 11584834534455804051482) (lf 1022418281220735008) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 137453652033690) (lf 6789122477532624715798) (lf 137453652033690) (lf 137453652033690)) (lf 3293463)) (node (node (lf 88253503491431971867082756) (lf 7896125292435443646508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624713411) (lf 855787289937690684) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 1153024869706203172) (lf 1908841) (lf 1908841)) (lf 3473749))))))
set_option maxRecDepth 524288 in
private def p33607 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4186327870e8f5320ec3d4505f9bfe35ac17c8e4ea0bb00e401f84fb096d416e23a8f08a0b319e427884da9e073c0c1f8505784ca3fca790c2651e410a26144864aa0ab087c15e82b89eef19e4278869e90cb19d434d4729879a1ca23e0c70f1eee21923a3c7470f81414e431874507dd3ec67d8870e8a8b1514367504f859e0bf23dfc7bf209d40fe01c803d207d414601d803d05be0eb41935041857e4102827c2cd06ae0cca826c63f0d3d3cae79586b0978708dc5e1502da05a018a825c063205a02b2824c67909e21a6281fc26b207d411e037807305911ca633b8728a08b19d42fc50439e7e1f3a820c261057140fe1d782a6904720ec411473580821cd281ec6690bcd1d36422874d00c51e563fc81d70f9a1e5281dc4e5202b4054031501980c640640ff50398c9e16cc192832303e60e542e6870f206f2084426885ca06b057c04150338a9607423bbc8530eed40760b4901c907f216c41f86b0a063075c812d0250ef51db642a876ca05f018c052902da0421d2a815c0f902493dae0b0813a8eaf3dac3ab50298a02020a3dec84d0f79210642688410d61409e3c5876190a61d82812c8450f1d408e3f9902190aa1d5a80fc16b203b03c4041501b81e6020a51dc3a5073628ea564c5910b262b2280cc7990e95405e03184e7202b1d3442287f4a0270b1c041501184b20b223cdc8450f35403e4ab895b01054036382870907b1402e0748082a01305b4041500784c60e841c050059f7e3c22801cfed0b06192c289851104da09a4016500182fe3c561d78f149fff0bb41758fa0900721344014ffd81ea020a3e5c7d50f951efe3df882b907620aa7c0c3c51f013fee15f82ba90cb21943e08ff98e3a3fde354837c9feb3cfc42b4ff3876e3e027c4c5b51f113fc636f86690e353fbe07380c49fdb190436485829fd7108c2f34fe984b20dca7f3c3a7057e0fca7f2c47709593f8e23380829f4b1c247ee83911dfa0bac1768fa49fc31e2c3c1c8530f053f7e3c8874f8e9e018a7eec7090c9209bc1388efa9fb717cc30b48378cba1a62316c8370c593f6633b87269faf1bb43934fa38dc21c7a2c2c7090d9a0bac1768fa30b093ace28f8eb290b31c2442c857e9fab1c240c585810afe192442cc6cd07251d063a088589fa7197c7e8c4fb09651d1e3a388570e1d3f3e0bf8fbc9f9719947e54fcd84d60ebc7e5c0b70549201643388049f9319bc3904fc78cee1cb27e2c657074e0afc38983f31f87216442d87d09f8319e47ad48078dc61c7a2bbc86510d21d1c3a08857100e15dc7dfc61d0e193e1638482e51f093ef638482e507960e327ddc25b0591156e37a813906a515562ad86bf0aa93ee63388fb78dc60f2438e4fb5890611fc0164fb38e1a3ec67c68faf8dbe19a438e45eb8b6a17aa7d6c5bd0cfa10e437885fc9f2b11dc7ca47178caa1c5a419c747106618b27d5c62d10ae219c419480d8b7a170411647438e8620327d4c6550b16164c38688570e8e201443287d29f4f216c4034fa5890e3e8e242802c9f4311f423c802c9e773cec4034f9f905221aa7cec5bf0b8200b27cdc3c10e413e6637085950e353e5e42f87ed90761fb239ac7350ec202f27cac6651eb53e4e28385870ae93e462dd86631eb53e3e37a8139069d3e367bb88649f171b342ae4829909a20a27c4c4230bd53e1e316880b107620da7c2c3cb07153e0e05b82a69f030b441be4f7f8a0a14f27bec50b0dea04e42ae4f7b82da0dca755c4bd1d553de64028f7790ce215a3d7c83b0f5d3dd6081811e84570134115474f90721d3a7b9c2e90d9e042c1a74f7187fa10f22f7c04d0bde08b2194c03d049607a410d431f863e1aec1944f6f809a09341154f6d867e0dc27b5c8550f1905e6285857e82ef05e400381769ed30b7c1c54f6782761bd409e4f6585ba0d3a7b1c6c10d9a154a7b0c03b02ca020a7aac5f308c23d527afc1e90432085c36883229bbb07a410c4ddb809e100c23b843a9bb337646ee84471bb5376622684531bb13d7622d845d09593d6e384826b0c953d560268f549eb3013412780829eaf11ec3254f55845e00ac21f4f53809e11840414f51833206741934f4f834a06a4193479990aa1e627a6c24b009a07a41174003809a093411840018016000c0008063084a1d243f0c8530fc13d2e27b80829e9307742d54f4788d6020a7a2cf410e2a3d0e42b87470f8220f41be86290d613d0630d861f0d620df4795c841109a1f120c9c7071e55063e0c7819300593c3e28587071e1e1614242843c9e7f219c3e04f3d9e461c7279dc74110d13ce61e3867104ca1c8479183809e3f16cc3298f1e9e6f0d5c1f84f358272155a2ecc5bb0bb13cce0f982bd05013cc6383847b0b051f4e33784750e361a9c2ba47458e8a1f4a797c41300593cb6383850b1e5712042be4f298e0e3c3a793c65707521c3a792c7210c321c3a791c8690f87216c3e14f21859e0df278fc1fd0b9d3c761c08f1b8c3e1c3a78cc805100e1d1c3a0885710d21c3478bc6190e353c56135838e9e2717fc37f4f1185ca0f6a787c481106b142c2c2436d8c5a21a442d883486d70db403e836a9e1b19543874f0b86be1c02784c5070b1215d2783c2bf0ce20f04782c3ef0e3a3c0e3e78f0190ce219277fc657074e1c4a77ec5830d9a0e4277dc5830a22144c0164ef98806110a77bc6ef0e5d) (ReplayFast.packedGroup 6 0x1c7a7afc6731ebd448e40c8700a2430b441bf511f82c2050288ec7b90d61446e1278230a23318fc1c55117857e0fba88ac16906e1444e1d582a4a2230854410510f85be0c8a860c3af218144360ae813aa1a31414868510b842a442633185e0a20f198420d4fa583163e92882c47b21e1440e0c58f30a02b141429242f18ffa2064420852705e21c02271d01509c53c6636b8f18a203193c38650ff8132032a87ec26b1ed143ee28390eaa1f311ec2be50f78872134a87ac401082d43ce375867b0e4d43c633280b7096543be32b83a70e1d43ae2c48f19a00a3c642ba886921d543b63ea87f4a1d7188c38d50e98bfe10842fb50e78bfe43962af86fca1c73e3438750e183d6085a400c80110c1437e1fe843aa1bb1c3c7fa837ea1b7103c29284990fda1ffa86cc46d0bed435e0f085b0a1ab094411550d3820e3d9a868c5610a79433e37e90cd9036211a865c3550641432604b80c2a18f1d0442450c5820e057c09d50c38c021bfa860c26b072142fe1d68390a17b09641b450bb82da15aa85cc2cf06fd42de04b80ca9d5f3abc71f50b58c023fae3288feaa167085419050b19ef21c4a857c40f1d9540167d38741200942b601280c2a1571cdc3b150a9824e1ddc39f50a7812e0312852c4e9214711dc26950a18b96427e29288011049427632a870ca13719542c590951ef21c3284cc0e90191425e33f8fd6a12b14242c5909388e615d2844c63d0e4d41d642f8712a097141c81ec4750ae920263fe8808a057041c09d501d8cae3eca801c50b0af93fae20785ca9f2719fc3934f8381ce03227afc2610c59135631e84d49e1f0ff421f4efd8c021bf277dc7330e7d219e2b086fc90b711cc7c948558062412a429c70720052136024908890971c1c77d4845807a3d7a421c6e51fd520f60278f0e90771c2477e47d38b261f4a41cc5b520e920c637a8f348e531c14394482f808640aa416c5b52079209e12c901c904319947c145cb8b66172a08bc033022d179e2da85e6840300d41004203806a080a0ffc03503fd104601b8410815300c405440ab806202aa052c0310149029e01880a6815b00c405641278086049a092c043024904ae021812a8253010c09441238086048a05ec0410179088e0228222884f011c2134429808e10a2212c047084910b6023842c8857011c21545e98b6a17a23fdc85b0ff5207e42d881e8ea7219c3a9481b90ce209a39dc8390e751e7641c879c8eb720e43ad47f7907220b23b3c8390ecd1f9e41c87f68fcb20e43f34739908a1ce23edc8450fb51dee422877a8edf21143b747d5908a1f923dcc7d50f711eae3ea87aa9003206c40047ef90361fba316c83b0c592066426884a8f6f21343db47fd909a1ff240bc84d10411f363e688188fbf1f343ef480f8f9a20c23fcc7cd0ff11fae3e687ea8fb3205c41747a5902e1e923cfc8170f3d1d4642a87508e6f215439b47b390aa1f623c2c8550f090b6e42982da8e67214c39947b190a6203a3d0c8530f411ac642186b08ea720f435842db8f620b6a3a8c7b305b5018e3a980628e971d4403147498e96018a39fc74900c5003e39f800e8e771cec007473d8e7a003a39cc739001d1cde39b800ea123103c328849f01420a9c847c1f30b9d17362d985cc8b9f16cc2e75073809e41ca262c04f098941c60249070880f16fc2034f6b80963daa7f7c0491fdd41162de90449af313ac6bc50698cba41a27e6c6651f99417632e905c9e2b1c2478a50018e1240027e3c7051f8d3f663828fd89faf1c147eb4f6780963d9a2f7c24d0bdd4236125822a9eeb00ec7ba4f71809e3dc27ccc66f1f3120d6383883482f31c1c0bc4f698e123da26eec24b1bb93d561288f54845b0134116422f809a08ba119c04d046510fe027843e8887013c221443d809e10f221dc04f0875110602784409df3013c77c472b8e0a1caa396c7050e591c9e38287268e5f1c143974ef78e0a3bda118c04d0461086601e82188b031c1c2c0457f8e0e15fa1c9c709072515f6383857c8b071c1c2c141f18b8207c2063c049018d032e02480ca8bfb16f42fe413d809604f209fc04b027d050e02581428283012c0a040c980920322061c0490185031602480c4817300e405c411f8076047a09dc04b0275176e2dd85da8bbf16ec2ef45fb8b7a17ea2fcc5bd0bf117de2de85f6842f00f410b421b807a086a10ec03d0439106601f8418882f00fc20b441d807e107220dc03f0835107e01f841e87171c241c5438d8e120e321c7c709071d0e4638483908bbb16ec2ee45e18b7617826b9c03d1ae53fb63838fec901b01344064c8984fa09e464447338e66003a845c4b909c942260618099210f026c325508580c6045c3b6874aa10710fc2df84050d9d42063678111013d41fe321827104de1b3c83ec50d0a1e00b204fc6430c82027c7ce507b9ba6393c1f68e24a0f300a40108488a0ef06dc0d88091017141d633485e8898b1314839c403087941c604d80c4a0df194c0fe8280a0db013c2aa4eaf9d060fb46f24e0f9a1a0abc707440788be11942034eab82da0da26bcc67908ee13626b9c06b003a086a668cd7919a212f46b94d0b9a163aac757506b809601341a950698cf213ac34f50658b6a19b43739064a0cf0994831c3c720c5419611085e8a0c719c43e047158c9e16cc40e87b510ae173c18085230e29)) (q (ReplayFast.packedGroup 6 0x343409f815f0aa134360f780290206334c59186d10836148468b4b23808a33b490785508beb011c68f81610a2907be0238d1f03de177e0b0854b0a2b117c2b54443890213620f7c5df19c20574696804519da011c68f8b231642110c0f785f30bea34dc90f813b0382343428a91150aa31bec67f41ef808a33b40238d1f16462c840f78029004e04241178551010210fa0f7c15d008a33b40238d1f16462c8409f813b0aa207040f78d0d045e1456126824f19e20f8467f44439a5a011467680471a3e012c5918b21068e0d2c1a283411ee61b3c2a88cff080a1454941908308861174943c481250b19e426c5283808a33b40238d1f0be6465e37d8d368bbf011467680471a3e2c8c59081d5232e15442ef9283068e0d0468683e319fd4a0e0238d1f1642465c591804519da17d43678405243e15440ea813f00fe10ec940c4f10b5d15462a785510d9d465e0228ced25020d140f79283232e33fa941c3ed1ede33c2940c24d049e33c41f68cfe92671e343b681168bbf34b40228ced008e347c5918f0f1a2e4a047a68f5519ca177c69b85c90ac224ca940c04b06960d14841845d0b5d49fe127822e9eeb056c7ba527d83d2085a1c5c2eb04de0e2a86ac5fd21aa17da93dc6610826178293cc665054d32ae6558dfd04f6388a93bc0e5219149ce34786870c9516160ca858524e549d623d8580a4e706547ee83928b0b1b342c252718a1215ea891c3bf100e0d74891886aa4df09740b48372a1d7141c2c990eaa45348a442350cb8c9e1804865526d8ece1e22935c3e90e0144be2bd874310de3e6284ad0950b1644ba351d0e30e351a86351862f0d4149a632e84fb0d31210e2da8842a4cf057409e52659ef215e2931c70d1ef240f2930c70d24bf431c37e525d859a1ba43a9525b82be050292cd0c70e01495e40d88568b0b160c2438584a4ab142c2a9525388721bc42a952518e821c3a927c48109a5493612982c8a19b43342f3524b8e3a18941be45198f6e206442082ff0a321c02827c35f209d4926172838aa48f19dc7eb52458df61492921d18b0e3949061af82cf107e212437f523fa1ea105c1fe85529017208c405523d8fde209291dc467083d48e61668752a087410c1f7523785ba1b3a91ac26306f93f962748fe4a19721b443588231032173437f81f3219548ce10a86630541207e40f8848a4633c0438e522f85c6046c191522d85520a94104826d005944461359110a45704847b252299e021c6a913c39f0e1d423e204908ea44b05fc860512b8cc644aa911c5bf088a16ec61f841b088e30ca8f9d1f3082d488609f921f82160424367521d884a1da63f58768a437008c90cc0e5242f06fc06144b782c2152c09e44af896e18d4257521581be1e54270521385d609bc1c852118cc6176a907c15f049e0d041b7520d8eee048a905c03101b61cfa2e8c5d109521062904c6370c9212ca903c311023d481623686170bc2480e32d8616a4031b442f044db8fd61e0226ac4d509b547fe1e083b9077a29a28fec081231d47ee2308440a3f318bc31e84b28e6b022c39a51f7889a1d327c5c6f502723e2c2ad51f5803e020a8dcc0e3237147ce274843aa3e3043436751ef81d2132c06351ed83d6086a8f5c5d5043547a608b80070149479e3b981fea3cb0d0c19c86ce8ebb1e7c3ae51e38bae106a8f0c7671029477e04c80c6a3bb15c43bd51db800e029a8ecc20323af088c3d087968ee71e7c3b951d5865a07941114787810e1e1a8e9d0210ec545de08b917702491e1e05e91d30ec51dee07f8175024a1dec3c351d3a042029a8e8c1750f061d528e7c08f01c603127fccf011e7e3fe28e6c6cb0d7a0d428e5c6a50d5a472638e8f2306f9471e2408582a38b09ac86083af05be0bac15282a72387094c10d51c186460c9c8dfc255043146f6166835705f91d963b2877b02493f8e01f8fe2a377175c20f51b9811e02e28dbc47721e11fee3fd8848a36b206437f51b38b223c628d8c3a713e546be30c871c9e573cac79051ad8ea6211a8d5c2d11e8946a681b85caa34f03fc09151a582ca0c341b951a3811602f28d0c67104ca1f028cfc165064d467661d8bbd0bca314a8cdc0b7059146663cf874aa32f057c1b851958cae1c3a8c9c7cd0f0120b636f8faf1f3e20b28c8c11100590aee13282baa31f01fc1b84f0f88b63c3a8c6c6df1f5e430c8c5c81910d546260f281fea30f0a4410c518581ce0b228c1c64f0cae284a8c0c3a707360e944e9517f82ba05028bec0e5019145ee33e82290bf945e608b91778eda1de28bac7b705fd45ce328914ca2e30b3c1cb837ea2df11cc24f516d81b6139c81180a8a2d7041c09e516984d60ebc1c5516790de218439086190e19459631f8392a2c70e6c78e51618dae44fa8afc67d0de210e42fb515d83fa17328adc2cd108145661cf8f20a2af19c439051558e86218438851538db221028a8c6d10d9d453e06b80aca29b103c2e7514b842a0c9a8a4c3db2289451e1d68f68a28b0eb48924f37874a3cda8a1c35d0e0145067da864aa1671b44859513f8e1a3e3438f513da0fe0e4288cc72b0e5a1b0488c513b8de21b3a89cc4e9226f11dc87bc67d21ed44d636885d8a24f195c8935133811e00b2898c5610a4944be32a90b0a25b056c09d512b842a176a894c6f10bf1449e1d48712a24b0b7c1c645778aee) (ReplayFast.packedGroup 6 0x7660ed81d9010549ee79f837c84db1b4410a882124f609b4134802d05c6046c19353cda67217da9e5c6190c3e47229e4c6f30bf9402612c9008a78f094c10b53c58a9a04fa9e1c83f0f760cca9b4c41726d2106a9e0c45501c21cfa9dfc4690ad54ef686082c8a693119c9a453bb838643229dcc1c3214d4ede37885faa76b020403f822b004e04fa9d9c217226a08629d8c1e50401421e07380c723be421a9d7c04d005a08a409d53ad8be610f29d5c6790d3a4ea631a84d8a377119c8dd53a78bae086a8fac4fb0a0247d420b53a58cbe1a729d1c0e721911e4e3cf8792a74300fc07784ab0106007c20c539f81d2031a8f8c0ef23e13d1e12d8f468bdb122c99c44c98bda132421e539d89564ce29cdc2e100594e660158218a72f19e423b865d0c954e5632a84730b16126280dc15d20354e4e1d2835f20c2431c8615391a1823d6c9c7c18703063e729c6c0e7109940562c69014a71711c424c53898b7e16f436486bd0aa64e1e22e843ca70b270c4dd858f13914e0e1e59144a703082c0f85107a20e12ca9bfc8230b9d4df607290a69dbf1aec1a74eb38cba096c34a8fe3095935be7598d6e9dab34ac76f84bd1da94dee33a85f6a6f3113c1fd84bb26394c4e98784bb26254dde0af833d02754dd626a8f0f2672376c33e84d8a6e7105c99c83ff09a54dc68109334a6df196c2ed51f1895602e2087c10f23e14db624a936b810e033c05353698cc2176a999c3fb26654d9e25d9332a6cb15c42cb536381a24cc29b0c01b0026059c9afc46901054d7622f8082a5ff022c97f52a7a54e029a9adc45d099610ea9acc7eb00c54d5e23184ab082d4d563a7879103ad4d4e245841685531e2c0eb429f853e18dc15453518a5e15aa9a7c4db08514d363798616a69705ac97a53498bae185a9a3c5f3045d24ce49981d6a68b119c20d534388c210fa2fac2170bea086a9a0c4650ad54cfe0b6933d88da15aa99dc01b0026118c80d515185ba45421fcc02907f204f42978424a6730ff422d8416a3c303542608571017a47842cd533781b6124405353358112029a989c7f50fe61f548109313266711242125331829240c4092532f84ba020a996c1b922d54cae0439329819e02f2993c65b0d354c9690f813ca64705b41b8532188be10ea98fc3fb263b14ec212531b8206072409e531984ae3d4a450c8a1113a020a98bc67f0e594c5612e8372a627002c05351f7808e47da988c0130036020a189c0110032020a181c31306061b3a987c449097613828f4d02123d14c3624b80a6a6170ffc20c53098606086a983c25d0c2d4c1608f8305062a1b3a049c093012a192a981c5d708314c0626080bca3c7119c8f1527d849649f297fc4bd01793dbe1a38f6ea5fb01e404080b9004a105a97dc3fb0bca109a97cc1c7219102a6043849101514a3632f928ca5ef05848b552f5807203ac04152f3898e133432552c389aa11dc26992c323f14bc61cb83b91e413c1637183bf06ae3c12268c65b2091133e26784d10c95129607784a5012a02e2055c0ab0eba4622977c0fb05f2045a976c27b01514bae23085f320e54ba62ea8328a5cf079402287490f320afc0ff52e5808a11342f2874b0f4a088a971c02b004e106c03f811ea5c3052407f903102454b7e0838f6aa5bb08dc0f28202a5b7097412a85daa5b301dc03d856aa5af197425a4f4781ea3d1a96ac03708a21d3a969d2d317960fb45f252d387d20fac5e352d1812e3e72965c64325954b3e025804d23994b3696689a5076e265a966c3bb077e262258dc0d116354b2e15392bb05494b2617b8151022d4ae60a380f902452f0e95c8c35089e312a5cbcb9717862eaa963c2fb23114b1607192c3811e030a960c03d00720a9a95fc0d7257b022405252bb8b7617048e1519f86d6467c1b84b97848608f45cb52b988ae114c615501983ca40628c5d18b1f5d4ade06b80df16054ad63a687490eb247a63b691e8a567023c06352b18efa0492957c07900ee0dca956c07f01020dca955c57116b54aa605292a78eae075a952c5bb0b7a097430b807f06e544ae2dd85c122554a8e79f87b4a543132c21e529f8b922e1a94ec14902494a6e0af92998d7a1b242ab529798ca315662a86fb17f94a562368616a52702fc26c52918b76170412b821aa143194420790a0a51f30dc2908c54a51b0b1c34f528b8b7616fc20d47bf8dce0ef483282210f7d062601d8188a5132eac5a082f917f14a0e5fc83ed17b5465e5c78bf507da2f5a895c25504352f7e5ca8bfd07da2f7a628cc3f18a214e45ae4fdb849a08b20c4c10501223e720c2c189030a00b27b9c67f1ded2c8e368912a83df010c0f78cd88beb198c2ec455182c2152c09f41ef808a33b40238d1f03de15441a08cff0bea177c6968b2308c2465a591c6d1008a33b40238f731a3d17d60238d1f0bea177c69645f59eea334c0238d1f0a42345c22d81ef008e347c5918d0c8aa307bc0238d1f0aa2152c69685f51fb6345c68686d11647174c5918d369fb73f6c66980471a3e15442a585211a593f6e2fa80471a3e15442a58d2d03de01146768f75062a1b4467f8f738df634dc1288fda9a1b0ff420d45f5808e347c2a8854b1a5a116c68b851d1a6115460228ced008e347c7aa8d370bea34b42a8807f01021bec1b88cfe8aa317d469680471a3e01146768f551a6e))) (q (q (ReplayFast.packedGroup 6 0x12ba3fdc6d10ff552fe2af85a8a97b194c2e55121876e44827b7c6f3208a089c11482c901ce073c7b781caa47b48f48b754bb86be410a872d0e50b5152e6114940ca96f1edc40c851905fe1c0428f8bf2a96b06042bf54b38abe20c2a58c65f274a13fca06841704161772422c845063d52be28586cea5b719ac419516f8b0e45ba059c3b10da2437c5918215229642cc96d8467053e02cc7b054ad82720732a55c16f070517ee37985faa95315e43158380a263141489854a78f6e206417f851f0e05529636d86fea09f0e5c82754a3883612baa50d201064a327620481130a551fee2ed83250bfe044c3fd48678db6219a64ccc9d091e3262a4fc7a905051fee3fd8528a93b060493a5473a8e612caa4dc1cd039e3dd48dc81aea9331b944205497843e0d541a65489816e3984a4453fd85c24ff2a4ac5610a4d517633f945ca927041408f549188ca105aa2ac58728a9523e1368de0a91b0ec433280b710424b040d981b5042a08242d2811b21e212bc23c8fa11cf301b420d4e618762077c08e8e3a9aab39846aa8e78a91711d42bc54898cca18fc8fc92792582083c7a553fd84d24ff2a43c6350c920a9aa2ec47728b9521601e8039053d520e0cb8105036d51f6900947d0bb5520627b841aa8ff437c591947d88ce105aa3dc4e928f311dc259514b8da2452a1eec3eb07ba3752a3bce7509223282a3ac6350d393d5e32e8f56a8e711bc2bc5471a8da3fa28adc6dd22b551be3789044a8db01f403b82c8a8d711c424f546981da02e2a33c19f054d519632c862ca8c70eb416f873107b6517c0bf81dd072218dc31f8271202206c40d9811d01720dc427d825d0d39454610482a69bc3437c59191510c2643d26efcde10a3e377aa30c10726ed0ffe1ff84889cc339e428f85231cc1356617291689aab355428e8d589c7702dc0db4e37875643f2716ce3b1c6e1474716545f80f201dc1b8545d89d21362a2dc57f0b021b34a2cc64907213cbe3688f2ea78716d43738221278551562839454a8af208c3f69090a8ab11cc2bc54538c5e514631e84aca89f0ffc20e4e4984b20dc26a8cd510a46147c7228e4908ca106aa26c4090959512e7de8976a89306dc07690769e5f19842ec8f2f0bb5511e106802ca88b0ffc20b544387b60e32a20c35f148d50fe1af89869c4f0d7c52b4d4d9c52353428f8e26a87b1b6c2b08700a1b3059c08f4437809e10dc01650cd8ad6145486c4e7ba19a1bfa736c1610279363673d8d8d0a7639b273cce791ab61484731543b86be0d7451854398a0e15e2a1bc04b009207423fdc7fb0df950d60ca885990b219242c05433877a29f2a18cae115b6163c569542f877a265aa16c17f071950ae25784b3007e3e82a14c4952625509e9eb81aea84b0dc4192542382fe5082797c20d1e5d508617283cb0725507e32f869ea0ab19d434e90552089507605f84d4a837040c09e5419816e07740d954178dc63c0479f871d0c4a3fcaa0ad06110ae3cfc780864f21ba0e0435486250e39504e2ff82bd0d41173632785cca8231b5c3e887cf0e823c048d7870e857709942e685cb0dfe1bf41b0836308a207fc3cb87990f421d2416183f301a20aec15b866d0445503e32f84fb016e208425982091f415036a028185281715fc2c085132813121c0165407845207c2a02c511090a15f2a01c47b016e199425a53d18dba4f42a00c03d00e600ec0388371063d4ffe8cf8320a7fb08240f853fb8de604e421c90f70aba45ec2878fb4a7f31c041f8855f27ef07542d453f587b60f549f9c17f27e30b7c860508f89f602dc90484af211e20827a5c4fd1e954fbe2428487030a00b408d81b0a7db197c9f5c26b05414fa690990c1043141be1d182bf04c241ba9f3c39b04ca41847fa8ff2a7cb180483253e387361c3c42b8f3f07761b8c7f9862521c549ee87188570c4a49ea9f0c26b249146de27491b69f83197c2408fc0a7bf142c87c53dd87b20f6c135818b05ca0e428e1c66524f2470c15247ab8f56218a871d0e30e3940a627f9028a46b489c7fa9158873b0b3c1ce9234a7b70d6c36e86fea77b0b949de513d8e1244f28fac03f23e94c4e06d9312815708dc05552e5847a4b92982c1652609448e36b9122a3e711748f9507f8e1241fa841c04f21053cf63718f3ca0870e5c821426d876209b29b1c0ff26c54cc607f9330a3c3022c8f046a38dae1a8a9ecc14903ad481612e9204a39718848e54845849621129d0c4632741406e025901aa5df054497752ff81aa4bfa976c0d925d94c0606a9300a5f7114c97d51518b764542054c0d501514b1e11b92c68f0f033c3c35111875a4442802c5892009430e36c90c2a78b05849e2534984ae4d229d6c46127594e9e12b93a68ba311ac2e844c988c213228f5c25723d54c2612a9308a637056c98d4eab84ba3aaa981c46726054d1e1289346a31308dc8c452cb8c624b2a903c165240d210e3358842a2f71bcc8bd518784a6461a41cc6df107120be0a3882e8e531bbc39451df81ce477a0f7c04103dd343622d8d0ca7af038c9594f7387a23dca885c4652515437e368910aa11b116c86f44c588ba13127c0c1e921193dc622d8f709bbb00f46ee4f3d878a3cf47c0436d8b6a0db47d753d5879a49229cdc2e327354f4e7d08fff03060e429e8c35d0dfd410e1dc904325e14f3e3e588630e21) (ReplayFast.packedGroup 6 0x52b4552856110ce14942ff91348a5b1cc4aa686550e1a218c3a2885d10321ff442f87a90fda208c31382dd12922aac1d68b7d14360e9c13082bf05020fbc0f9835506420c7c368811315be3fac20786fb0a592df61d6894b129e0b7432f826b16fa0d54a9d8adf229a42440f9846f27da1a149c84b7d84d6197c1d687091296253c16e943d15aa1bd4a478adf2122430c2378ae10cea4e424a4c7312a9a195438688630e8a215c402885d0ffa217c3f688230c4e0b74177850728aa3f7c4a4890921fa0d545be89fb289709848904b7d84ea54ec5be8aaea1fb2424a2a850729ae0fc41f780dd1266149c160915a929319543868857100a51540b7850705de0eb485f8fbd1292097c44f91209fbf19543868857100a21743fe885f0fda208c16e8731072a0e9c4a4890b13f6197c5be8aaf17e72c8c34980b296fb141c7f5840f0c0e14942b29554929351540b793f12895189e39890fd28760dacaa695590e2221743138a7117e6291a313c7312a9a43f4aac871110ba20643db885f0fda50ec1b58fdf0caa54b44a4894d1506295c4e486dd27a253dc16691bd03ba1c043138b7d05fe090c8ad852101ae127aa96c6550e22217440c87b70ffa217c3f6873128760dac28394d72a5a24245348a3f134a1b749e894f7059a46f40ee870116fa0bfc121915b0a42035c8b7552d8e22215c402945502de1cc41da8f15077a265ca94c1dd2935456e2b19528a1fb3f7c398954d21fa557c8ad952caabf0ed4aadcaab1392544e0bf9144a2b71c4442b8805076a1cc4a2a816f228a47fa89ac409081e2abc32d9134a1fb3f7c39890fd23fd3f7e398951328765534aac871110ba215c43187bd103220143a283f107de03747ef8ac314e2291c36e943d29ee0b343138335266250e27efc73128761c44431874507de0fc442b880510ba20643de915b120a2aac5348fdf28a9456e398943b0e22218c3a283ef06d6456caad955d857e27b28adc71110ba1cc48ad8a5717e72fcca7b515b8e22218c3a283f107de215c402885d10321ef43fe850728aa535c7efc0dd0dba50f437f8701266211641238565066e075c0228fde9b1f03745f98819287a456c99889331b1e3dd46ad555b875e392aaacd43b2a9a0e541d29525147e28c452b8a470cbe09ac36e84730caa1c3442f885d10ae208c3f68819100a4244a1e86ff0e02515452d8a510bfe157c0b790c10d763d8c99c85d8aa271cc4aa69513121224145558a9514d219541ae86dd0e1a217c42e88630fda1ff440c874527a21c0422c85652aaa0e9c1f883ef01ba555e1239354aaab17fc32a8507120a242417789fb16462abc207860922de4e5429580db2569544e398954d21fa1c4442e886310321d14a898a71123224741ae86dd27a20fc41f7870108b2037412395298aca4d52a89c7312a9a43f43888857100a0eb417786552a2605fc9f89145217e518c12f9529150623ac4f6850722425152aa9c5ff057a1a72a94c35d1c95544e398954d21fa1c4442b8805075a0b7ca949442a1fb1cc4a8983a7075a0b7c398954d0caa1c3442e88571032201487e93f1288642fc4f681dd04e20d7436e87010abe16a4aa8c1b32a9f140405c50fd82de515487e554d8b1a1624561548189663d0ea4084b48dd30e6c1db82d10dd23d047a1870eaa973cfca9b55498c821b3aaa3c3cb0b0906560ca9274aa8b13a42d45427839e07347ba9426aa8754dc316554187625062a9fc113035d54f633e85f6aa770ec48595539a5e2261aa9bc6290d5a0df2a9ac121043e0d4aa99c58f20b554c6a618e1aaa5f00e401d81aeaa5b0ef4538552b877a2a0aa1cc5892871408e81180a6aa5305bca2a89c8a17f0b7c85f55279baa0e146e7538b881e4e2aa92c3a5074e2772a91c8bb1f49548646a89870796234452b8585130d547e2ff951d88121762a8dc45709c154660f991bcaa2f0ebc1d689dc8e6b035427087350fe15456860944aaa270e941d38a47140e54469fa8e36a98b16a40d8855f298943f61ca83a5074e295c50d93f521f9543e238862caa1b195c89051e79fd6103c30485250a56173c2b291e7022d542e1cd950b04ce3c6aa85c39b06ba1b741688ff304ce1f1438788191e82145c38055098ce618b2890c71110c61d1442e87fd10be1ea47f382bf07de0a0c1b08363254e028c8905507809a013c2fe55058c920a8aa81c16f29814b561b192a68f271e4c101512183ae24cc3c8852725aa14aa133c8571e7e217440c87bd06ba1b7416891211fe650f4380833504ce54062b2877aa3571b748d554ff90ba1c42a7ec35d2879522e283948aa9ef1b74a7b54fb875e516aa7cc473093953de1668518a9eb059c28a54c3a98638a2811d02309c153ce1d78fa4a9e30e54a2d54ef83d208b2a76c3ad1f4953ae47c8a3904da2a9aa74c18b24e9539e31e9002a9cb198c2ee43cd879a45a2a71c18b02f1516e0c5945aa9c3157c38054df817a409e81381d6a54f022406b92a6a9bb0f841f68dd4a9b745e409154d981f6045a499c0fb029e24caa6bc033006e14aaa6ac59d0f621fc2a69c1dd29595346105841aa99f343426954998b6a5262a66c7a50e79532e2408580a993121c242939b005a082419054c7816e43c490484af054611e48f154c58226149aa61c3e31b7953061dc8265070152f632988230f5252f414184090142)) (q (ReplayFast.packedGroup 6 0x1bec15e852707e60adc06889329aa307741cd871110ae141c402885f0fda1954239945502de35447c2c4df093a02840d94d5182de07741cd871110ba1ff4a624c9d842a480464e914a8a5b028c1cd87312a9a0dd41ec852c9a031cc468080a32a9a0e6c38888570a0e3cfc0fb92f11461340639880a32a9a0bbc6808d509ebb1ff42d98feb081e210437b85249d27218c3a2885d10320fbcaa986fe9cf3141c8a68feb081e45bc292827b0df60fba0fbc39b03ed35461cd871110ae201479f8507077252a48d588eb14e227b432a944a9a030ec439880a32a9a0e6c1ba83d50a5b0ee474241f7876e46aa051c731014614b45558d011aa2286c877885d103207dc7138e1ba87a2b544e48dcf879607740bf94ac83ef14b439880a3155634046a88a1b21de217c3d486571b9e13ec1d68261057e0a0c050920903ed35466e7894b129e13ec3138e2704d6354405b90f1075e208425792ad08f253449e94dcf874a0e9c52b8a1b0c4f4fc40c186269a032aac4a5894f09f62a0c36e835d1a02295c1b583a5059a3544a5b8a1b10ba43ba6a8c26b016e43c41d78821095e11e49e98e4b04164b8c6a84d019556544450d83a721de217443188190e8a34026d2c3bd222d3406541835d0dba13ecaaf93f88a5b028c29687311216241c28385890cba13ec6808a3f074a0d7c388885f10ba25243fe8da513f60ecc32b8c111c964ab46e78a9d08ea3d7a6e7c65d09f619e4a62926f104e1a726d2c5070b1202dc25784091b4a1492680c7311212141c2c4865d09f60bbc68089fb074e195c877885d10ae25243fe88051b9e29a470d8a9d291654cc4d28aa503ba52b41da944a9c370b74485865d09f619e423b947b1fca1024292852b0abe044c26985a91a1a3d740ef81a90da24bd41b283229b9f43bc42e881906ba1b743808da58abe16a40ee89a49a03242c4838589016e09b49048aaf291a2524880452d8a5a028a5bec6bd05ca0f2ca10819120d606347ce47518dea41fa296c5070b12197427d87310a5a0b943a88b7d0e2221744a487fd1a020774a10864910c212b2680c4fb0cba162438889492182217c3d48d01076a25dc1c9865704be482405082bf050534062c4871110c61d14a1f8d009b1f0d7c4ee4d0187de0afc4bb4b7d872a0e94a92826b1f0a261a3a8c52d0a0e162432e84fb09160bbc1d687510e223a4c42e87fd129242fc6d48fbd0c9209c490484ad016a102406185250a56340422a815301f6035427381170ede1fd24a4c857100a21743fe85070b1205bc2bc846f096612b40cd8861881216a42af85248ea314b41d682e50e620e9ca8a83a702fe060c4bb8627875a417427d826b016e43c4888940f095e11e473c452d8e12141c2c4865d09f61cc4296836b2876189c3888e4b10ba215c1d78819100a1d446d28861076a2fd432e84fb0e6250bc0ee943d1b9250cc1f28e1b0b52073c0e68685210e04d42a890a290c3162438888630e8a2174a1d850707e20fbc1b5943b1b1e55723a8c16f034651ca313d05d09f60e541d2952511aa09ac7e590f110420b147ff93d304164fa437c91688a5b162439883ad0c4e14b48a28e8502fe50ba296c5890e62189c388885f0f520eb4a8882df20ba197427d86f9217e510c296825f2412077432b94630142373c72583ed05051be60bf83da8c4f544482e865d09f60e9c296817f12ed14b645d83ad05be141c2c490bf2886484c324827103ba12b40d884090226046c295802d0ffa104c42e9101143d028e398954d0c4e14b40518a951586291ca2083a50e22217440c943d157a291c1d2871110c61d1442b880505ca1be443083b50ea2534c4d84861a22e281a37cd0c102de2522051c52d0c4e1cc4aa686550e1a2174431874501462aac52b83a51032389ca1e8ad50df20ed45be94d313911be671383ef0df20afc50d46f984d60ebc0fbcf851391028e398954d0caa1c34431874510ae201442e88190f6e1ff42968627014628fc1d2835f287a2a94a2a816f03ee0ed4a6989a483ef0d7c484850729ae0fc41f780dd057e0b044fd915b0cbe1c0438185250d5217fc204840f05fa2abc0f985dc81471cc4aa6852d0c4e1954386885d1032215c402945502de0b94860873110c20ed41c9826f04e21be412f95250a0e217c3d482bf05020a0c05080a3076a218c3a2885d0ffa07dc1fb9529287d07de1da94d703aa526c0d78987113e044c0fb915b0a4d1be61da873113ba22ec45b897706be1be47efd43d1429218617286550e1a215c402945502de4304a9288630e8a217440c886105ca19543868857100a51540b790c12a4a141c4318745222e0d7c469944a90c351540b789dd06be0fc4a1e81d5142a25dc09c83cb03991be637a94ad027241f42d185568a5b189c16e832b0e6255342968a9515860eb42838861140e1be41da91450ea305fc4d846f9874e0afc130865721de217c3d4828103e60a0c431874510ba1ff448e891905de3f141f780d704820d541b18321063e1b440898ac50a56149c2d981f508a21be43a6874910821d648ed875090c31c2448f891b05ba38dc9f8816f12921d0c4309101158a54ec19f948e9293197c283891f123615e4a45846f156e19e49c8452d8c4e1cc4aa686550e1a217442b87fd1032201429683b51292556a5bec17f139125261da850728aa05bc8a289a503ba) (q (ReplayFast.packedGroup 6 0x3dba713c3b128fe256ca644e2186ea0f641dc95371d0a0ec452682650ce6543a6f0c35d06aa3c34830944114e22b146d4c2dd2a7530be1cd8c2f10be217442b88191e7e50f455e8acb0772099432a867308e2550a617c39b1e1a1c3c830891f157a2b141dc85050db650f47a0885105960b3c3a28a4707de0af4059494982de07dc1cd87311b5225241ae8de1185e3c326f0c3550736510453894c107620b743e590b310c641845624da9873630bc41d494983ee05bc1cd89491b1f1c44617c8571e7e53024a4c0a303ee0e6c383856d0e62163448d891f07725304a8587c50f963cfc538881910c61f3ca1e906107de2af456282bd20061bd46f094050c7a291ca5882cf0bfe529a499c65d11a711ec25948619ab228523e3c5ff10cd14b63fe852483ef028c39881f70b4a1a4427d84f109fe501420b87c70a5a20ec431874510ba206442f886112922a544fd8a9d0766163432a847118223d7a430c52d05de218432b8d59014224cc54a8a9d226a16342388c2f1ebd1f1ea02868309e213ec348869709be1cc4a7d87c7120e242c54e858d0caa11c4a58870d155e217c20787ed093107de39880a303ee14b4469865d08f612cc0508d5913f606544bb4d598cae43bc15f82611a03527c42f48d38e62028c0fb852d1076217c42e88630f521ff440c874511a6252454a8a3f13f60ecc2c6835f057e392ca388e20929315b40c5817912920afc68083b5286a270ca1f943c9a030fbca1d835f2a4125266c78fde91a71cc4051852d05de218432b82bf04c20a0c05088d3030207742bf85a9035e24cc281855f02262a542c6852691a7028c39888d307e607544d2893383160eb40d948d3876a50bc4d282dd03160eb41c6486193f622dc45d95171f4920ee8778f0d140d14b61ca83a713f622dca9141f78146441405187310a5a07dc3e38f0d10ba218c40c874510c20d7ca1e883b076a234ca1a818102f22a92469c3b5285e35644d24861947e234446a94f2907750f41f783f1057a075441d93a50bfe52fc381483b8c7e18f48018aa503160ebc41d47c7952a246c48f94f283ef0ec40fb452d81461cc41ca83a503ee28fc46888d51f4907de051873103ee06040ee94fb0b0205e42bf94cb2a5e06c40d985a912164fbc35c8513023a4f5c2b593fd2992073c0e5833b276907de051873127ba38dc4d240a38e6207dc29684fb014621847138a57059e19741cd83b904ca48d497890430c32186c32b87c70f8a0af428c8a1b0f5e531c36a86d920aa2b82430c52d0e6207dc27d80a30736234c430885691d71bf428e85ca91a7252c4a790ef20c2286c1368ade90c309941dc848b07363cfca60816f1a02286c32b90ef057e217c43187a90e8a0a0c7f392d507dd07de051852d0e6207dc2c4839b0e22197427d8375129221841d98da90b12141c469486187361624388885710ba1ff428384fb016e12bc20485250abe16a40ee8f3283ef028c2c4839b0e2214b432e84fb0e62252468081f6857704dc287811083ef197427d82ef091607dc32b82630736162438888630e8a215c79f885f0f52141c1dc94c1057e3f9ca25828300a64a9a0fbc2ef11d60e6c2c4871110ae3cfc42e88190ffa141c4bb81dd077209941be86a903ee287c36890e50bfe21842ec41f787360ee42c4871110ae3cfc132837d05ae1aa4a6088b90a0e07dc42e87fd29ae218c3a2881910be1ebc411864f057617fc3008a210cea1bcc49948eb8b12141c0fb839b0e22215c79f8805077223ac4f694a90cae512a680c0b724125232296c0a307361cc4aa6871110ae3cfc2968d0125e2295a7ffcfeb081e4912680c7310a5a2b0c051954d05de19544a6839b0e22215c79f885d0ffa217c41183b904ca53041be86af05960b5c16c8d012896286a680c2ef04ea197c1d88c9d23ce2b7a296c52d1a02028c3988fff0736553438888570a0e3cfca6088d387361c4442b8f3f25e20e6c46989dd07720994a864fff8736553438888571e7e3ffc9788a469fff0e6c38888570caa3ccc1dc8857100a5154239865f0a0e3cfc9788f6f90ae3cfca9b885d1032217c46888d504ca0df431686a90cce19b43398a5d149a1bcc27893fb14a2219c2ff89339266087c8224f339e7e54e2749c5b522a539e632d869d1aa33ccc2ed452d8a5a0bbc68080a307361cc4aa6871110ae141c79f8d51123a281c1dc82652a1a53026a8c2ef0a0e028c1cd871110ae201442f87ed0e621954239945502de35440ee8e790da23dbc1dc8e929f7b1584433951f0a493dbe32d84df0d2254749ca4e9390ae3cfca9b86d10cb60b7442e87fd10be1ea47b7826306fa18b435486671d260d54a5081f3057e0a027b7c65b04ca18b4333866d144218347b7869c9cf30ee432a839b0e2221743fe850729ae218c3a2885f0fda208c7de914d1fd6103c73c8607048645bc9ca852b0a4a22e406d856525693ef61cd871110ae2014a2a86550a0e287c4ac8263224135461cd871110ae2014a2a86550a0e25dc44f83b9289514b6398954d01460e6c388885d0ffa141c68082dd0cbe0ec464e827505de0caca6b885710c61d1479f881910be1ebc411852d03ba354448d891f123a2b141dc82652982193c1be816f0d520b5c15d85ff0c022b1c33a86f3208a087c1138933205204740d849338bfe218c3a2885d0ffa217c3d78e930d3a) (ReplayFast.packedGroup 6 0x501e3709528a2771c1c89d50558cba41525bec64316f9457617394068ca7194c8ae530983d64c22973c03525cd415e32e869a903f207c861433385a20ccc82b55798e4e1afc2be557795a2163c56c5575857a51c2ab9c4fb096612bc8fc8479268a49a2ab8c4fb28da1a82ab7c4fb0d3d3ace32e86991d661a7aa96c4fb2a2e169c0ef952caadb0774a8b556b898626caab4c7fd10323ef2ab3c60d0bb94f96045877aa4af440492b93e4aacb02dc14f473d8fb21cf2ab1c731248d55860a39086a2ef06040e5508781f245da133c39b210e0edc133555f84ca0df2890c55508ba4482843d5590146141c1db835d0dba0b4484387d110920fc43fd81d52aa555760b78f84aa5f1bc4a97555ba06e1c32aacc39b245510661fe8418a8830774a20552583ba549283fc67520fd46be42488470e823c048d751418cf24502a87c6552a1d555631e84b4a97f52fc3e255538abe16aaaa1c1df090219e42788f2d09a614542d3552d8ad6514632e84fb08da1194a289268a2a754b42c99152890746e4a34848309b154f627885acaa4b4fbca92433586ba0cd2a9cce531cae125464b522b8dba48aaa97c4390ab954b633785930e4554a633785950e4548ae16883c5245535be6b78eb6aa4b0604a8f85ab02ce06c2a91d51f02da16aaa90c6350c7a1a6aa8fc5ab277e16b2149c2870526192aa8ec311036d436608290d88867183c3788675086617daa8bc4fb0b5954567ba81ca9f0b3e14a624f2f8cc21b442ec84130bb60834797907d2736046c0bd813502215446058847d0965540e3308fa12a0600b2a86c4210a8148ce1359232aa171bc42ab550982b604faa20c1812881540e20984ac86f31d047df83790e21539e13582c8a9b7196c6f0c6d11bc120fe283883ea9a70994a63513b8b7a44eaa68cf8d220152de00d94b6a993197c34d54c786fa3fd438954718cea51c241fc589107d456e08f807d043520fe41f861b0c42456c38654bf8f6e0bf2a5bc069023d52c612c8f60a2eb45d442e513b8a1644ea199c2210f8a1ef419954a78b1a528684e8f8d1f31527e0c094caa937057c09f54718cb651c2a4ac26528c5523e13183a1286a3fd41be546588e25192a46c251046120fe41f884110d221748d74e278a0a389aa3fc6f32a793ef62828fbca5474a8c180547d8cea1bcc29e54738ac214143fe881928e614a2a3dc2cf0dae47261e3867104ca4722a39d51f10cd202629388090ae94ed6a7393b4a8e3183434d54638ce611c4419544b88ea5422a23c65b0bb146be8d7870ca88306cca6593d7039d5026a0294090af950fe3128380a797180441c52dba2be439c929527b8b6a4b6a831c3a104c6195c8314fbf9f4e1d047df9438a1d30b3c9e5927b244d14f636d85610a0a200c40c853d21d2219aa1ac3a123293c861cf8f20a8670394062542f8316430279ac6f50a163cd2a0dc58d21394fbe0c08178906b4fbc7eb818110694fee06881d6906b18f441a53f9a326165a9f7c3d321654fa61ec8ebaa7c719bc8a14e2186be1b5c1d14de19c4237829eec6490b054f5636b926ea79f146443553cd807a00ec1934da59f8636929dac6ed0e5d4e0e0ad941aa56b1c64a8850d588721bc433e90d4a4df0f048e552458cea491264ec6631939492e306915ea48b18349e685d88df31be486052398316510a2f5c421044217aa825c593209548c633c84eb0d3948ae9e593e284cf542c1338710a10f1f0c84351e78b2243ea8e5c6710e391f1e3e38b22a3571bcc822515ba462215a732cd0d1cc90e8e1d18f06a2a73cec81e514d87761b5c1af82cf072e453428c87c522a51ac68a686b110821f2c8a9c86b2495453631491caa28b025c0634f21a79e3c828a1c657074e438a89ac17f270544862ab85550a1a10f2888d3d7039543f612682c8a1cb16d423a92daa1671bb439550a39032219a848c6ef07a21caa843d537107d41fe306869c8a7f14fca1e506b8cba51ea29fc355245614fa6d2c3a71b49415627584770961410e1d882df04d64e44410820927a53ffe231841e9def0f4477b4fdf81f2051ca6d4f419e821fea7b7c26b27a93d0642386dd24713cce16e811d06ce0c8a713c6db235a219a710c03f007a17826f0d44728f914b6204852c985f0f3ca89486183aa06b241dc3cf20011fee36e914283ef0e9c6ac40a381461cc40fb883b129213ec32e847b09660284256905d01624f7c1cd88610ff6215c79f92750736540a3fdc6db0ac21414204839b21de1c3c83088bb143e0ee42098f4105960b3c4ee8c2f06aa1fec1068185005a144c7984c2fa87a21243e194c102de49d24a4c4fb2209214e28294949077028c4a4817903ee0e6c39888531076217442b886310323cfc3a28c2f06c6378450383b9298235649538fe69bc307dc1dc873103ee0e6c051894902f2214c41d885d1032218c3a28c2f06be215c79f885f299616042bf846f0a060e6ca9b86550b1a0994a60862d0ce624aca868a0e985f50f450a83b9222d214e0bc94cb0736197c617835506ba378442f885d10ae206479f8e211236247ca208abd156e29c41dc826505ba54ec43386732a6e2b14300864f158e18b433a846f10a538861cd94cb02f2197c6178de110ae3cfc42e87fd10be208c1af83550b1a195471081dd0b0250142bf952f08de1ae428185131ffe5304713943b0772))))) (q (q (q (ReplayFast.packedGroup 6 0x280a1bcc9ad220a500c73084f709fa00fc686841b003e522404185fd04a217da18ec93f0e7a1b5c2f586d106f20ec418e4379943a2a9ca1a8a16863b24fc39e941b0dae17ac36886b904ea0de487d90eb0b2253140ee831d12062ad455c81392a5d0c7605b8e3b063a521c7e943798e7a1b5c3688aa706f2268c39e493f8e7a506c36b86d10d760eb475a827527e250bc0bf94c5127e2504a758abe9d6b1b4439e941b0dae17ac50e90ef265e285a50ed41b0b1243ec87585910e1a3bfc50691832272280a418c16f15251cf62f5873d014643ca3aec39b0e211cf6368873d0146240450e875d15be16241d693f51d3a0e9c50f475d92b6255ca76473d943a1b4405189cd07962abc1cd873d02de53043e5886310621c4239ec39b04ca1b444e68a1d076a25544ac85eb0bc61ae43ae86550b1a506ca63885d10ae1abc35686a905ae0b643fe88191e7e518ca608ad1238e2b7c0b881dd09e216bc2af87010dfa14941b084530c16102c39e475d8da228741da86b9158a1d747988ade8ebb2b141cd8265139a0bbc28385890e22217c42b88630f52201479f874529520df40b882d72a82287c32b8d591f8a0afc14080d707de0904101875d014d2a4ea2a8a679ef2506a50ec6d1139a17ac33a95130da224045578a6702722872533c6b31eca0c3e18783b901462a4a50ec6d115b2158455789010bd61acc09680a3219a0ee475a45eb8bd61b5c93788690e82506c33883c122861b4435c8a672a8652d450e83b106f22a9c54890eb236e2a621bcd26f10d21d04a0d87c307820e6c8b191c902de0de4a0c8abe943b27dc50b8f8b1439550e53385eb13472a8c1ec86d10dae49bc434874113460e6c4d049a393461c42533c5eb0dae49bc4348741283621ac3fe86710782450c55186d1075a4cbc53394c5157e250449f8a1729d74fc41358183281d531687589b7135a46dc4b94fbf8b123efa533c6d128364cbc1d686bb226a07740bf86f9142e280c283858909f653122f5caa30da217ac557839b077209940518ae30b6a1ae4418871110be299c56f89cd03ba3a74a9e83b115a2287c32b944a94cf52d49f448318b1a16245628adf293a27322f5caa30da2256c4ab85eb0b1253b456f45eb95461b4457186d914ce217c41594eb0abe158456c89cd0cda1ae435988310aa617ac54354eb8da22a8c533885d10321fec5438aa30da253aa533c95b12ae506c3888eff158a299c1ca8a1f2912410aa75d13513994cbe35d86b9285e440c5014f8b878e1b6441f8faf06f221a2551c71901462a8a78cc6bb0d720eb40c593dd07212ac6863941a955302dc332957295471acc7ec4a9b86ba50441f84a9387363a1a1bcc58906f1299e32e865f140514fe3598803103214fa51ec66f0b261c6a4fcd5432a79268e2c685890da21ae44d194b513f1268e2c486d10ce2268c4e283bf077629fc89a8aa693471b442c68589157e250436b82ef0e3a450c4e28869142e1f0c3a08e3729d60ec44d1941893f3271487c89ac934705bc8b149039522099c5374901950e099c557480b8e32028a362c85b101645ca05fc0bf1345156e269852d88be10fa267c35f07dd10be27d84ae85d311ac99741d386be1bfa05fc1dd03a6028c05f953d153502fe0e98ab12122299c1ae8fd90d7e02fc55182e91526562c1d1c58f21350ba67ec86bf0cee2a8c87c84fb24d22aa42d7858f267e3a0a0e9c0bf15461b840e991e71551074ea4e8a932836215c78080bf15461b8493740bfaac62ac405f93ef1552164c283958d1e3102fe54d80bf05d22aa205fc1d3017e299c54d9563156216247dc88690e823bfc8db89f883a7561c05f8a67077e074a05fc0bf15350ba60c08f2883b71c848028868817f07747b98ab1017e55142af852c817f02fc1da8f731562074eac48a930dae1c74060cf8d283502fe09c8901120602fc7c5855b086a0ba417380c0817f04e437a8901120602fc12782251f1e1b34174855d086a030601680c102fa074a05fc903120204e4406822d05ce07b41d18555017e159c0ed40bf8dea04e4173834f02da240448181d1017e159c04143a38dea04e41a78355120624047b98ab1085e076c0e880bf010605b41b38557147a1b5c36283a3099e197c4fc41db8dea04e41a7816903b5564e3809591ab1e211a296c6d727be2aa4283858921d62a6c36b926f0cba21ac2968fe4ab1f3c04937558d8b1a162454993df1551562ea5a8aa8ab1319c4ac3d5631561076e0ed8082ab0b07b4115558389aa136423f9342a03308dc80c558181ae4d52abfc0e7271a19e4064557d87ca3972a7bc65d09f61a727a0ca1527be286a46ac0a311aa0e54195836b06ba099c5fd8f412afa28fc55294f710ba3c343888a950b124f7c555557d86ba2fec1ca83af2afa53dc42e90ef0e2228542c494e3143555f61ae8a5129c655f27a0c35d0ac21414a1e8f41109228fc3a083af21de277246ac0a306560dac1ae8e4f074a23544688267147e0cac1b5835d01463e94abeca570b1239fa8e2c0b70cca47140c183af04d63f2c4108253281e47b437cc6f922d155ee2758679106d100e2018488a8e314242c7903ca05b40b495f50958b1e42526a8c65b28e218346a8556f8cba55ba78dc39b1e3554a6239862c9fe71fec4248f1b8f861d0478d8ff29eaf1c1c7ab528589e24a1283fc65b20fd) (ReplayFast.packedGroup 6 0x250442b8f3f05b62a54187839b076a09941be86a90c9e13f40b7885d1032217c2d98379156e19cc96d862d29122b0a187c6b9063a079c169894105b62a541338a710d761acc497830f1f1d250673294b5158524be55e85050db6158442e88031032219ca1e85ff06aa19d42fb91c51ec90b6e0f386b905b61c9c78c8c2f112316244d54727a7ba553216dc1e705a626c416d81e705a60c7435b83cb14e20d74880890310ae19d4503880527e250540c58ac285b7544c16981e713610b4e33d81e70d66028c39341e7863a193c39e86d7063a1ae4169889103ce24bc2c6857d08f612044d341e791220b4c0f386b90b2a43e44a0858d05b626a24a0c6d7063a24be4a39100907b3cd47be845f107923ae114946e91232504169c31d11d60c741698891138e180432786d7078224bc937489185a60c7480a89710cbe224444a864f0dae19d41e0867124de438c434839b0e82267ca0d90431355405636b894721dd3a965399559152d1ef62b087bc9ccb1624880492fab123eca475c589227e4402400c39b0776438a3dec40f2836200480a42d3a7ea0b4a28bc6711ae10fd61df918b27a10cde81b941a85ab0efc9f142d38dae0c742d982ef0d7619c4732864f24de0f048a1886d10d621a443890e31ae2208c3de88190e821d141ca9101283650b447583cb0c0e1824497835d0ff650f42af85650a2e147442085cf05aa0b4c01a81ff0f2e1ddc0928337008a406416183f503aa16a427d8ea4925f24bc53651c58242543289fc6d7128d399618e83c10c9e19c436b90e31ae21c741ca886d10d2450c41187412836562a6b8c6d70b12534438e4947ab1e215a4a2c67909a514fe30482410b99079e36b81e7298d0c561cd8a9683cf1ae40f3853f063a21a43a090f920c20e544368823062a1b5c87d892f091644d483083950c9e251c877958a925f237c470918321de279a18ac6b90a7e43e418a955906561b5c87d87190da20efc89191570ac221a4498892f153e1d048e290ef14210c5636b831d0c9e2514732831522461b4435c86b30abe147428f85531a1a35c2732c31d0c9e1b5c36886b90d660efc1ae9123227e157c28e8e650aa54f2e0ee81cea11f13ec878453f83ce1ae4a5a853e908b163452f453fa11e21140f386d721f614fc89a8a6c8a7f1b5c18e864f0a7d423e18e89470c9e1b5c87d8a8f0a7f163429f49478dae5312422c1e7063a250436b90fb0c9e21142c68945877e44fa422d559151e0efc8ab886902fe1d049f890ef140110de0b7914883cf550c36b8719063a1ae432790fb03ce10dc422858d24de21b44358869104620643a088eb20c243bc2ff839507822514891851d128e3a949ee831d211e25c2752c7190d763c6437c8a00928f1b4435980bf07ae19d42fb8d0d1d49251618e894514be423c4ef49458d76500435c944327ba060c4f38a6d11c209aca074845863a1b5ca9a453f878244fa21bc64f0dae18047f8886d10d621a441188190e82100e475910085b74f7c0bc818b1331079eaa186b903ce100c21b831d0c9e1b5c3008ff105b621b443583b510462064475913e886f4f7405f440383ce1b5c87d831d0c9e550c201913f0e3e1634436886b10d2208c40c874111d641843008395017e251c4a28ac129d643bc50c440383ce1b5c87d83b5138e0b6e7f893cb10d5079e1e0853f0dae43ec18e864f2a8644fc38f858d10da21a4411874120c243bc1ca958b063a1b5c327913f0e3e21b4411886b103223ac2ff88690e8243bc2c6853f21f61aec35b86b50d66079c500890f122219d482293f104d6197c9c885f70452060c0c391410805079e18e86d70c9e44fc38f886d104621ac40c88eb0bfe21a43a09061072a43bc29f832b21f61aec35981e70e020d5433a908f0cba13ec82e90450a7a17dc50895110452211408d843683cf0c7436b864f227e1c7c436882310d6206447586090c0e17fc434874120c20e5487795430b660bbc2b285170a3a21042e7803503ce07fc3cb879905b600143a480cd0d6619d4847865d09f6411487e869cab172a3c84789f4ab1321b44358823103223aa29fc6b927ba1c641ec831d0c9e550c36b8671078249bc8a1913f10d6163429f89992b0f4f7c23d84fb21e227ca9eec18b27ba42faaa1c6d7298a0c72a4bc6b90d66154a9e5c81910520c7435d86b32796525c861554189024a1229fc5610a0a14faa62c39b20c2215c78094c4aa6b440442b8f01298f19c438d54c587761c7a403c3bf100d471e23b867909f619748e3548988de160aa1ad52f087243dc8bd81371f693c262c48f090e86459aa0ac65f27e23d6c0b7846f28714fd61cd831d265f193c8334ff78e421c7c3128ff68a8754d42a152db84ca512a931d05b0b1242c291ec4fb0b61479e3988fd8a38f134c68684aca343185c3505183816e13eca0c920902f6503a8bcc507081e161c29551638d721acc2ae50cd81f2051c8bc4fc5881e48f48b94f8b8776505279cc39b017d3ad635c90f89b4b1b7c9374ab58dc2479a50ec5070b12498a4d1c58d1fd640dc38949418d7252d249fcf011f71240e6d290ee8e7b0f1c1cd91a08bd71cc484844fd87361d1ca60431d863a215c78093d50e790de635c92da863b506c2f586d10d721acc18e94b509fa0ec41bc44fd8d720c7449f86d121f213f22fec39b1e7113f6a0d8a91286a)) (q (ReplayFast.packedGroup 6 0x46d442e51b3805608a421e51758c5e4ea2881d1750e253b5e1cd87129217013c024905891b3013c02488d9236623d487c93df11f6440c8759563121534be7718d2f097a3b5a8d9c4e909a9467e69484c31da523668cf890b0e6223628cfc8f10092013c82c88f5003e012c036855f1f5223ec8cf859511ee458c28584170aba440ca0d86f110be217405f8823103242d437e88ff0bfe511a8cfc049009e416447a80c11f35462e3a0941a9dd33ba476d84bd1a692366024804f20b223d402691e70cf6491c37780bf11ee2364896c42304423842881c6d70db2242c33d80be9dfb1b6477e4f9b8cde3e6a33dc67b0dd6541a87cc06900da15aa868c45f08d2134a0c7d405031e502a352c03d263110ee22f85510a9600a421d462d84c2195c1e086710b1611cc77f885f10ae18b478086a523953fee1308ffaa157012c027855ca10b42ac05e50438dea0b9c36750198316532a7f9c5330a7236827e1c08729bd3eae24a84c10f0d3e3e1f583e51d0d3e2619682229efb040c8964f65809e4d7274bc1c525bd3a2e7458d670a423a5a1cec3bb07393d7628494989e8b162c84e4f41a2ba17542fc4f35869a07141a84f19814254fa41ccfaf1f3e20e275ac45d087d24ae372892a8dcf1c1caa485828d63141437086b08a7f08a49e445118a22144c31a853e86671b9c19948418a0e21023a3c70f10be215caa592da8d5716cc3278fab20c10e0e3a3838289431aac35286ad1e89126e250861d09353a262de85bb0c2d378632a858b29f124fe49f88569aef506c81b91729acb098c1d083bb0f81333e1679159073e52fa567c25d06dd2b2e0808f810456093c1904aa384ae086253bc2eb04de0e4a4d1c24f233d250608083270646095488a493d84f62bba495c66b1f1124a628491b2906f0244016481d8e0e52ba40dc6af0d4e0e6c8e44727820200f401d832489db13b494946d182fe42fa2f3c10100e600f401d8071284915964ce8267131d14fe243847b1bc1100e7fa955e863b196cab440b38cc602ca18dcd650a463a2218cc04520310c3e33b883685b70ec4ab242bb87363fca080caa302010ade8778fc31fcd09de230843c83cf0ed41a6410182020c7419b831d0c9e0aec08081e7056e2b1c36c8277103a211c42b840284ef206c0f382bb056e2b1c36c8277063a193c08086b905b62af4187910110ba206437e855f292e10842f3866b1e5a2ada187c81b123e246c393940d0326400c54a8ab708de19ac93d85e904c6087c9fe8a0685b7210c0c98ab684ef0aec13b810103ce0c74aa6910110be208c7f589b085770aec16d84090da10b6e15d84fb27be15b408081e7063a1ae432785cb102e208c42e884f20c2219c8819105154a0e847a042bb83ce0aec13b89c885770aec324865d02020c743278e6509f6217c411944d0b950aee13b81e70d6e1ad49cb89bb063a193c0f3827705763ad42d986bb1392399423a885f10ae2014a1c816f07224b6c4d242bb863a079c08082770cba193c1ca906110be208c2e5840909f60b4c16d86b70d6a4e5c82e82bb09590b6e2c489c8857709dc18e864f02020e54830885f1046172c20484af239e217440c831b09160b6c36e82ba85b7193c2e5840d0b9a00d437e86ff0aca148429f8d77199e010406a9016857718f42378101063a0e54830885d1032219c42b88050c9e0c6c18c827703ce1aec35986a70db2273ca8382db061e272415d899685b711bc53b8acb159e0aee8ae85791f4205bc15d42d388f612b213bc1e7014655b4169827703ce0b6c89a8a7085b7040419b831c85a709dc08081e7063a0b4c16d8337866e3faa16dc39b15290b4e18e864f0202079c35c89a3056e29c4563870f0db2217440c88670dfa52cc55e427784ce04040f3831d0d7209dc427884910461d047f5894121f213ec16986b9063a079c0808feb1282197435d864f20c2172c1ca8409095a05fca2c42d39cca2aaa13bd3d10203079c177831d05b60b4c78c82b70b16193c30486070bfe16cc283840f28361ef4549885f10ba215c41187ed0ffa20148b98f5d272a45bc8bc852529ae216c08080db0112054c4948117127a1dc48af875b1256029425f827728c93c6630486010c0e0bbc563896112ba24a620785070b0e193ca0d8a9310be217441187ed0ffa3d749ca916f22f2149408080db02a6421216dc31d0c02079c4948ae10d720b6c0c98ad285b70c7430081e705a624a416d8ac6925324a416982b70bfe079c18e8f1922be1ef456a4f1992520b4c15b81e705b62b3a494cf190d6619d42ff9507208a0b4c15b81e70d720b6c0c98929153a099ca5c8a7685a70b4c2ff81e70cea30be0519268943b1ae43598569025e155a169c31d0c02079c16989ce925f1b6c86846d188f6197427d84ac8a83039c87e440781461a621bcc1bb26f90b6e35c86d1063a193c2c6910110be1fb49c584df0916103c0f380a305b50c3e25c9385143a2b5216dc4b91d963434a27841d083e3b64012807b080e12f42d88d3103ba0312169c1e7014655b215bc2d303ce26c40f382d305b62a541338919123a0c7435c86b31282217c42e885710c61ebc40188191e7e1d1418783b5073609941be86af0d520b6433a8379157a1584433943d0bfe181c30483630bf217dc10f84210a82048c3be874f05860fcc06882b686f31ae418e81e705a6) (ReplayFast.packedGroup 6 0x314c290940e927b0ecc8c08c1891770a840f3893d00f6190c2dd86310b7a4abc9838b0b12b622ec16391129177190c45d90be92b701e42dd85c104ea08645d5827f075a306249ec2a103ce24f413a9011057e18e42dd86310b7a2f6c12e861708d62566051869e903f207c2e6493d92b20ebc49e495985421b2c321839103ce1904318818b11760a9c9608959271e31647e9894f0b16247a45dc8bb116e4e3a4acc5bb0b7a00f49c7806d260d15065b28b6707da2d82150c2a10a82028c5ef494b8db24e4a49ec8b716fa25da301d2d30c82190c318803b03563fb48cb82a30c06286c2c58fd1140d180e8cb8bdf0c8218c44ad860317b61a44259954c8c070fb449e8b76815f1b2432186cb0c6217042df82a3035602bc0d191908a830a840f385410c062e4c3498b948c0725841f48bf90d262ff22a0c541075e1b2c35e85410c060a54973834d076a473432086c90b7a4f8c1ec872711a2257c483813922b20b3c2be893b0f8a3d744a54541a39a180c96786bd0d961adc4ac83b30e4e0c940d0811b0356027c2a0944d0699256682391cd0c064b3c0f386430b7616f41d6895928422f94164918500f603b404f81030c2e2ef25f2c25b1eea2ef6944898692b34b3c35e86cb070a4e3c1a6806f21f90a862de85c105423f6c4ac4aa3834e0c924b0cc1912bb1a4c60e4959854247340788603259e079c35e86390c82190c3658631069a07044ac895d07b20b24960939092bb47340e080f1033a4ef41ec4959876a075432186cb00e60b1412d83d9271e0e4485f81a725120adc4ee42a18d7a18e432086c90d9618c4150869f12c225741a881c10b423ddc2be938918c50a8631886030c862a8c15086bd0c72190436589590b4a2ef41a6835103822f9474480791ab24f2413b84d9219231526acc1c10c861b2c933810718ab0e441ec4be58b4a1904318807b08c2119c9e484ad24ce4e0c0108107017206d25ded41512b108b6128822c9547028c30192cf0d7a18e436586310d3e1a6c235896112ba0d440e08e890b423ddc0d481a700e608d47f6938904ee488a4b0c6bd0d960d344aec6390b7618c42de869f0d3611ac128861692b72f1c5cc827b15ed180e0f3860325764a444ad4603807a4b3c35e86390c821b2c2dd86310b8225748e68253043220341a6860302724fd24aec6cb0d6e257419181e70c8616ec31885c112c24f74551496197f22f6c1f38c1892bb079c2dd85c127520ec4551895ba5062e4c4acc6390c621a6c2d2869c92ab16ec2e0803d04a6404c10c46098b7a16fc2a5843e8c0716f42e08fdb239a4b3c35e86cb0b761adc95d93a9230e0c8c081938326363cd404f440784ea0b220fac5bd0b823f6a0f3c5ff2536256c2ff81e701464a5a0f3c5bb03ea16f42ff895b239a2b8c30286030d7a1b2c2af81610c12101c80782c7143e0e9c40681e712a9101e31c863108d2101a4aac5bd0b762b8c33682bd12b2255450f82c90cae43bc13080cd28b2217c1b1835f0f521ebc3a5828120821e7c96e4609857a16f42dd8ae30db225644aa86bd0d960b141268a1f069a195c1d390ef1ab2098433683b510be217415b87a90f5e206406b828120821c0478592dd06c646620fac95b259e0cac35e86cb0b7a193ca5782bd0c0225744b086070c1252e45f283950e1e217c43187a90e8a3154162824d28de0d346ac8261076a0a04a3283f30b9207d437d836301ae1d2c3d28223176e442c5de4c558b7a18042ff895b296652bc96791cd297218e431880a30d32502c62a80f502b64d7a5f2c6cb0b7616f435b832125260d7c1d28be4a97316f4a5986390c821b2c2dd86310b824ea4129821929720e6c9c880bea973028c60e53e3a59e1af436582c5052a20349f1834ca96718044af54af8bfe4a6e3188639253551be3008a2092b717fc318863912b64a6e051869a92b7028c4ad85bd28de17fc31886390d320964a57929b183952be9d48bad0b9230dca4cc46325154a6e2ff86310c721a6436585bb0b7a1adc1ca83a525260d9c9e6902892b717fc318863901461a6412c85bb0b7a1704571895b188617941168bc492b716ec4ad895701ea096435e86cb0d8616f435b845d201e402494d9082a91316ec4ad89570c721904365863107364e4455754598b76255c15e82c7143e43bc1d388630e8a0fbc1dc9458a8df18044b15465a0a64182a2ccaaf16fa2732a27d38f072147362de85c11fb64732a26c1c907b14a7e94f8b76a7c71af432186cb0c620a8c97382c506a20f649f181330392027a973c6430c620a8c162880ca4474e149118b3f17ee2ea45ec8bc11612054417c80d925cd3fb62e085bf1fd950b6aad85caa84b2eb45fe82f91685318e9c28c62a82b094440642778b7a16fc13b4fed830a3fb2a07d28b1869502e36586b7064a16ec2de8c65175a2ff45a182f925254fd69c883d8a7c71af436585bd0b8208b41a68f3507b14f7615281a525a74b4c5c18b7f07ce2dea9e4c6bd0d92168c2a953a98b761704147937d84a608629aecba70b9230c2968c6410b7618c42df8463219f12cc20e502d970e2bfc5b680d7029e40b25f4c10725a117a636c8601219e17a25c2cbe9179a0fb45c253198cfa10e49e44dfb85ee0be46fd52db88d63a22949ca5b0c02297293dc6370c7e1a6a923c271032250828e2c0f12021402e234900aa36b))) (q (q (ReplayFast.packedGroup 6 0x2e143cc876d180a0bec963827512b602445b680fb022e053c8e28b8692b7190431884ad28d11eb607d87ac84332e143cc8baf176e2ef43b6804904322e844ad8b87029e2f3401c808f1f3a03dc4768c0517bf0bec08b48ed8c8218c414a88ec979b2ebc5db8b850f322ef410c895b170e408457f8bcd04ea453c5edc2a718612f3607390108433012412c8b85204216ec2e0803d225608648c382ef04ea2bfc8f492bd028e2db45f48b5292b72e143cc8baf176e2e844ad8aff17672ecc602827f258d2ece57f8b850f322ebc5db8bbd204206745b68c31054e4cd24adc1a912b62ecc6024bbd985616ec2e080e101aa036c06f8bcf16322bfc5c381a9230e256c6028ba1176709d49634baf849e20325cec445175d2e163bc8b8517662e725c2cb8516a61de44178bb518652ebe2dd85bd17b52e165d78b85179d2ebe5e68c21175e033406c80dd01a62bfc5c38b19011e07040614baf976e08e45e68c21175e2edc02280330b7616f45ef8749088a2ef25efc643029e054c5c38c2d03824b7c1e990bf06d52f6e9838bc2979b057c5d78bb7055a39245e74b85986e09640af8baf176e01140198693170a30d41b49323047a30b40a98749179a1a5c6154bcd8d9616ec2e086b701be036c5c38aff230e3d3a5d7cbaf067a308435e86390e5e0f040c64bc781be075a5decb77260e30d25d7c32b0ef22eba5dac52f0b7a16fc29b853b185a14b46144bb386820cac5d7d2b916a52e66022823d0e912e165bb869318692dde2228bbd089a2d9e3048c28969b1b2c35b93a906464aea571cae3186a1bec589cc2d0b4630da571c693186d2a8e5c38a5d8b4a30da4adc6410c6223b625691b88f5b053c08b4603903e09d405245cd810e16f42df9301265230ac25c84c3270e30a204fc0f716da03ec07f8b3516a600ec025809e8b9709fc8c442a181a2037458941e7969a040c597418d831a0ef4150418d83ce23a447682a1076a190c36591ff072606344cb42a192b6079c15085cb14ba180c60e8bdf0b762a1c36586b70f5a17fc5fe906110be208c2e681f3154650ea52ec1e7054223a4476839515c5180e2e58c1d0b96079c2dd82a1150e4ea46138bad14ba0f522e5c5cb0d26180a58bcb3107da2cba301c6430c62079c2dd82a1150e172c2ff8b17072a418442f88230b9a07cc30182a312b6190436481a9016e068c8cb85832a99180e0f385bb05422a1c2e585ff162e0e54830885f104617340f988ed12b61b2c35b89ed0d26194c5188325034e180a58bc1e7054223a44768b77162d172e0f385bd05422a242dd8a870c02172a58bca6907360f5460045cb83ce0a842dd8a870c9e2c5c1ca906110be208c2e685cb03e62d9c0f385bb150e256c36586b7251240e45184b678812079c32086310356316458584b5092e29c252ec3ad075e297258bc1e7054223a44768c1915c70e6c5bb8a6894bb27b40fe8a30845f16f42e0824d045d258e39388d08f5b18e4318869a8ae700ec2e085bf012e041401642b983920442158c5bd0b82094411742ab96962d7c2f28b54854316f40f385c104660a841ea8bb50b76088457193e717b50a8632186cb05560ac41c893a9054208842de85bb15c61b2c321839112b60eb48608a5d14420d5c0fe8b9885431b2c32182b107220e5415582bd0b7a17040f3823312b616ec5d78357075a43044ee8a5d14b6098433682b905421eb2158c5bd0b82079c119895b05622ebc5da83db070a06f45d983e916f10ac60f385bd12c608844af938e8557256c0f385bd17ca258c110895f055606341ed8b85179a49dc1578b16855716f411081e712b6190c365839307b60aac5e383570da22972155c6cb0c860e441ca85bd0b760884571895b0d7a1b2435b82b105560afc51093f114ba0d5c5b38bf70dce15cc5704be58b7a17040f3823312b60d745d745738ae61aaa5edc221017d2e4e5c98b8892b7256c0f391fd25152e4e5bc85e517252f2e245841c977b114c22c8c2c973b16f42e0927e92bb2bfc582852115d1256e0518b9d12ba079c31c86310d3639240b2895a973b25740f386390c6205b45de816d0c7218c45ce4bbd9c921a6a5cece490b3e1a724b1c8ed0442258a5becc65186e17245d64191a53e2e4a0c6c18d03223e725bbc6430d96513a4b0c3c3147d25762de81e704ba16ec8c78616927b11b449e49598c7218c434d869f17be097496d493d84b63a2240fc5bb0b824df2153caff092a30aa150c74120c1079e05182a103ce3192150c2a7054216ec2de85c104ba4a9430b92db08da207c8c386930d961adc7a785b0903f097496d881e91770e941cd8a3e903f18e43188958854f0a8432185bb0c6216f42e088bb127a0d94153831104320c2c152881f2692257240fc5c10b760a8445d893d06ca0a9c10c830b03e60d540f385bd18320e6ca44881f017d25762dd85bd0c2e1a4c236895a854f0a8445d893d06ca079c2dd85bd054e25848d28b770c2e4b6c23386410c6212c45be8b9d15f630146068491140e09ec4ae8bca96fb0e6c1d389fa96ef2c2c5d58c1904fe0e6c4fd49618542079c4b080a30b7a1adc5bb920518c92dde2dd85bd08ca4c1c632496192c22d0e968928a92c3028c4ad42a7917624f4321863107620a9a4add28f168524f615081e70c8618c489592a5255a24f415382a304b23fa48d2816d1682) (ReplayFast.packedGroup 6 0x61601f86410c7202ec26f84d70b8216fc3b181850b120c523b1c6410c7202ec26b85bb0b7a01b4035804d124e185c5c9431583462e0c491938f062910762dd85bf08391d6e2dd85bf1796112406a84e10fe21d8497f45cd8c9e3ec2249c5bb1a19123662b8c3d0a762d6a1bdc3c70319027e04f8c49097a30fa1b6c64f28590a9e62882a70a6614dc5aa42a7987614ec5ac421b82ba4cb208cc04b020e1d6a071c5a518b9027e26084c3187100160028b35013e2db40718199170d038e619809f16da0a9c58c8005166a03440d0819f180a2bfc07180870b9a474c052409f8232086c6188837054e2c646198571013e1b24320816f0b06022c0028b350c7218c42de8c2b095a136498084c123c21d8c4da8ab3159a19a43c281cf0356124c2468177076a30141bd836c813f30c457f82a702de027c58c808b186615c42e68573a4da05d2158c4bd0f0d0a9e61982b118560a9c06f881e854f0a9c5a98bb50092001459a857316da4cc440fc837170d0a9e1588c2b0092001459a8119186200ec0818f9d186602140478aff054e036c053875f0ff24c3c614860988be1822158c1190437167c61b4119800a2cd401d85c10b7e20dc5c382b10356301410d8b53103e03740688bcf16320124047802d07d2046408d8fe917d9086e0028b35056200ec02581031f3a023c58c8837170e034452e8b6d185a055c0eb878b0ec2468c25c88a518664e24261821a856322940028b35106e29740d98b8715fe035c40f8b531eea0c345f68c2d056216aa40fca5d16da229441b8b87185a207c9984a5d985a20dc5c38157000a2cd415281a1033e2c646028aff01a2038c04392a8914b20dc2d448918b1a224241bcc31000a2cd432086c90c861b2c31881a50332069c2c184b516da30141c88a5d054e30cc2b8839b151d207e297853904351dae06b93308ab31af4364804b009e1562301c06b00da3a22194c04922650ae60818f9c85631bec3488c34854b01242b9421b985208662de85bf1d69038e13a827f04fa2e8440f8bce800b00140718bed022609141208bcf169a2e82002c2191856038c5f68151000a2d4c07c82a515fe0ac408b877104361e740708bbd179e2edc8e6822e8563038c5f685bb0b820bbc17c82f71742301414d821c854b00145a980f9043230ac0718bed02a2044c31c863101b6086c08b82ef05f22e845a692910d39086e07c80431856038c5f68151006616f42df876b0ee21ddc3a7844517861124614843f0a5e049c195832d05622eda002c2191856038c5f681510066012c15282b90ee2180c0028b1900821d24810821b17420be4977811716da03dc194875b8b8216fc01c883684370864615860300660a940718bed02a2001458c80410e92408415c8771009617042df803d04360bbc08b80f701f600b45b6809106532bfc5ed936a8437038c0898b4d179e16ec19482af176d001610c8c2b0c060ae43b882a50096038c5f68151006616ec2e0875b179e00145d0803d17d22db407d811705de0bdc1949291043a30145db8c3504ea0a6c5cc8aff2042086a002c2b90ee21d6c5e782191856180c152804b01c62fb40a8803305f24bbc08b8b6d000a00345f4874900721e6457f827b03fd1d6e0718bed02262d345d092ef16da070c9d14603819a035406d80df16322bfc5c3808f242d0ae610c8c2b0f3a0ae40708bbd179e07d45db42b9843230ac15280e317da0544019874f008a2edc15c808110190ae6019821918560a940718bed02a21d3c0238c290c122c4a152c44508aa11245b38c2c8433038c08986cb0d6e08641928b4d179e2fb41f68aa28433038c5f6821905722e1a10cc0e317da2b8c4528ba1054a2db407d80e317da054410c81170ee21d6c5e7860315fe09ec10d4603979e038c5f681a90c0522961528b6d01f6038c5f681510432045c3b8875b022616ec2e08b4d043a2f3c13a821b15fe0a6c301c3e71809086e04480d9014908661528b6d01c62fb410c8151022600cc35e86c90d961b0c2dd85bd0b8216fc35b82f905ee2e84602803d169a086c9488d73043a0ca414d8bcf010230d413a8bb715fe036402292bd0eb21d348fb8b7718524a8484042a581c62fb45c28b87054a0bdc0ce8c04854b038c08986410d9618c42e085bf0d6e2e7457f82a517420c943018c05259609fc45288a3030a30c425a89d90b0e2752152cb85170e2e7407181130c8616ec31885c1169a2ebc10e819d05492ebe07186cb02261adc1918603970a180a5cecb8503362e1a5c2c0e317da0ae61f682b884330924122821881c730dc071859f162730b428f8c3092b7021c0524603833a2e1a15ccbcf0d2e30da10ccbcf0d2a30d2071c1130d921b2c2e085bf175e2edc10c8bcf12b62e1c1f28c21055e2c640248b130c0600e4071808f005a0ae406146039626256c5d78bb704322f3c11c8045173a00cc57f860320592c4e10c8bcf175e2edc0198045170a1e645de823912b62e1c0a78c2b173a0f9461082af16321d343fa81c7211642da4adcc310a3e2c4a301c5bb0b8209d413d91bf174108665c28799175e2edc5de902104322c644ad8aff010e180c5c380a504ea207c5d98ba08c07086458c895b15fe021c5c28799175e2edc5de8045173a4084019814f0c062e8411b935492b70964076895b052a0b224adc5c10b76461c5d08baf176e)) (q (ReplayFast.packedGroup 6 0x2bcc95b8695161605c458085e50092001435e86c90c861b2c2dd85bd15da003c01d815b00a22bec1c880bf06ee2bf40e4931b0aa6402c12989cb023317245784051813e035c0f380d115ce07d457992b70d2a2c2c0b88b010bca00142dd85bd27522bc42e480510392272a028c6bd0c72190c36585bd15fa0e4c05f872f06f5003e06b809f15da079c0688ae703ea2bcc95b8695161605c458085e50092033400286bd0c72190c36585bb0b7a21849d48af10b92003c4a987e31f3a2bf41c980bf139604cc39781851509003e04f80d703ce034457381f515e62bc40f28005256e1a545858ae901f605c458085e507f6014402d8037010a003c39d87eb0f124bec21481750b1e2c2204fc1e701be033400284090232124c4768049011e07d46068bbb0996062404f87e30dcd06262e085bb230e2e9400284090c8218c40c48b39258e09d425680b8813f037c08c81e7000a17042dd9187174a027c2e48c4b0926012401c808f1f3a033436486cb078a0442373c3df18450f1612d80390d7a1b242de85bf078a4d0c7a981670aad132e06f8119000a17040f385bb230e2e9404f85c91896124c0fa8bbb009200e40478f9d01ee10244768057019a1af432186cb0f2e1e743b884cb16ae4834373832b18461a4c97c80c71f260e441ea44cb981a00e43bf409f81be17040f385bb230e04645d2849303ea2eec0248039011e3e7407b8005081223b46068057013e308c26587970f3a1dc43738b570eff0ae45ef8b388dcf015c198920c8997079402c92dd0752080204fc1e7013e096406f85c10b76461c08c8ba5092607d45dd81e5009200e40478f9d01ee015c02c80cd0d921b2c3f1918525f20f145ab811104ea3d841008c4908be1e5c6228777091b14dc092409f8232037c0f38493000a1024476809e8233034408c81e70d2e2c821ccc1e500b21e943cf822306b64b72150c05700b60a8208cc11902e3132c155411983ce05c40d180050092062436481190072023c7ce80f703ea1a542e085bb230e015c35e85bd0aba0e64373848d0efe2c9459f8b2b165a2cdc2e485e50a762b5a246c48d16b51dfe29180048dcf2d7c5d58c6116823064620853b05f6421a1ccc1e7009200e40478f9d02f63fba0b8c08f019a05c406342ab8b7a16fc9c3417183ce1a540b8869718c905c60f3808f0732132c066817103ea1af431c86430d9616f45b18b4516de1f8c2f2872f07262dac1bd80be82e317040f385bb230e1a54047804900723e7407b83990972132c3bf86cb0d6e1af436486e703ea033415581710fc7072406142ab800a16ec2de8b49055617249558adc82e3079c25c84cb0d961adc35e86c90dce18e4321872f072606340b88697188505c60248039011e3e7407b81e703ea17042dd918700a205c434b8bc482e300141fd85bd0bca4bec05f87e302e20f1c5cf4171800a00dc2dd85bd03ca172439b817115b91dfe36586b70d7a1b2437381e703ea014400280370c8616ec2de8bc117522dd45ae8c3f18c207941fd85c90bca4bec4e58add0fc6072439b839302e22ab21ccc1e7011e012401c8f9d0d921b2c0908111035617042dd918701ee20dc0fa805700b6033400280c70972132c1cc8bc117720fec29d82a1854204921ccc6c90d96048408880f703ce015c0668399253a048c153832d26c209645fb853b17dd0e660f3805b00b21dfc3bc877d0f3e1e143f28ae315ea30fc5d18c090ae207940bb8399072e07fa57ac00507f6109497d853b0d2a3182571c00516ea4c7c5b74acd87f6109241bc0cd018e1236090805700b6001425c84cb091a30f409283fb05431df43f2842483cf03745eb80dd054220dc06f8bd303ce012401c808f1f3a03dc02b80050a462cbc0c48b65159a12e42658bd917a215c429d93f902492b3641b82a1019a4aca0f3c0490072023c7ce81e7000a148c5eb4aa388921d3a52ec44d0e9d027e5f883e918190016002910b013d249e9b88748914b09747f142b980960ae204fc0052932027a41bc0dd01ae2bd240fc047008a2ee2406c0210266030a3adc75b1879027e9fb809e8f0f08d44068b968927037c58d43c58c72190426993d681772f4c1f68bf0813f0014249809f251602ec0d292d0817700fc31c86410b764a2c686846325a20f1426991ce813f124c05d809f000a2c7c3c38b0f0b46147c58e4787a932207a249c0052932442c2d440bb813e02ec5ca441d84ba3d821e2c5c10b7e0124047802d0d921b2c0df81bb022102ee00283c50c7219042dd94cf01750f16a4c8004862b07744de40bb964207748e78b42813f00142de80bb09723dc49458463013d06161e2818c817700142dd80bb030a34345c44185800a526400285bb0b7e4d140c2849318820c5420e848b03362dbc22b8734830b16ec6868c388177001405d818529321e1c40fc1a506291e1ea4c8b3922161e1c62247f183824dda3c3c51f188d1d8e2b8853b0ef50616a4c8b8a817706145c78185017600123adcc4f0a722d6a10ec5050a5502ee32084210c7202ec26f84d7062a190432186cb0b76170435b819b035206941c88c13167a107487891c10b76170410e8787174d061621084df089200143ad8185062a066c0d28b270ec64a2a3c3c2fb146a0e844eb476388ca147c5b843158c8216ec31885bf219d06165b0818501aa2bbc04384952045) (q (ReplayFast.packedGroup 6 0x1c4037803f00e601d486f900f09620af41d8948485b70a9c00a810100e201bc01e807300ea246c2f0900f09620af415f82db116d12c61538879120e0ee41cd801505de227445784b0913b21e4153890727ce23a243cc8ed00291f8e37791e686df0e7ca6941fd86be445a00ac1fd06de22fc1cd87e30e1e07f400a885d10320a9c46888672ac623123f1c1fd0caa4174460436f83fa005415388d106de217440c93d1117a1cc4394436f83fa43bc45688a2802b07f42ff87e311920a9c4688601119a005443c41fd854e01c4037807300ea0dcc455835f074a0dbc2ff87e3201e07f483088b710ae197c79f92f1207e241a1b7c2a7074a0d7c44e895706de236a44ec2a7074a0d7c830885d10ae206479f93d10dfe4bc447486db120e24ec6e7889c91b70a9c01d803f12be1b6437f80a3109239a46af87410a461c423f1c03d007e1f8a455c07300e20dcc1af87312ac622aa463c6eb23cd22ae01d8d5f007e39a403880750ad6148473e422b90320d7ca5240158dd619dc00a8073208a3bdc11541fd807a09d415f81fd208e37aa381ce25192a09fc6f7409f813e344468984bb1a1d019633c84f1249d005e16791c880271b5c1af95910dfd004603280130022005ca6d46439032074a2f3c3b10e050dbe32d85e6854f0dbc15383c10dae472c435886910321d04321941b1cca236c41b88de854f22ac4638913054d231e46383a5073622fa489c395118f1b5c1e080650026004400b867121c6193c32a905d11de244c8a694db118122ae17288c7054e0e5489f90ef1155231e17283c1118e254e42b8f01121f1b5c8e548c7807200f4a0d90ef11560e541d288c1114609ac93c48aba8361c442c4905d121e50bc45548ad8cbe40fa2f3c03d007e559a1b7c8ad2ab20dbc7dc88690e82506c33883c90dc60cac8a188c71146179c45348c7aab2231c46088ef07561c0a463c03f28050dbe7dc86e3065601c403982ef06de21ac40c803b007e0d6c380855f1aa922b64a995590dc60efc4b189cb118e19c41d291431e0a22b415e83af2909272e1df86e3107e0b2c16688790ce2450c91288a292c71b8c45f88f912bb0b3441f49538dc60404aac83bf11da23e4338883f22860b2c45383b1279923b6080905090b7299c42d48e5881e163443048af86aa51922f0c03d007e19842f04861a24e40dc78f4837807200fc23d92d68fc7196c2ee4643807a00fc472865b0bba48042ff86430dfd1e2602190a88bcf0b7c2f3477f8cb6178213ec27d1bd91dce248936a8e070a9ca0046e79b620bec6e1464386ba0d7c45e44cb859e437225ac665054512c646882dd12c5124e2118f7e8833193c32b88ae878b431c38141cd83ba07321bdc43d0ab90dde558886686531bd408082dd10390a9e08082dd2799086638e8f8d0e21079e44685951115064644585931129062622d841882e31dcc97741198dde3e4a04fc09f1d8a12f4760409f8986130475f405b801e001402d809f168e06945ad85231649027e02d800f000a102432086c90c62027c0d2819f03562e3c2c18171171612b406a848f1622046408d8b83074a06162c48a4482e3003c02d809f034a06140cf8b61171e05c4588808b0312003c02b82190a5e47745c8418980b6027c0d2800f171e067c5b0818502e22c44045805717121d8c5c841718b8216ec8c380050812069434a81910d96067c32181ab07222e0c2de81f5023205c45c9811b017e0e7c52c418580b6027c00781a5171e00145bd80e1171614745c6859f1729027e02d800f000a027c0cd81851651027e04f800f165200140c2c523171d027e36486cb0222027c02d818901aa16840c2418982322c3c00281190a462c7a04fc005013e2cec2918c4e830b1b243208583000a102431884ad188e04ce0ee8890813f001404f851d1679046601c85c10b7e0ca204fc5210009016e02d80d9019e036c00780050812190431885bd013e04cc08c85a104322d1c5bd8b89171e2e4434a81f50a76125c5c984b51575046606d800f023104ce08c86bd0d92168458881710ab904665c585a31899027e35e86c90aae016c06c80050232027c0c28189026614745ad4189800a16f45ea869503ea0a9c627919d092e2aea0c2c0050812190431884b48267036400780050b7616f40998b7b17121a540fa853917262aec2078ad6826700142d2851d18b9027e02d80db001e001420486410c62027a08cc05b01b6003c00284090c8218c410c809f89622e2c5ab8c451892077408c405b801e2bbc02d8b01013e2c0c06a8ae703ba04ca04fc5a1013d04ce02d8b01001e2bbc09985a3161904ce00284090c8218c40b884b116122bac35e86c9160a155c08cc537000a16ec4df840f1351027e94c821880b72bac02d8b090a762ba407c800507f6003c5778409054212ec58185a112b9016e5758133000a0fec575805b1606035457382a515da03fc58484bb0541016e0078aef000a2c1c2d0851d1609003e02d800501ae03440f3809f256e2b9c34a81f516162bcc0b88b0107f617940078aeb02322bb407f81850852136c94e418582e22c04099c53b16110466002817116020fec1528ae9161214ec028d34f105d003e06b809f03ce4adc34a8b0b01a22b9c0fa8af302e22c042f2805100922fa40074051800a16ec2de803d0232254a007c09f01ae079c0688ae703ea) (ReplayFast.packedGroup 6 0x545c56386552a5241d2588c5891b9e02fc09c839b16224554a454b1182de07324a8c3b912a12c266bc92c520d52b8e2398f450b1649924a8c39b0e8d250e08983550645092e12594ee8a1b1434571493f8736363a308c11d0649024e04980b889bb089c30891aa8453457c98c8251045210e4379867d2a0e2c642a9952f026e05845428b1f09b924de1d593f104d60b7c8a58663042a519a492c5f11e99245605b948721e10da612a83689197140486b421987360eec10c48b38e821c4244bc3cf1f8d21d61d2871289d7140416386a089370efc7d74301879224fa142c50729ad087610e88b3074e0c04465821d1166195c0188035232a217c3d4828504be098c05f86d1112d0c0610e88b30cae00c401a83a91e4e217c3d482610509087643a84eb017e08741ca83a511964fc45848b1102de250c5498914843b087448a84eb017e21d40188b09075e02dc4a185891951087643a84eb017e087449286550e1e217c3f683010b16126a275c39b09d6254449b88cb0772099410e89250ce621d45949537164e217ca878b24964f13ac4a88875164d2ca61cd84eb12a224dc46588750f96218c593c70f0caa2c961368914926f0e6c01a803325e20b3c95144eb8c9e418481b8b2a89372c244a14301806200dca35421d806200dc593821d122a19541808b2512850c06240821d122a19545938679006200d401b803316521c4c42f885d10461fb43d487fd0f6e173c24d849f0a56254426f862b0d5e0a1418088b31196134c99c90de843b13ac5968943043a195c88288b2843b2cbc33c8037000a2cb44a18f5704be2c9c018803500661c4c42f885d10ae1ea43fe8f3f050a14ac10e88b30d5e24dc7e08f29295602fa597cb2d1652250a596cb270b12141ca6b87fd29fd2c9e33c8037000a2c9c4a18b2d11662cbc48a8f951e712cbe2c4850729ae1ffc3f68031006e19548b74b2d964e250c2c4850729ae1ff442e8efe965700d401b85ce9653163448a906b2a8252749624b27964e00dc0028fc11e712c9e1d388b2964b162c23987131f2e127a590c3a5073628ca15cd2c705f61e743b888ae8023004415c4b1f8022402a057c011015d2c760088fec83b300440ec4b1b80223d920c7c011031d2c660089434962700448c14b11802253aa587c01122812c360088f2e96170044a04475180221d42584c01129e52c1600894ec96030044aa345858022161257fc01128912bf60088f4a95f70044a064af5802240a2579c01120352bc600893d284db00441364aef80224eba576c01127352bae008900895d300447d24ae780223d1a571c01124592b5e008913c959b004483e4ab1802241da556c011203d209e0088826954700447ee4a8580223ed2533c0111f41212e008884a94b300447ac49cb80223d4a016c0110059020e008808292c70afc4ff493f844224fa4afccad04f637fa4abc0110d8e0bb4175826b228124fe4958f9f280d24ee00884691ff9249e04084ab25fa084420f487d808e21f2004c23f00110dbe167836e9237035c9ec4319806a0c62489c65127150cd636e8334920f170482144ed88ee13b21e1c6511f890cce1e1833291fb04047a848af828e22ba47cc447159923ce0808f3291df040488748ed820248ba190c10106410c9e08083268647040419146d382021b4a0ddc1bb24ed23a608091ea8d6b1ad435b86b90d664c1246fc1012195236e32e957291af196c5f948d1820240e2466c65b24892326a6e94c2918b0efca0b48c189fe47d245fc3fd23e522f6398956c916f0044236825b203d22be07c8116915b10049a248ab9146229e2f9908291470404974489d80220a448c380912a0651a243ec0df154521e60a380f90a761094958487387360e9c4b448659ba60f8c727461f8e821f0c16792270c3e0df241bc93f21391f2637091c889af18bc31a84d68f3f055c0aa87008ecf13a485284d5258a47e2393d57b20d2096c275865d0cf211dc83584ad01da10240028f9505910c9608083248c9b184443242e980220ba230ec53b2661002613d92ed001208022f3c031124d10963b387e5017a002c21245e18d9e0c0c8f585d5260e19d429f44b182ce4d02151d20923f212bc15185d7274910662ca89bc85c709fc05542db81ae4cd216cc44f08ae3b0a161c2b3055e3832160ccef19d60ab468442a7854e375c1f08dcc854f0fb4abe41ff838a518203ac10105c60c9a039c1b924ed01c60a6812480df1f243e5874310c615e430e8712807f337c6db82af1b7500f60088f4b21e100ee7ed8350807300440259034805f16248589438802b009423e8f432a2100460178879002a00442f388a6805f00542f38039002221cc0174039802a00f401f864d24021062017c3b907360994008801505de00ec01c802f007a1c3c27e885d10ae218c03888191e7e1d1416182c106fa0b2c35482d705b21c9c1aa83f10dfe1c0422c81570e9e1d2c3a487710f3e408408b81ff257e31d2008c261074e195c008887900de01cc1dc83bd10fa23f446b8f730b664184479885f10ae518ca2588ef106e23e2039c06f057e0e9c43c801500e623f4a3283550e4e0b741ae88d680e7098415f83a70cae1c3c038c01510ae218c79f874506fa0fbc16583550e4d01be01e803f002a196c9004011802a0a9c16d848b00de22dc15f84b10022255a037c2a7002a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c82674c049009e1352404c50710110e1e1768387161d33761dc8f20858b0b14163808299ab16243e94add8cf251d42694ac19582103c56e4ccda3f21a72660c65d246132f679f8cb38772557a21ac43518a91f4e3888857100a3c043e94cb185a20b3c5154cab8c9e0652654cca909650dee2fc837a995311e4a514c998dea15743668f350395324e70782ad056633b2028c44900a1322622784e2990f40945014c818fc210a263ac78b0f1a1ddc81091db0249255e07f929c81631b2c4ab401581620052629c14f18a530ce88d8c32972f193c5cb448d82ae123220cc593083131a611b91d498cf0e6c7c54127828e049a631c2372761315633c90a491bf1b6446f42a38cc60a8a2f3c0d70bcd314e06b8fc295e319245784c51a1ea4ce42ae4c4d88ca4dca5cec4c11dcd0a9e1538b9c89b3190431c84d898930e141ea4879889a21e2621cd15089a343a61fd4cb20e2160261bcc371dc6331c2488ec8959330fc5648aa7954e556453f4c3faaee2b7a61dcc99092a125c72f4c37986e32c42478cbc986f125424b8ec4869b49f4870834c8693073c1a481ca986b03540678cbc98673e0411982e1064130c66b38d5b05ea3522616c0e9219130ae0d58b92985316245594c278afe160435f9088983b3074768495f92be467c7744ba181aa0384678472d81b2036c719472b8e561cb43609164943f12ec50f4b8397062e82611c473005d30860a781551abd30762618d22983311a425743098612095c8f64c0d95da0c9a604c0d101ae31ca602cdc119c20abc6dc4c01980239025c1c0dd1705300670285e51c6118be317955497f308ec7044ba987d239fa5c9cb9317512fc671e8d4f0a4638ba198c3311fbd0b0e7f0817485830b0c1608bf11c51024604880b888fb12bc012847d220d2fde29d95608b0741c42c14bf38c6219042564bf1856a380a5f7caed06452f0608195088247075c3c6876d0f161ddc07c8123115e148c1ac8bc0970b010c5c24bed88ca51125f4c08100fa15aa5f2c16116e92f7ea9888c907ca395a14bc0db10a90a2614b828897b7096c27942c385860b025d9c28b0532192a5d2cba517652f6622f844086274c44189819697a718d4a8246e78dce34f469f82f51a812f360238045008233a22fac5f523da2f325c2c04717092ece5d98d39029634fa5e8ca8509a511fe26a845f08fd1e3e2b8835f130511fe33f843f89b2135423f843e85b3037c0eb878f0f221d3443e82d8979f130c7354ba5829e2e925e6c5c10d9d2f2e0c3802c9783399c1218df2977b1e641014bbb809a09340414bb7976e360417d8d868dcf1b9c17b82f91b652ee65dc8d5d048635125dcc2410492352a5dbc2f705f2360a5dac08726012e8e06f8ba2976705440a781471afd13ce02484f2975f0c4c05c4ba781b62e9a5d5ccb901aa31b25d4cdc11c4a0fa470f4ba7819e33325d0cba119ba033c6404ba582aa052469d4ba381a234a25bbc46316ed2e8606b80d118d12e7e0ef81e101052e7670f8dc107c638aa5bbc0ef16ed2e5e8d4906097270af483d83eb07ce37325c3c4ab2605116e027845b01052e160208cd49707034c06c8c66824f03e40934b77862647c252ec04714b92dd6083813e96e319747f24b6f905e1de4ab08785073e05da1e4c3c70792298a5b6caab076e2a0a1a4c34927892dae6e58dbf07ce37425b3c10106121b3a5b2c29128d12d8e70382391c3d2d8619e949a96bf0bdc17d8df096bb058458d475185ca1d425acc3c913150f161d2835f078a1c3a43cc4c310f12d5622484bb10f1299e2618a6696a72d4c5aa8ccb091e32ca5aac491092a3b2a5a9cec71982125c773495f9dd2130425d8d1e8e071c0c644895e968b05a407982e89683192431f9578963f012458f4a67819e21e250fc4492639285e124803302a247da509c5d7261222b436745ef81d201240b682e8852707a42f7804d08ce175c6ee829314ce4c2a506c0df092a246c3c5878d0eee40848ed929c940703e494e49f78ad22b9a3e4d21f24cd0e5e16783970f9127a67008e5705f235b24edca2505a228ca279c0e7010513be0268251010509f627984ef010509e6655827d04f209fc649427d84fa321a4b9c5c90329161651c82cd14c506565a08a1f032a285c5a289f70b12284c4f486e321d628348e389da832b25cc5a289f70b0a2d0450f83cb032a27a4501858d106d2a8e36b81d2916337e472182f91ac116164588b4513ee16141728aa3142e284e5a08a1f0b12284a551c18b15460e4a5a2cb451682287c5a4c39b07761c4442b867104ca3fe25a2cb450b12285a5a2c58d140652744b949db906e280a2c2cb41143e27a45a289db2ab227dc16683bf0dc6161441f8a168b0b22c42c28972968b2d14a898972968b2d0450f955913ed2d064058b4113ee2d0c13389e896871bbc7ec4b41912e25ca1c0c265078e0e0259fc2cf072e0df2509c9291426373c4b94b3b83e60d54190435b86b61b743804b39881e427c8b946b1859e1ac226bc4d70d3d2cde3348218966b1834a234b2f84d24e024b0c3c912c12cb612c8255053d2cae01880d90e9d2ca61c892130d960bb4587461f873e187a593c2dd06412c96019814f01ba1cfa246c0ff09192c66129832086ff1abc1bf4b118fc615b425c85932862273c6e780bf0b12028c58883b50ce609941cd84a103ba) (ReplayFast.packedGroup 6 0x1d6c49c40af801e1af4364803b00b742ac87c403b800a10245f9804f0096156449a875b0022123c28e8c448023013c3018559126a01342de89170ac24672007c5f5001e167c5ca8011001e17d427882ab1a22167c31886390d361adc746803b15ea08d45fe81551cd500ee35e86cb0b7a17040b38161169a00ec11786c28023003c2fa859f127a2562007c5f5000a00dc20486390c6216f42df800f00222f0c057852d08be182421e856900b612e426c80bb17162d1c24784e100861a744aa87f501ce1e1c3a68aeb169d02ee002840909b2016c5e180370c7218c434e895503ea039c3c38b4b15d62d3c9aa40af801e163400886410d9215f4007800508122fcc05780050b7616f42c48ac10c022afa057c6410c72134c364857d000a10245f98c4b1882318424784bb18510046007800508122fcc2fa80370c72190436485bb0c6216f449e846d0d3e2dec39893071d12063411a82510afa00445c58b9116f2113c24787d9008a1fd43ea874d169e18242698b8907f612ec9b38591156500462fa85bd0b7624f42368e8904a2095c11a930716f6003c002840917e600dc2df80110a5a182413b852f169e2d2c25c84d925a602bc8dc8b030a462c5c1528541266232245ab40118bea11b47448251046a01f42de85bb127a4c1c007881f18721b245bd80050d7a15ac2ae92d30a462c5c0d580111606021405d8005006e139c3fa87f30e9a40840aa933715ed003e2fa85bd0b7e2e3c623800f16fa2e3422f8609087a2d6c25c814903ae0014227800f0f221f9c2724b8d98ae31640028c470c7218c461e83fb09761a7470785e503ea2efa5bec5bb0b7a24f42368bd7260e0fb45fa45f5800a16ac39885f50b5213ec34b8b7d0a3a2e325bec6410d9215f40c680050b7616f428e8bd507ca0fb46c185890cd22b023ecc48f09cd17d62d58731031a001401b8409171e313c007845102ae16a434884f10d2e31641558bd7187a0fac8cb83e5048e1c440238c130e96215c2fa87d91e024d747d7860a8d87001401b8b9518ca2f145be800f0d86114c3cc8b989d1b03d42348aea9cd7003c7354e8b834a148459e4c39800a111c2278c38966316542c889228d87053c0aa8b308d6f07d440f45f5800a102435e86c90d8616ec35b8255061617d25bdc00f171603845bd4935800a16ec486840f12693a1618694b69cfb072c4464e6b800a00dc9aa4e6784ae0c825a5c04500862d2a732c29124992dfe726898c9273179449c4b4f969e2dfc0a58b46969f05240aa8b4e9cbf0f041dc8a949c9b266caac89ba9b8719bc4dc4b639b862d8a714c35f06ba25e2711c6dd0dae265a70eceb91d621bec72b4e0f8892109c87684e49c1b1a84901869e9c1325a44bb955912cd37f64d889992ab2262a6c1c6d724861c026a9c23d14b92a2636e8a889927324c7158e05056a33c26a3c6372099346e70b8e3d055e34c25fcc24917f108b62f9822c894f129c1ff4973806600c463b42799d3e37f4746827912e52a2636c8a88853b0a3414e864a99fb1acc35c85568a93360c22b8eea8a8b15242a24c1d983a12ec2608d1a93a7274c13389d096bf09041218cfc90df2d7c6a382f51aa520a61ae8a288dcb21bc82544938dca124a2a1c6cd0a06108c37288031052150a517c0bf04ce28ba1a9ca3904ce28aa1a7c353069e4ab452c4dff86ba37fa701c5b50cda54a2700c35f06ba28aa6ffc3bd07dd2f4613e8bd09bf30afc13082809be7195c7af4df189f619742594ded8af63cec7e44a7984ce29e264ec7fd193921be3a1886f1f35358e1df8a6094e711d42398a8a8c1f0d7452f443184ce29ca19ac3b706690dfe307843080df206c1dd806f1e3a3de41bf47bb859e3caa374c3c71ac50cd61688335057514c61658c9c866b1ba478d85310f760cd2495d0551e1e31521bfc37f2951150e2a1892a9bd711d47c394709bbb3a646cb85371d41376e830870f0cae0652218c43128fd375e92f87109ba30d5c16683bd2785358e6e8940686df0ee41b7486590ca3a1a5b5cd6316d5374679183809b9318d431e86989ac7358c72683ed1c45370e11d82451c0936fe60480cf19c136f67148e8507ce395a6ddc39b074a25ea1eec3dd1c520f7c6de46078c2a184c041440d8c0e10345cb4db988c643d26dbc463288936ce044808b18e536c631a863d0d39363e8468ddb25ad333632e8ccc9b0f119c2774d8388b211547724d8185ba0c8a6b1c3eb07d238725b2c6370c7e1a72373c2ef0dce2d941488023278d32c67c78e2507be38aa18dc31b1d151616658858486370c6c28e851f1ac50e0e16783829af33bb46cf85391db135ce2848475225d20b62ff882c9acf040491b4d6581de02426b0c205064132ae32b8caa9abb093cac24d5b8dae48a437f4d5987760f647424d558cd2352e32b8d649a8b1a0c6a24d499eea44423cac79509c935163458d4181de024a69ec0d1204e468a691c6831a4534ee6879170975b18d431e869e96fb00142048bad178a50945be92dc94db2a3caac8a6c97bf0f04781926e919323245ef8dc89a73344c8d04b03800a125c2478b029887310c22984471a39348e345864a9a2b3b6c77a85e51c31344e23684690d4130662328c189a23001422984471881343e3e287b7209d33be1ae835f144d33ae24882b092bb1b8c1df895c8e433c24802862310d2)) (q (ReplayFast.packedGroup 6 0x104e0ea85aa85b7096c12e8e1f04ae37bc1288e0503ca08d403e807903aa0804101827505de0be48dc8d4f192a104c13d8d8708ce02840248bdb114a1c0c6e08e051c3e06840aa8da31eea047c6c2802901ee0cb420b920d09161d5416d44139b6a104c6f784e719ca012445283ed1bed139e2098def1b0e0abc6f4441384b652dc7f142b1856233ec73b84bd1cdd0ac61588cf7097633e2158c4c1179d0a5e5b98d8c83d7104c13583af1042082c05b81eb1c764b8c21741eb875e09ac410841303d629e435e921302fe3f349d181e90416078c015825315d202dc0ef8199173e2bf425791e3052e1cc4554429783c2077c1d7826b10423f3412980b7095e116c60c8445091618bc13a92ad0df20cac14b82b1174e02b43af87f909ce355c6ba86fb1af50ac663d8c790df631da14bcbcd056214bc14b874d019e03545d5851f19751d3642a8a8d09ce1fd43a68c9f198a285c65b474d8066054c28f874d199209246504a8d806632fc65c8cb5191a054c9724855810e4dac8b6875910aa39cc7678a171dc1215628f8e750df63b9214bcbcd052e215454693131a3233dc37d8d1c951b31c463686fb18d521566908cf90df6349a14bcd2b19f631bc6998d2502a6092414b42b1979a106409e82b11576051c5468855186a2ae4637485590aa330c42a851f198d2aee70a851f1c252ae606d8d24951b08ec11e8e8094f30ebc13588210826082c01580b70cca18f4a40462f85da060c8604413816e0ebc13591c3075e2bc47c8826b10423f3412980b7007a077c31781b3082629e2535c8d51461290e30090a093ff195c58349a98a024a324b1c58d215d24360768e648563335c63f8d9b056236723d5cced065a3362304c6091ed51e7e3cf836307e10a0632b91950f560a02405d25f21dd2026025906c8f8b11d42c488088a3343047888f14866705542f340b3816626a216bc357074a3c141f78619028749443e840b381660ccc55e814314d63f3c89a83af05ad050e1998abd0dc6050c52183a50a320d5c78389fe82870ccc55e83bf0dc64fcc4ff8671228504260a18109169d14661d783a51f9e29ac3388fb91e0a21ac32f82bd0f6e54649f542d7948638844ff40b3951a202c0598ab90c9e0e6c8338abd0cee3bdc4d440b390162a3428c80b32976290a059c5c3151a0e6c1dc826505de02cc4ff90ef0cae07dc15b885f10ae218c27e82db0f523cfc3a28759050232cc1f7879b04820b5c10140b39646437c23382dd121a54ec059836705891466546880b057a258c28c85ff0c1a2aec36c87c506aa0d7c6d48a428f8b0e6c1dc890d0dfe21243e1861f1966290c16580b28a330e6c1dc8b2314860b3c1af92f1246a333c3e2861b03e64844a7286b3267214649bd86d91575202e546826714d50cce5c48a8d101642448798a6b15760d741cd833297130f3c4aac80b1f8d032e87f895501952cee431874510be1ea41408b3b07dd2df65be8c9107da32125becc8f192e0f946414b7b86be360a5bcc0d5097a10925b9c5390a6e39ba5b3c65515ee2c3c49b8a4496b711b46e490d0958b05842ef856b128a11b46e449818b22260221fc679087d22ae5238ac520de281a20cd38511564e1420c859113652d5e08093fe969f3df492d83228c07197c3014b4d8cb6181c34c4b4b8e624a025a3c3a712c92cf61d283a713b12ca64a38710963b0e945224b178776358a589c3a713e92c3e32a864f157d2c1e1d3926296070efc4c84af78cae195450040b181621be2577d13f28352ace1d688ee9513099c4bc4a7983062f2a509c67d21ee494c21c853f0a1e2a124acc8d5132d20c6418914892ab026c2fc493d8ac22a3249cc267144924d64cc82671315245e04b939e915710644da454581d2429a002c0050a890a76002829c909b00145b3484b800a2eca414c0051a81207e0028d22903b00146b347d9800a35121c3c005070d1f260029324851300141444787800a48823adc0050f910a4e00282928dcb00145094093800a024a2f0c0050bc11b3e00291e48653001419446cb800a2072364c0052afd1b0e0028b0e8d7b00147ca46b7800a4e3234fc0051ead192e00293968c830014979410f800a043a181c005060518e600293048c6300149394609800a487a302c0051099180e0028f5a8bf3001432545f5800a1b3a2e0c6570caa281a2dfc5930dc916f61e091428b7729e454f43fb87f610a22acd4d509c9152631b863f0d311216012802b090a212a2a0c10721a6495409e452d8cde3eda26cc6d906c2181437f44a78ac2270a01dc65f04d600ea251c3bb133d124631e848715de17e21c1c56113390aae4b7859512d90a9636b86fe84ef1b5c8da422f86be20a20fac39f070501be1cd806e831b41ac6c7413389be1522091c0a11b7d02c632f80b081c71b5c5444095812a129a05dc4a31b6d02be0a7812280771c24594401188c222aa007c3b1162500160028603001e18e431880110b46168434c4011800a004401d4005800a063458e8133001d00160718005189e114400780af188e07d4583849101b6139c3f99021017507d60028c4f1d16003a0c6c005081213ec5f940e3801e168c62e40bb8a424cdc59e808903322dca057c0e3001d016e640873e801f1af4364800f015e016c008c0bb09f6163400840bb8ab2180c027804d009616f462c8bbf187a) (ReplayFast.packedGroup 6 0x368c71f85ad004a33c406893fb0f161e343b0876d018a071471582db16ea0c1c25c84c31c622f6499086f3080a20740ff82a6860f4cac05e82b5192a001c702819f03460d046a78e252592387a16dc0bb1b0a00346d180c5038a38ac1618dc1062a38e471f85ad004a33c49fd878b0f6214bc8198e31026b130c1e0859c818b02ec6c283151c7200346d18e3f0586370471e85ad004a33c49fd878b0f621d843f0810702c245ac25b852f1c62130c99588f90b2e3254717856d09562242012c1c3185900361618dc10176361471e82db1c7e15c40068d3d19e200940e48e2b026a03140eb878b0f061ec40bb83bb0b3504d60128e3f001a38f42b8816f01763614198852f02f204e42cb881108621e140bb40c59b82035c64a80bb1b0a07245f084e9098e1334183829d1961009618a8e390176361416d82c31b82003469e8cf101d238f40b78be1004a30fc2748890801b38f418a8e3905b638fc2b8816f0586370405d8d8517c212e4006802519e2022c9fd84c30f1638c43c184b701ee05d2012c16101d2473c06280211cda3dac7b381af0a8e174a006c4b91c7a0c5471c82db1c7e15c4234816f058602ec6c2816100962f845ee800d039203a47158025066215342a38179026a04e485982a706aa0ba452c863918024edc7028d4f1502038c19787010a3646b2198c0bb1b0a0c5471c82c302c2547a012c54b264200948f7400d897238f418a8e391c7e15c40b782c31b8202ec6c28cf1039e022c9fd84c30f1638c43c187a10a962f6421d81750bc60cac1a3833d001a38145b1822285b716b4161c1dd062a38e42d08e331c7e02ec6c283310a9638c425d8449008e159c71e804b058615c46d181990d6a353c1bc803319e22e8416d84e109c61fcc11a902126964db464a42c3862a38e405d8d850662152c29782c30ae6368a35ac07309a915ce2d08e331c7e38c425d8449017636140b08597102620543ea8b7926660fe46788e2f01ca4ee4961949085870c5471c85a11c6638fc05d8d850662152c71884bb0892159c29781611c7a05bc0bc9365136a204c3b387d526660b0a198c3151c7238fc2d08e33017636140b08e3d0096086c6d185710662353c07d857324ce05040138afb0a1b02ec6c2810b1c6638f45f0850d192a06a471283a51306040436788ec8ae706fc6788ba1011613042b980bc866302ec35a8d84862b02ec6c283151a9e554c19886b583ba4e0a198c3151a9e157c198461d88d613ba18ac51f1c790b6e24a82da85870fe4161430781ae034464a91b919e10b0e20b8e2e81770b0c18a8d4f1c7a0c1c6d180ff017638cc71f85710a1a069464a43159c7a0c1c6d180bb1c6638fc18a8e31097614ec9b29193105d0c5671e83071b4603fc05d8e330a3e38e471f85710a1a32540b585150a5e2dbc0d48e24860f06ec0cc8d4f1c7e02ec7198cf117422d5471883071c5e06646a78e3d0a3e38e423280bb07fa0c54297937526410c560cc8d4f1c7a33c405d8e33105e1de4810936d05b50c1e0cc8d4f0a4638f205dc5a11c7238f405d851d1c5d0b6e0cd8c948177168471c8e3d0176147c6a740bb81760ff42d082db06624d6a16dce3f0b4238e429b814d1c7a33c40cc8da30ae24f9205dc5a11c7238f428f8d4f033238fc2d08e391c7a04842aa85371b4615c405d858106290b0e6e08149008638f471f85ab0b5a0b0c1838cf101d20b6c71780370a46353c0b3819f03422c7c64a823501ae246c24b93550f1a114c22390211c8238c48a786a50e050b6e1838cf10d6a0b6c30e8c871a9d1ad6297853b1c620ff49ad461d81d2246c64a81a325f232c216dc30719e2025c0a48e3d02ce067c58f8c95046a00c406b891b0f2247bc718853b14ba31d416d8e40860f052471e80d127f61e2c3c6876120420c1c64a808726d64cac986848b098638bc99c8e30860f05249fd878b0eee067c6a7882f17e214ec9ce8e308587368c07f8dc11c7a38fc2b88307192a246c04482c2860f545c6e08da31c7a38fc2b886b501de052427883070172009404293210ec638c2183ce3d1b82368c71f84f10ae21ad407783070e5a18747188b1b211a059c5f8472d9b8203449eb8cf0860f368c6e08e3f09e2197c3268bd91c62187429d80d1060e02cc67882db29911ad671f81490a5e255c9b1877b0f0233c404287cd0b2e12e49cf450d8e5a0224254c49523a2029a198ce3d0a5e38e428e8e2f0662361471f85ab0b4e15540cc939d1b4632542b880892a010cc67ba810102b6040c0258be10b56169c0ee8199221a06940d384631ece0b74712923f103a2b5c43984a90a19084e20d8213164d07fe0b6846903fe033406b80d10d6a296464a8cf104aa38140cf81a30386071c6f78d4f1c4a361471582fb066107fe3a68d8503fe070c7158cf1241e0ad4702474d82da05ec08f81491a9e38fc0eb8bf10f161ddc501852f0a7622fc71846b581be03447198b1f19e1174e40e8f7489cf3df4081938306860ce435a85470be90c1e06f80d11c6633c426693d685b7096c12e81d505b638bc24b8c9518562fc216dc48b01020c1c16d85c3083d0c1e12d825d1c3e095c6f7807901021e743b8841f0ba6104c1838d4f05f24bbc4578da327763612183c25b17c2097403e808103aa52449a090f5005214bc08f8b93035606841838c951b4617d43b5854d1b09))) (q (q (ReplayFast.packedGroup 6 0xcc60f393df1109027e02780490632163404f833124ea2212198c16f031617f446c409f809e012418c801f00da16a476a851d0a3e027c668841b082e069433088d28323012402784d500d201b40c88923066215ac2d4836983ba222a198d3ef11150646024804f09aa24b40c88ab51241064636b856d0092012c40485a321f616240c881cb02de05fc03788f4865f19bc6a54319983a34ba17bc1b321b206da114c6f10cfa3eb4796915f0452541c128846d214a15a413e808323ce4164a0e80e501ce4c8c1ed8891119108a68af8fad04a21bc433e950722f608a4287856917a10a1e8af8fad04a22024098827d142507661af86db0736187c3e888490f3e0fbc1f881d31e16037422c955682233dcc382873121e63e4c7e390970d661b0435f8111212e43cc33f81d903ba2d2a0ecc4f125b22fa469c8b5b0c2e0b2432f9048822313c4674865b09a23ddc30a8613291a076421f85ab038e07245ed918502ce2cbc08886c3150a0a2c143894512564ce43bf42f582022bb42fa42e39ce23a0c29d8d92858719dc34f42b99b760e540ee8181036606c4a658d4884ff37540cd8cae842f228c2fa41ef8a0e11cc86d41e5aa8219e435b8f7680f7039407884f50cf201e403d8e0d0872135a0d5c6090a9a447a09ec4030e1d049e32a8c228247041c88640ad8bae22b442640ab820604fc9e282c2803b0074681812319fe02ac7428cd28157012c66c812319fe01a403580ab06563f7c17783728157048c67f806900d60dc200ec39b003a02b467080ab034a334c0cd804d19da012c66c83a705723394093821527e202dc47f8d7711e1049e1d3801d015a33840558d31034a334c0cd806900ce01ac45490bf0a46539c68b8b771a8d00760568ce1015606946988cd3009a33b40258cd9074e0ae4672806b003a085c05b83a50b1a230a055c127296e31cc0568ce1024e34c40558d17092e066466d8db3024633fc0268ced05de0c441718ce4815702b467081270332336c6d98c73024633fc0268ced003e01b409e82ef0622339420b827f091602aa09ed4b7024f31cc0918cff009e347c0268ced00963364034801d19a6049c672813d03564e9c69b85e506d217ec1d288ce8357007c036841b19a6012c66c82ef115e1dc43fb804d19da049c672804f1a3e170c2eb8d37047a1794226860a824f09fc15c40ad872a07540568127296e06da093c0ad024e3394035801d042e0a441f5800c824f02b40258cd90292013c68f804d19da01a40358035046e049c68b81ab296e334c15c832f04ea1dc45bb887d1a5106ae0268ced015a012c66c8c7304fe0ae420941278662334ca5b80ad809a33b40258cd900d201ac0568cd3024e302406e8ba3001a079467282b904ea06aa0f2c06900d60a440d5cb770279049e177804b19b202b466988af0ee200cc0a4804f1a3e0134676801f1aa634dc0938ce523c604f61988d16824f0bbc0258cd9015a334c45787710f3a00cc0a4804f1a3e0134676806900d607bc11b81e50b96080c43e874f18e6170c69484472742345a056c2ef009633640a4812319fe013c68f804d19da007c036831119ca049c09e8c7304fe172c18c879b088e1d6468b9353015904f6093804d19da048c67f831119ca08dc01a804b19b205240278d1f003e07bc0d58d2926ae04f20d5c44926a904f608f8d16824f048c67f831119ca0bbc0278d1f009a33b40258cd900d2019c035806d181203740cf800d19b6049c5d7827523121e5c3bb89570a7634d2093c06700d6466a091c04d009633643d58431024e048c2028cd2824706ac6398031009e347c034806b027a338409182f5088e112468b88c11a510bd6218804d009633b466c814b07f203fc1f48cdb0342340a09ecc73009633640a5804f1a3e066466d8d31027a34d20d5c1a5035613346704127803a01ac17782f519ca085c093829b0522340c1f3800c824f01ac177801d05ea339410b8431009a012c3d58ced047633640a5804f1a3e07bc639803109b6334c09382f70efa340c147800d01b22cac52e84471a6e4e9c68b44db85de52da266c3e91a050bd6218804b19b20be417a8cd31a06069c0d581a119c230249988cda8863012c66c804f1a3e14e4696852f21f1104ea5b8cd2880b433409343f984760cb43c443318a4634c2197c2fb115d0c56188927c861b19e4302430782ce4e0c7be81031eea3d9c2a3881c860b48748d142db89724f5a0ffc4db12ad05061968149234d04f60448762823f011c01b844726a903160ab845926a902ee1e0952a801b02ec6c2800d027a38e40a98d4f0206056470f81571b8203140a2811f240e07740d281a7060a0a7c9bb8e25071a21ca09ec00d017636145f0813d1b8205540a78e1f1a9e040c16d800d027a37040aa8e1f017636140a78d4f02062d847ba830d196104f60ee8e3d018a368c71f85710b4238cc006805f028a02ec6c2813d0a5e05e42a58e310976165c4da88130ece1f5499983f9292238ba09ec0c51c7a368c71f8571001a051405d8d85027a050407b810b0afe1432062c0c503fe3702062c0c501763614083800d17c205540a784131c3e353c16dc54d0587151c31c41ff801a38f405d8d85033201cc0cd8d4f19e232540a98e390b4238fc7d58e32818b02ec6c2800d028a086ca8f400d817636145f083151c7205841618dc1001a) (ReplayFast.packedGroup 6 0x27fc77384bb1db10db60518507093214942af923d03ba21844bb428583de170c05188da83f707bc2e180a3155107be367827506da07bc28383c3081e161c1be849f050a14942af80a303f63d2444f44bf814616aa24fc3af04d6161c23987ff0cbe515a1bec3c303de1b3c1be836d120a09d448481fa87870df4367836d03de2a542c483c30b9217142c483a50e2621743db91bd14e215cc4d843c386da07bc1e184998ffa217432788748787193c1e185cf102e217443a43c38c9e141c29585250b660bec1798713093e21721bec36d03de15b41be85c70786215caa6839f0e250f0e0f7836d06fa16cc28385c90b8e15b4aa6839f0e2621743fe8525059e141c37b875286fb09941be40fd81fa03ec2bc437d8a0e07bc16785b307860df43a943c383de0b3c1cf871486fb07bc1678f3f07860e7c38f837c87870db42d984730ca220cc207858722e60f0c3628b39104a116429a87ef0932036c25f85588e3f0dd472f46cf8d9e281c0f785c30b12449c42f87a911551b3e1b681ef0e3e22d445c81fa893f1bdc42041fb8b0e103c3288473074a1c4c093885f10ba208c3f687fd22e6127c9ca86cf03f6022422b80db205d1c7e47281ee8e0708a492946a9875e4fb21b6c1ef0b12193c1b683a50e260d7c42e910310321aa40e9436d83de162432783c50a420db20f7ca4703de261a367c5070b0e103c8bc81530a4907be05181dd0b0e16ac2d6855f09be07ba112c22503e11b0e2c7899a8d6b4964877467f8bfe4c9a33ec5890e1919ee4bd955912f119666ef8d428c4f1acc76f426984d2454219dc33b164d185ea4181b28c1319c45bd46078d661aec1a745fb85ba04049c187c906860c8a2e9c8d51505083e1b2820f164d172e37a881c8743060441e42818742098c140459d9a8e143493d457b8c4e07aa2b9c3cb20010a1e21c8229050e1552094c149206204a2114c43904510bd631f863701d2181200cc01905e907ae00c81ea8a3700645a640b1803202c201dc0190075121600c84848a230064746450d80322d12284c0190c0d138e00c94b0870f00641c342c580320b12270c0192855136e00c8bee89af006460644cd80322e7a244c01913ed09f600c827c887f0064452403d803200f2218c0191275107600c889c882f006445b42e980320ba2209c0190839101600c8510831f00640c7400f8032003a201c01916090fe600c8eb287cf0064361438580322c321c0c01929b50da600c8b0a866300643a843138032235a13fc019160109b600c8afc83cf006457d41bd80322bd20cbc01904d9064600c8aec81070064575406d80324bd2035c01915cd019e00c8fe2809f0064566404d80322ab2025c019104d012600c8a84805b00647b0401f803200b200ec0830033006400f801d0092077444640498092012c73e401d80920134033801d0032007c027804b0aaa16840e58179112a16246d68de326c6367a033c59f1011006600c80670096007c024806b03963e644348741009a13eca0d888480d700640338595009a16842d2804f00963bbc7f98eda80cf007c485806680d3553c0d740679116012402581dd0395007e00f80670b1201342c684fb003224441f380b280cf0134278806702fe062c297816f00321c6420c8069156a248a034c0191f3221a47d3806924e22252034c04d08ea11c427d891080cf007c0338069066214bc00c81e702de17f443f4069803e019c198804d09d20642033c0190dc205bc026806900ce01ac036831303ba50dc1da819709d206f42c885090e3e21a47d3857b08e617f447841bd8b1a24420cbcb310bfa23ec6b988f480df1624700401f809a013c025801f03aa06640378197037a16842aa85a506d222320cbc04f0092012c13f8d6d1d6e36647548d09010e033c07c81470a76130c3b280bc80df0f0400c401f80320f0400f80190e3201bc44a818b07b2013c024804b1d6e36647548d090a76130c4468f2d111501be00f801900d2019c024806b00da15b4189806f072a06840d183852a4e35b475b8caf1a12164c629406f80320134037888d1012157c2cf86d71d3a378c8d7926a80df006402686e10a12454c278888a803f0064026804f009650dc0c0817f076a007c46c88fb0aaa23dc370850922a613c447a401f830205bc00f87cb10c6006402684fb00de244432a8ed6803f00641cd83808033028c00c83f88037382c1968e4e8033006403481dd2ac6547a00cd563082600648f3818b0809006620995630cee013427d84f10036006400f84890806065a209d5630cee013427d84f10032007c2098c270912100e30184028827558c7ec84058dde21ec446833510fd100e33d888b1132225443b8885111a19ac2da82610cb2162c6f543f987f201340348067009e0124025806b00da007445083310396253c0b785891526247c274892d1db2130c77843f980d2019c035806d03ba22820f7c65103dd0da6027804b1af101360268049009e13544af83690b5906462c68884813f0af4267404d8e6201340c8804f0092162418c404d8322013c02680490096027c4a7866f112a0774a1b81cb076a05bc0bf88fb07f224c4404855f1b0655641aa8c9911c10fe62ca85fc813f0cc404f80a28663012402581dd22ed027e02780490632163426a8331013d0f9e027804b1012538c28593df11b21574aac86f511b9)) (q (ReplayFast.packedGroup 6 0x29c5d8821702be0cf45ff81ab1806004411a823d0472305c5e4806701ce00e615a8b14802308dc59980330356300c10b815f014e2ec40228011181e0cac02985b90b6e16d411187a70f421e943f582d904aa0ce45e4803918161154905874b15f2033406f80d508b62e0458a8c07037e473c25c84268073118c07a80388673085c16c8255065616e42da80a71762088c3d08237166600cc0d58c03067a2ffc0228011181e014c9e08c0b08c62bcc1f28b8085b30cac2dc85b5014e2ec411187a30f3206ac601821702be004460785b31736318c13a82d908aa11646058c1700d609745e48b7704f62be2004c799204216cc9ce933915f2122c00442d9865616e42da80a71762088c2d98217046e1e9c40787a5166600cc0d58c0302be0114029874b019a10fc3058c16846f085c0538bb1065616e42da85b302063dd490382ef173608dc8ec42178022303c10b8b3305b20be62908c0285b32f8c0538bb104760cac2dc85b504461e8c3cc82171666080c5cd8d810022303c37d8c1708ce175c9d3802b0835080e2dc85b305f2080a10bc011181e2f8c37d8c1715ca06ac601814d1ee906e612d8066829b119c59380ad04ae175c9a640a786822f8c0088c0f014e042e37d8c16814f0d1c5ff834117c605340858137027204c40358c0b014e153c60381b901aa036c10b40a78022303c085813100d6302c22a852f014e09441a38bff06822f8c1a5834515ca16e42db85b50b66172c2fa8f7511462ccc5cd82f904061e5c3f08429180e0f8c4e580f11701042e1a58011181e2b94085881d1eea0936599821b8a3e3042085c34b068a2b9435c810b043606e46038461114d086e1a58ae50436302c06f80d517022c540df875a84370334128846b15e618745c0812d01ae034410bcaf9258a2c520dcc011181e112c02380a706822f8c0298ae50b7216cc0dc8c0305262c9c5cd8f75006a2ccc3a482f9177906e60088c0f0896011c02985b70b6a00dc03187eb0ac210a2053c34117c62b940538241048a042c5cd8bc90526300c0d5c0110257303c042c51d182100460b08011010a2ec41a08be3014e09242a3933d182d02160088ae5047608dc11e808517c62e6c60b86f50a8e152c19c846d0bc1021611d823d17c64cfc60b4011802202145c0832b0b7216d40958bb104461e843c5816100a62f1c9df8c0a8023021419585b90b6a04ac5d882230f4e1fac00885b70a5e04e42a58c15180e4d9c2168c0b0972130c58a91cf0a8a06b2042c32b0b7216d40958bb104461e9c3f585b7010a14bc09c854b182a301c9b3842d181612e426190991629021619585b90b6a04ac5d882230f4601140088b33006616dc10d8b6901f61cdc042808b24322c52095c12b1702168c60d41578a4630420a6c3e11791052e126804c828b152c603804700a6017c226935882570d1c5ff834107c62f8a091c0df01ba302c5e4824d0861029e572823b049209045d88c1717360d141a5821680bf16dc2da852f0a96301c226842880bb08e411e8bc9082e305a008c01100be2e0457281dd060d004602e8be302c22b9411a8245047609241208bc91762305c5cd8431068a0d2c7ba80ad08da21346058c03003a13cc2a380ed162a004457c8ceb180d017e7ba805d17c60cac2dc85b500be1e841118bb1068e0f8c5ff405f80ba2c9c5f1816100a61e2c1f68bc904a610c45e38c0a80bb05840298ae509ce0d0409c8f75176212c41b28311008a4b646018b1b17364cfc9df8037046e077460582d91701014e2dc85b500ba014c5c0814f02aa05245998be316a2017c19583411eea2ec48eb834280bf014c5c0814916a2053c599815517c6055c607814515ca02aa029c12b00a6015c5a8814703322cca02bc1b90245014e095805700be16dc5b4805317c605640a8814b181e2ccc5a88f7d178230540df852f0a962c54603805589860c12029cb6900a62ccc0a38b5102a6303c0958ae500aa04040ee81aa80ab04ac1b540538256015c02a8053028a16e42db81a518222be40448499093e2d440a680ff181e1ccc3aa80a7092a1684605449f9efa040c3f881bf17fe2c5485e82b3179112660d28af9011204ac02b805d028a0c441a18b9b0f361d64052827b1c922f221a1c5b90b66127a095c05700ba16e42da832b0256303c0a9814d02b22ccc5a88be30332040c1a0834316d22ec411187a32042126224fc2ef0622127a24ccae5034a304457c8089014e4c3424584951806302c6dc8638825712645a8814716660cac02b805500a616e42db8199034a30445b48af901fe0224399873b0eaa1df4986812b180614bc25844b7811212b60d28af8895306645b4449f84062e6a24cc1dd06560154029805d0b7216dc2da8499162a127c07b810702062da4599808b02a21cdc5f187a30682088c5d8449f8656017c02e814515ca16e42db85b524ce12dc7b3852f0a8e301c40e84290fd21e94111849e8933017c02e814515ca16dc2da80e5101a499c25b8f670a5e151c603881d08521fa43d28499093f2ec41a08be31eea054459944998b7216d4111832b018600847b5440f8bfe4dba1e1c757178d0df62b880fb06db022406d84a8850b0e940e990c71e1907ee2e181ef238e07ec0f7828506da028c27d865d095a02d45d68fbb1b910db62e181ef03f61024686858909f6028c1b68a4d13ba) (q (ReplayFast.packedGroup 6 0x303c0ab8b3302ce00dc06e80df0246019c5e48c0b17622da4288814117c500de0ab8b33006e1f7c0268c0f00222d44021805300c608d40238bc9048a08fc5f18b9b06223dea023c01116a2010c02987df006e018c11a804d181e055c59981670fae1f842188c0b008e2c540738b1b00a9011e0268c0f02ae2ccc0b387db0eb21f5c3f0803700ba301c02380ed0ee62be202ec5b70b6a12f4213404d80ba0132033c0d700bf067c57c405d8fae00e45c0805d16d200e45c087b30f1a00445a8819f12362be202ec77700222d442468c1480731f5c01b805d181e148401c8b3280bb1f743d280410fb61d643ef87d7006e00445a8804300a616e42db85a11816017c06680f101ca03ac0318bc9162a2be402e8245047e02a40438bb117c62e6c13a8733062a03e4599405f8b42302c0b587dd0f4a01043eb87e1006e00445a8804700ab301c9bc8c14808f1f7c3ee801116a2010c02985b50b66117c58d823500c603845e48bbb0106094c5d88be307322e6a020c01116a216d4228844f08a6111c6078c0b182e301c0b580f30c3a14343528bb117c631a45cd403980222d4402185b90b6e06940cc8af916d2022407f87328023011c5998103002201046038551181e00e40428c0280830104008804716663df40df8b15178214bc60a805716d200e460185b7088e015406784ac809b148459940418072300c095801100822f0459980478072055c60140418072300c2da852f0a963054603844707f61f54409804116d2011c2cb85711821011e60384bb181601162cf8c1a808300e460184470b6a0fec3ea88130082070c0e28b15026a2ffa020c0111efa010460792df036101060088f7d16660be401cc011008a3df40208c0b00722f242da85b300be05748bf910d008e1fdc3ce804d182e091c22b860a809b0084013802916662b940338be309b6091410193a71735011e022801100be44340108027005245fc0ae804d16d23df45998ae50ee2011c60b806717c6136c9d392ef1735019e2878acf00ea0c0c3789348808f0114008805f22fe3df4599803300722f240208c0b01c2091c0a2804680bf01345b48011008a3df4599803917922e0402f87710f5a0fb4177836b17c5017e0228041181600442db87e500be447c297854b182a4d9c603405f802201147be824d181d013600880451efa2ccc96f80478436303a022c039179200440228057038a011a022c0451829011e07b8b80808b2da40208c0b008a303c22a8047180e01340df8b15098217b439a404d808201142d440478082302c0228c0f08aa00e45e480e10b6e12ec2998305162a06fc2d4404580722f240088ae502c206ac5c0804716d2011459980ab046d011e01c8bc900223a5c0e1804c808b06ac5c08039179201140458216808b03ec0d58b810066010460580530b7216dc5e3878b0e66011c053404180722f240088041181e01145c0817100ae3dac7be802926ae06d2022c041181e00440ea804525be3dac7be802926ae06b2022c039179203740208c0f02c200440298ae50b7216cc0228b3302062f049e2854701563dd45f182ef109a09140eb8793173501160228c07008e00e45e480dd0082303c0b0801100a600cc0eb878b0fc2305402f813f16ea019c0148b6926ae022457c405f82c216dc2da852f00be10b460b84c3047a2c545d88251163d01160208c0f0a9622fa020c46300722f240698b81008a02b402080c502be08da02dc5b70b6a112c02d40c580223df400e902b01de06b2056c03300622ccc57c815b01de0072020c0ad182e116401c8bc9048e01140698b8101ba118c1548c0707fa07a4097801d01d22c5402080c483d3014c9ad8b1500824d52056c0d3170200e45e4801115ca08e41118bb103da301c05682a9048a08fc5f18b9b03d223a449286e4815b2b942da8033006a08741278b33173617c401580ad274d0aa602380dd00a616dc2da873f0fc210a42998c14849f00d40188b9b170e2be20f6c3fd099217440f6423980722f240088ae50896301c1fe84c90ba207b411e8bb083db4d1c2f981ed098a17e2022c0391792034c5c08239008908f615682af17fe072458a423984462ec4127823787da2f8a111c2af042f2c540e480f787ca2ffa022c23500fa01e40698b8108c600e45e480110b7216dc815813b1efa2da401080f71666085c0198be3087e296460b8bb108b201140618b25162a022c39940d388c600e45e4801100a616e42db815d15e6015c079823516d206ac8868f7d004203dc5998033042e2f8c21f8a59182e2ec422c804501862c54069808b1df5085e01086fb182e18745d882af01862c520d5c039179205c60e081bf009b2ffc1598b14807300e434b8c1a807300e402685a880cf16e42db813f01ee1ccc154404d80722e040d58be318160584232804d182e096c5ed8067162a03b457c856b0b6e14bc2a58c15180e2ed43b49366809b058406f801100a616e42db824908ae01345cd8253003a13cc0768b1515f20104018920b010e051439980f7027d01361248011006a05145f28bc116d22ccc0b88202807306ac5f18011042e303c2328417009a052c60b8bf904a62ec45cd8223223e07040df803917fd088e01a85b50b66017c0a283990fd1085e078815d03562f8c10b801d04b6042a10bc467021506ae008815f1c91029e2ef8c068023) (ReplayFast.packedGroup 6 0x130c74a8d0303922c7c4328365015500d660f938309723a8401c8e952132340c2618e910a9e00d201cd38300323a8426f84bb1d22152c2d740198032169c74e80191d32147c6b580391d3a006474c8c1f0a3a3a3c0ee846321ea00d201cc0191d323a7428f8d6b02ba307c13684f71eea077428e80351efa3a3c2008365042500a66b5851f1d3900660ee8e9d003205749c18d6b0a464d0474740198b423a540ae8ea10a5e159c2a58e91089212ec00c804b001a038402080eb00da296412e8e0b1d46179427290ed085500660ee8e4f0a8e153460f80450052008400c8038808b3a842d08e950a5e152c7488c1f0082393c2a38e9d02ba04ec0cd85cb1b5605e43c740419d3a50a465640399d3a3a8409b81071b5605e42b88e00806b4e0c01a8f7c806f0fb400640358b963dd2018d1b9183e0a2c14c864127ad00b612b85d72732478a008c63f051a024a004c011181e09340048011808a00e2004cc0f0022002457c401180be00e401b8c0300222d449ce81a5033e301c5c08b69089607fc0204009807200dc60180a100122e6c0188255005900c60508009173600c401b8c0300222d4457285b90b6a2f8c01a86fb182e478c2eb802b08020ff4184915b11d2301c2fa814d0896010449287e917621e947c44035806e300c01491e3021500c601c803718062b9411a802d17c60924122823b182e2f245d891e300520a4a016c165240e041499d81b2801300dc601803908c6002411f824117922f8c07a84e2801300e40088b510012305c22c86fb17c600b43c88c1b0b4a246c5c0402d805a00dc601803908c600445a8804300a61d3c59580cd09c62f22004c02d007200dc601801116a2010c2dc85b70b6a00245f18031170203cc0b181991b0e2da45d880ff01125334634403180be00b401c8037180600445a8804300a62b9406b805b0252301c195832d03da2ec2004c05f005a00dc601803908c600445a8804300a60594286841300d62e040668bc900b6075c60380090f1900b601b8c03007200cc5998035173600c457c8047181e03bc2558463124e46ec0168c170df62f8a023c0ef08c6059c493801c807300dc601801116a2302c0238c0f08ca01445c080df007200cc0188b3315f2059c0cf8b6926a24cc201ccc0b00a22e0406f8047181e00dc601801116a2014c2db8c15009a2ccc07c81d70f161e343c887e10eee1e643f38a1f253a301c2978038809b302c0288b81009a2be401b8c03008e303c232801116a2059c60893511419013660580511702013401b8c0300aa011c607819f166600445a880f901be014c5e3878b0f1a1e443bb87990fce4a742978067180e00e61fe908d267212e424592152a36018460b91e3267e00e202ac04d162a0154599801116a203e40288b81162a302c01b8c03008e303c2328053178e1e2c3f08777253a14bc02e8c0726ea423202ec44900b901560288b811816014c0cf8af918220f0c9b6404d981600445a88b6901fe015458a808b009901560288b8100222d445b48c0b01be00dc60180530c4218a4031808915f201543c28c1126622f1c970852f0f161ec40338c07211a305425c85710b363cf40bb4067981601445c08053178e1e2c3f085b70b6a112416d842680c700445a880ff008616e42db873700ab1e340288b811816014c5e34051806e300c0238c0f08ca302c0088b510086014c2dc85b702d601445b480ff00aa2be401880db01121cdc399875500c62c54072801d046a1d2422493350bda301a031c01116a203fc026405580aa06945994055808e303c608805116d201540088b5100a630542b8882f27ca1e0458a87cd05b64d9202ac16b006e300c232935080a300dc601801116a201442978c150a76301c6869339211a19840cd947880a300445a880371806066459980f90066302c02185b90b6e20bc3bc873700a2301c68693390cc2066c57c9479010e0de458a40518b6e16d40284047808e2e0410d8b3300222d4402a80ff095101560238b8104362ccc02f8055033212dc5b4405f80222d4429b8c1480ab00445a880430b7216dc03887790e6e00c4256404d81aa00dc601801116a2010c02985b90b6e1cdc0268779097212f40928c070a5e4232026c5b90b6e4212023c24d1816037c22a8037180600445a8805303ae1e2c3f08041180e4ce4245921509724234297933118ea017c5b440418b6e16d429c8428806f00dc095403997c6080c5cd4037807200dc2db85b30082305c2298411008a0132020c167008e302c0358bc900822f8c1f685a1170101060238c0b0b6e16cc01b80410822059c17480ef1822125c57c40478b6616dc01b8041008e1042026cc0b008f123c608404182ce16e42d98061089e111c6058c0700d62f240238b81008203cc3d186a50f322e6c100827b0959011e0b3806b1792011c58a85ef046d011e0b3806b179211b402384ef0099011e023804d855e2ec2023c4f500c500de3ee87d70fbe1e943b08775006e11140308451089e114c2238c0f1816305c603804717920134599805501d203bc58a8af926560abc25c8bb100c74eb4015822c809b1ddc026405580222d442dc85b502ce104c2778be31f122ec2026c01116a24ae4457832b05de0d5c7558be2808f00dc2298c17089e302c2288c0f00d6059c01cc157166500de01c8b810fae1ddc0088b51009a))))) (q (q (q (ReplayFast.packedGroup 6 0x29ec33b86ed01ae1cba077c0eb14f6142ca5a899281d703ac53f8993156a2a1c08888bd14ea0e8c53740eb9326527ca4e94b514ea29bc35f91e7294e2a1a06bc3cf14ca238c47383b501ae28b40ec956314f5035e1da811114ea0f3c53280d7073603a61d887310001035e132839b0ce632ac6ed8951027a217c53f86ad2a1e52745374081a1e202dc5e9407f850e10e411490d509aa155490d85a880f306243258f70807316b4018c01d0102007416f84ff099a035c076839124f61674733401d80721a5c2d2801d006201fc5b584f128b6106200ec01d006313ec2d2870902fe4fc43ec81b2803b140427f801d09f613c42d2868b0d221a5c03f803905be0404a2180e9083201e419385db16ae067c7ff83db006101e62d284fb0a0213fc03f84f100f203a401c84190d2e1a0c18880eb288a180c55840eb9c5a0c6c1f5865881d30b7c28084ff003a48e403fc73100fe020603c85aa80ff479c37782df1282066408e8391242603ac1c693f10c6e167493d80811cce133201cd56301d203bc16f8039072201fc38485cb01ea06f410280f281eb1c242e582df07223da419d81f101e7061c02740ef807203ba074c6d1007303ac074810106620f6c01c4081810211ac23193b31eda0c8201cc26f224a062c0748101066200e416f8acb09f62244160403196d60954018889107b903b60cc88fd04aa0c8a074c0e92a2503ae16f80f501ae539a074c07900fe03a416f832104d6033c076838904e203aa076c63f0c6e070407985550d4a169434d40e982020cc431f863700fe39241b8825d0d361694080833100fe392431f837104ba0e24135827129ee554203fc07f00f203a40b485aa80ff01dc03f807905be1c2434186910d1603a40b2801d02be0c9c27880f7103e3e0489480ec81ef057c03e826b04de35749d991291ee21552077c3db1ed103b6262855481d30474477407985be01e4191816d064e09540de407982ce06f416f816701da01e42cf927b04ba399a03cc16708d201e4ab1856a80f303a416f83911ed2066403c816701da11a41ed801d0b3e2e4a076c0d7086103ae27d955081d3544c1e583cf05be1c242d084fb0da205fc37c81b30c6e18fc41440d784b22c62069c323064e095499140cf81ea493200ec36506ce0072066cb23087e437a064c2c5283d031624086611fca13a42598415258a4dd205ed00d230a197c36440af898212ec68240ad86be2932055d2cd1cad02a625c843d0631029e3328ca8811f0ee44d2408b9bf637d417d8e4a810b380426a82b1136901d6596837080e30c7c19382dd264501b60598591135501ae2fd810880cf25dc4b8859112dd018e21c82290aa90186398830e80bf1cc4ab7405d84b6232c91e82c9099a02dc233842e80b7216c2df89a680b30ecc8c0800080ab04641e94053a4763ffc3504051861a0322026c6e305a9012e38381e4808f048414b40458d8e0e1a008c6370021010e1df82d680831cc4a9e40398c8e0bd201ac059015d00c614f827880531afc2a14025882e01ac2d3401b90de22c200cc5a9000a134a005c5a10ab5001e047847c8003006400080291d3100060038d97003235ac0a380090002374c018800b03ae1e2c3c687770eda20bc95c88af0a5e1414166835924ba393c3da933f05fa090c751400b8002374c01880071b2e00646b581470066010c0eb93550f16002c3bb8e95105e14bc7508e9d0a76148c74888bf1d1d002e0008dd30062001c6cb80191ad6051c22484571d223a8c0eb878b0eee20bc95c852f003500060ee8e9d1d42168474a816b000e365c00c8d6b01f2051c29181e11d1e119400e8235004a36ac01a8e9108921d8c25d853b00160a840004035803235ac7508e9d0b423a540128dab06fa15c40da933924ea02dc0fb8970804b3a7475085a11d2a066c6568fab0376340a00cc019004a001c6cb80ff007200d474a8019000e365c2d08e991bba01c201cc7790f0a001c6cb80ff0032069465680891d3a05d42b88ea0806b3a740038d97006a36ac07f80191d4215c40d2836d195900d60cc8018804b06646d540198b5600642978ea1000e365c29d94f51d21006e19580071b2e4cfc7aa801a8033001c6cb8dd3029200c40eb93311b56067c74e8cad0b1a31d2003c0190b5a009474c8161000e4efa018c0df00623a52012c0192aa5001e00380190b59001e00c85ab0032374c018852f183e152c2b38e911d3a00e418380470032374c60f83071ad6053c0b08031006a075c01281b70f161e343c88d0301de1f843b0876d084a02f400e88f9089a001c7478ea3022e249c174905e807305842a58e910a5e04e401c81610032374c60f8155029e393c0558d6a8063037406b80d1008238946568d0309d200c201cc0350032374c75081d70f161e443d885970ae236ac0e281c31d0e340c212844d05663a8c0358e24806b3a8401a804b0072152c0228e910986340c0e18046808b00d4022804b09723a842a58e910986340c8e785450369012e00c85ab006a006402592f70361012e00c803509723a8402581c503863a1c68184c109863a54748845d088216ac5f281b7056a03bc705822716b9012e01a8047803206c2022c0191d423a542d784bb0bbe3a42020c0d701a232b49eb8d02806b006401a85aa807300642d540359eea00d40ad80191d42307c2ef8e910976) (ReplayFast.packedGroup 6 0xe6c03d8a570202253400691950502217c42b88630f523cfc3a282831aa22b7c0fc80bb0bee343420683b929823f9c4b1833328c902ee411808d1556098c1cd85ff0d2a3faca5e8ac2811b023403d8a57075a0512046c0bb00f6295c1d682df0df2286c15f83a70cae048412f8b3b232901ee1d2807b1436023408ac3af01cb028c000409f86ae46f41f781f3057a1aa2046caab04ca2aac04681f31a1e4bc2046caab00f6286c1d2808d167e1f2c79f88630f9e1c3c04f86550c92423c561409f80f6286c1d2870f0caa2b0c05b809f096902361dc8aaa80f70bbc13a807b0146016203dc35f21de217440c8e1b05de174a003c07b000e27249ef89b10b1a142c4dd808d0ace05e48019445014616b4072819b037e30da03dc08d0ad2157c11489cf01463cb44e485890cf2141c2d6802500f60fe428d89b114862732003c9bb0b1202342b38115014616b47738ef1098234c40039432822b26ec28385890abe26c442d941b10ba1ff4292840901463b9c5a984c1239e34c2046c2030b3e226c44f85690ace14bc4e4817927be400c0548f2d02de15144d894452926261c2c686550316079c7788d311d9635f44d281e30b32102c08a81f51026023439c42038b42167ca8b89b10caa168426f855f005e506c549839510be05bc0d987ed01423782064c6770191080675e85a31add0486090914683ff0e6c58941ed83ce008c2c09275035e1294a348db083cb0c2ca8e41db858a09ca0dfcb9d1a6106b60f28a89037e06b40ed81e504ce28a48f388bd0d6605dc49c41e98e623d220f2c1db146e06fc0d6897b23ce22f435981771465076e0df9563035906fe0df81db146e2ad433d8353293a527c51994a71469076e0df8a230dae1c6433d805703ba0d4c2c490eb146a04bc05f81c1146646dc4e98961203907062c48836837f2a240df95590dae015c1a9858921d6289c0ee812f166e28ba097c06304523eb48af812f0b52094413e41bfaab228a455a83530cf606fca4e8a24837f55642c694a1293e289a0d6ca3f04ce28c2045c08b186106ae27d867700be096c03041a596820b0a0c8c1910cee017cab187311fb21acc377856502ee24d20c8c7310cee017cab18fd90d6643cc0068729032202cc4c589af0a0a15843368221057e37442f4896b12fa26b41d59232832319dc2c6941b10ba20640bb898f1382495c9e8867f137d05dea0d885d10321ff42c683770f7a44c4a7e85ff0812511c00b4019803216344f0858913ce52744b3401982ee27b433883c10322278c27881a513ca01fc4f580e3121e3ecc10c88690caa277c3a089e10e222c241d2801913a106960bb89ed0ce206444f181a51252279a0d2c17713da015c4f286e1043240644ef419182ee27b41e0867112ce06444f3805713ca501ca4e8869231627820c8c17713da164c0ed417782ee279c0ba896682ef558c4f2819113be1d7442b880528e205da0c8c731112e259a0c3c7310316309a0bbc9e30222259a0bac73102e30604613401983ba0b7c384810113da1b44201863f0c92279c8758ab513c600644f24169830e43020b2c0b313fa28144f08301140d058e1dd899882bb07ec52d415b96be338a0abc1610f0d02be68580af1a0e130c753415587922db20a7c39b116505362af8122828f16d43349528828b3f3c4e4414182ce4efa09ec4f12b06412209dc62702da181a09bce831b4e15c473f413583ba16b206bc0d713e9007e24386490d76015c2b481bd09ba13148b18137044a007a012c5ad0b4e2eb46e4816b004904ae6538e7f092e39a2084cc3b28ee398a04ec179013a0422092c3f5017d048636883da821b0ed47ea40ab88e6557454940a98652015a017c4730b12141c017871302de217c42e87ed0ffa127478c8526813b1b34173810d06d1015e9f7809d0152142ca7190030326079c41a8179280a0f5c31a86490c7a015c09285670ad2168428081bd01565484153864d0a124c1a055c4891776094c1bd86c103e1027605493df0e6216942cf8f2d02f2501409093ef218a538c04e83d7015616346fe409d815216942cf900327de3cb4a0281210d2e05e439894e307ae028c1e090c51efa02740c883230762353415f8e0881534fbc054956329c60f5a054c1350152265c13394e3134902a6054817920060274a028135033204ac71181d529c6067426d8e291b762f7a072c0e506f2160a09ac731216504ae88a836b04aa067426b40a9815216a4991825d0ad239246d89002815316a42b393df200605e4a718bed013a18f431a93b5280a3cb4383812b0202064489d80cb16fe37f42c680a8825704ac055ce29015504ae7148dfd259a394c2478e50824b5014796850b2a1615549c385a682470efc1ae8d828243142ca858555270e16a202bc05725be16aa085c1b11a9206ca084c6f50d9501d605b836b0762398403a4107a99616a40dd8442820b0ec410781039cc2199405b826d01ff09a427040f986ba263a07bc3ad033203da023c0471b1a36442998d8a81ef0b7c4a040f3880a1602077c3b10591023e1e0808e81d70b846b040d7aab2279a00bc0d7150e1b5c0778a7f078219c4937914310d206543a08f4514de03ac06b8a8713264004532800f0736005c51640eb81de29fc06b8a870dae49bc43487411e8a29bc1e08671228606544c983d527e607aa06bc99301d6)) (q (ReplayFast.packedGroup 6 0x23b410181f502f60e6c07f821a843b2ea46f14015832e199405b80150c2d086e10993e8842f02ec1ca88ed026e07d410b839502f6086c1f482030736084c1ec8dbd1baa1a4c2d18e1c843702ec1ca88ed040607d40bd839b01fe084c1ec8e5681ff197c05b84fb01fd085e0cb8665016e005413486170b4a1382109c58d0241080e1ef813702f6080c0ee83c100f6028c2c48de2840705ec0474137826e0ed40bd83952882023a09bc1f5073604dc2c68949024104de0bd8203014607d405d839b072a084c557910110ba1ff440c813684272c8c0cb85ff02420ddc0548aa4840707d41cd894903ff04840fcc953283504de05495251d762a9409b83d683eb05ec1cd83a713f607d457789ee83eb19741cd83a703ea07e48d8817b13f602ecac384fb03fe54442df896913e244dc62a91c7078202fc210882d070907e62c4858d13ea561c09041f582f60e6c1d389fb156a27d40fc858d03e907e61cd83a702f627ec55a89f5017604040f181f5824252744b441e3a8361ef442e831d0329066e1e98954826f0b7409b417b81760e6c1ca89550e6205ec0cd812103c6077408883d121e616ac61980bf0abe4ff40f3956323ce2f6436a81f5152e2a7c8968a6283eb195405d839b0b1649842ff86011646345454c858f1541066e0bd80bb072a199405b826903ce003c0fa417b874e0e6c0bd8121117a25a20bdc3a7073605c40bd89f482e31cc40b881e282f70e6c1d3956313e6216c2c789f1022221ca05dc39b074a25ec05d88bb0dae460432f839b074a066c1ca81f9146650648db80b709f624540b7817b146a10bc1e081f309c2164c7cd84090aee082c436870b26fe28ea0fcc0bb11761b5c1cd83a50336251c7a240bb87360e940cd9563146e25ec08888bd146a0e8c05d41f58e6219dc32f80b709f60184ab795110c2e105c02e41e392aa1f8c1e9405592aa1cc402a41bf8b121c4203fc4f100fd04fe83090c71df904f62b0943d0a0a250c294413790a6250ca1e41078c3e21a41cf8ff71fea3c92081c021248e04fa065c265078e19c47fc408589e219e4943810725b2030a023c58d020602ca005c98d13660cd44cd400380060f3c37786ed0e62002c2d5911f01961bac01c836b00822f6471482e28017000c1e786ef0dda45fc06586eb001613c427f85a10882011c1d68030808f0dac71480468017000c1e786ef0dda45fc39880cb0dd6002c0dd80f7027a0dac2d38bd912be33bc171400b83c2061c00183cf0e4a1cc437786eb0dda1b0486081a1217e0dac2d38025001645f45ec808512be33bc09b400b827a42b400541a19a8e3eec2a4413d8e6213c423f85a680071bbc0d0800306d6517c71b901080071bbc37581a100061b040fa8b89037e1cc409e80391c52397467f82b51c0d04f6398813c83431cc40d082a7027b04f439541a18e621b040fa8b89037e1bbc375911b192504f60ce911880730eb401c40cb8dda1bbc39881e3079e04f438287250dd606844b7865f0196180c77c81f9040633b4708956b1c31080e4e08221131d07e6a4680032a4104f638286ed0dd61cc40f18725079e06844b7865f1352181409e41e383421bbc3768b8903c625bc39886ef0dda38dc1b5822f1cb907d6398931683c70ef44c741bfa1fe42dc1c941a197121bbc37680f9931e03e4481419b857228e20acd0ef074e0afc829414586be3a0a090c999008705549f7804302aa04840ac8a94808705540218a5f028a2c84194949f03362a2a0a2c121152a1b5c0908a95028a1c6c434874120c22a4487789ef028a048454a871b10d620640aa804314be06fc1948b23016617fc30681a1017d06fe0aa8a331e164fbc49e41a182422a547f890a310d5066e0598121152a3e6443588030086297c49e947d092602fa0acc0b30b2a527c545415582422a5454781550b2202cc0218a5f0b262a2c14380bf0dbe05641ca81450a0e162459083a7078249bc16e89ef1ae221ac64e8a9082b32a3c2c4804314be048454a81550b26164454580b3050e02fc36f8b2882ab2a3c0908a9507821c820a2c1210ce22a52092c6d710ba21ac78b870e8087010c54881450656048454a860f077e463405f84f100fe02cc0908a95028a049455a8a8e824b527c4cc4043824a27bc32b80430202048454a81450dc60efc1d390ef1f62450c42f80bf0c4a199c3d4860d09e239e2092c04302422a5459185ff07ea183405f404382aa27bc519814502422a5433c84f100860af49d2907f0bfe04920aaca331e4e0ea442e87b7103246f49ed835b03e617fc2af865b26de177449e86b30d724ce42a9414582422a54545866f0246048454a86e3065624f402b90eb151d04864cc80bb817605d454740bbaac602cc398811121e62a2c05f81dd0b1e108c2d58bd91db5027604e805680f7028c0468aab01762a0c1688155073601ec52b80010762523c50d40bb811a2aac1cd807b14ae00041d88a1b057e0484570807b14ae0b740468aab00f6295c08090ef0db20a0442e81f3103202ec1aa90c30dfe103c56f40bba1de217440c84d9011a2aac13186570736217c3d4828310460a040f986d9000201ec52b8101129a0c9408e81a7034202ec9b78adf0c0242d48618efd081a379c6d781590bcd02ee877885d1032217c00685ff01761bf456f855f11961422090c6f30cea023455582630cae) (q (ReplayFast.packedGroup 6 0x774a8b8075011b251c387407599562bdc13f8181296a03cc02c40678dae019a01dc03100320d7400283bd0076212442880750e821d146ed957507dd00ee36e835d000a1c042af85ab03aa169c27d803b07e217040a14075800a213c424884710a220ac3a08f010e8a1c3c30c8fb7144217046ff906509f6504a018c01d006204440ba87312ac6424444b801903ba22f42d5855f057605544f983a313e1016e43188711e49007603a896f005225dc00e8005011a016c4b58f0d212a21744b6873110320464a7e8018811b00a44bb801d0b1201d44b7800519561c4c42e881929fa1f8c00c405b8cc200a44bb801d0b1201d44b780050db61584388885d103255a4785805a80eb00a4ab1897680b704044b24047900a416a014c005008e25ac32a8075005225c47d4858b12da1c4c02d885712ea3c046d24029808e25ac32a8029000a538c054817912d225940b783bb099501d6023896b005200140ca906110ae3cfc03a896d1f5225c4a7180a902f225a44b2816f077642e203ac02900ea3cb44b84075832a00a403a807f12e901d6002906110be011c4b586550dbe19a42e6814710020ed412f8969228e252c4b240478052011c4b68f2d12e244e44ba806d8dbe019e0028947037d016e9258028808f00a400293df19aa25c2014c96f00522ad44b84029808e25ac02d8965080625a401482ab299603140b78c67032900a638c805b12ca100c4b483bb008e25ac4b785fd1f4605bc43594cb1e6225b470483d928fa00a44ba405b92de0e5c4b4818b203221644b683b50cde15845bd404792de1b840028ab50b1a3c344b894a110ae25b479f901912d2532c1dd821902de50fa01ec3bb020d00ee0028a9a803b007401cc18702e100c60ba801d803a17ac4b8401d92e200641338b8913e900161d3803d00ea00ec002801d12aa0f3c4b8401d874e01d401d8005007a0e5459e8031003a00e4023817f12e1011e00c808d008e452201cc07500760e9c002803d072a3f3c4b8403180ea00ec002803d011a1b5c59e82df072a00c401c81e1019a0f0485f890f033203b443588ef059220641aa8f130d41001600280a3000a0e9c01d80ff074a277401e803903ba25da027c0031f25001636b926f000a05bc7df8868800b00ec1d3804f00320efc37191cb10d62064033805b007a1c640279149217e09c41d3803b00321b8c002870b0caa32ac49490eb13fa28249e885ff0709019e43487410cf9016e1d3803b009e00643718005074a43ac4eb404f807600f41ca8fcf05ca013c1c84005807a0e5400282e507220e5401e8fcf0076013e05583a7007a0e547e783c10e3200ec03a81010662019c39040058e3200f4384839509e2013c08082df217e452432481dd128a16a40028515023a034a027c4f1074e00ec00c80ab008f07742d48671029900ee023803d072a00ec1d2804f00da03dc01e857b04d60e540b7817f017604bc4be404780da03dc01e857b008e4fc49f9858902de016c2c98a93134d011e03680f7007a15ec1d280470dae43ac5204047874a01b402380f71f520704513406d808e03dc01e857b00ea0e940278a2b163a01b4525866f01823eda036c0f700ea0e94023804f14560efc7008719007a03d4529806d231a293c03f8a5481eb18bc13587090cc60f9c17586f880db01d41d2804f007a15ec58e87bd14a5013e01e8047256a03da023c0f70e3200f42bd8075074a0e547e782e5078205a40878b67026e013c023841922ae21a43a088910e19013e13587090b9603d4104804e808f24dc1728fcf0c5e15ec107890f10d621a43fe880310321d04386941b008e2afc036892f10ce04f446f84210bfe51fc560413780ea00f42bd810f01ee0f040fc8b1c825f19547d4858b15c645847d9850313022614381897e821f043c01e839501ee1c647e7851902de15ec1d28a9312f9043e01e839501ee1c647e7851902de0f042bd89371526145c4d640f7807a0e5407b8f6f0af63f3c28c816f00ea023454989b081ef028c01e80ff021e4fc407b8038821f0e9453540ff807a000c8f340cd8062068205dc3b5077e49244bc40ab874a2d1a03ad4f1007901460c58518807b080c09b81f502f602ec1cd839501fe04bc01e805100ea048432a941b019a217c42e88570fda1ff440c88051e0202ac03d8ea50a5a298a055c12114e602ac530850728aa39340b781dd1f0902ae2c980a314d226943fd81dd2aa501461ca839b017605ec0fa8137040603fc097803d00a2043c0558120821f083c47980b704da079448a40aba836215c780885d0ffa217c3f6890f015601ea066c65522c2216c03d4051841e23cc1aa81dd03c2133406683d91d7630942d2865f00a23adc7568d09083213042198a9d1532463405f403d8202084c05b8e6100ea2cb4082803d0236191471d81b503ba043c19f86f508320802097c12f073607d48db8121026e084c07f835502f602ec0808395283621743fe881903fe01ec283943d154a085405f90c31d2614c455741ff8736080c0fa91b703fd08567d68439050e08a47b189a2825f0e6c0fa91b70242084c07f8355040605ec05d81f3042a506c42f885d1046206432a9173287a2abc5508fb3134202fc0ee812e8157195428380aa81ff03fc0ee8217073607d405d8203001e07fa10bc13702f601ec0518589043903fe10b80bb072a) (ReplayFast.packedGroup 6 0x14000804b000a0af40ea803110c61d141fb83f306be0ed44be8955075a058c4d840979362007c55a80b2810b5504a658097010902a62c98f9a813b1cc43948731000a00044aa83b5075a0ebc00c8e2902b1023639883af000101b62b6804b00da028a03ad0ef003101b680c94e30ada012c03680750cae195400e857b016501b60058f9910d21d04877806c80eb002c00280a30dae19bc08690e280db53ec00e405d8096001439889c900ba002c337806d0d46007c20c406d8cae02aa02ec67900ba195c32a89710d7a26aa02ec04b0e62272436b80050119000e4aa91e70fc6000c1e9404b80ea01b4005805d00961634a0d88571e0202744de80a9015e270c337871d076a3f5410c899c815f479c3f180030ac902a636a86d723ce270a04ed41b10ba20643fe858d0cb61b6c2b0850529423ef4359810118b60bc48f3898680eb01d4036800b00ba012c36989bf0b1a52844e687e302ed01d6025806d001611c402e85b30b1a506c3de833710be17fc30087ed1382244c33a84df0d32197c6f9896e80db017402589f9137a0ddc3de85ff09a22712030c00500010176036806100b901b6ab1806c80c3015cab181e72006027401280c1098a525c00f800680bb1b4c04e404b809626ac02e806100db007c4e4406189f60184036800b211a16b48be895e80db55ec233951720d255ec12d84cc80c32dc44de89c909f6002c7cc886b1032219c2ff945324d101764d584fb0cee3f5c4aa81ab00be0c3c05e945d00ba0184463800b137a1b6c2ff888f1126271c8fd84230cd639ec68f8ed306c20d8c06a844f202d018633b805f09f625540d580bd28ba002c7638d1709823b3202ec05d0015012e030806d0cba069427d93df11a6012c050800b000a000403a829503ee006203ac9c30db613ecab786a10cea17fc4e788431056213c25386fc80db01844d891e70fc6000c49a406193f20184005806d10ae3c047cc801f016501b6030800500021b5c8ca896b075e0ec40b1812121d225f2030c00b09f6197446991cf27be0b4c02ed08d12bd010e02e92688017002c27d89a7008626cc36d87bd00da196c4db4043aac6007c4dd400b800a010c4dd80a32ac626cc36d856100ea26d40058589134e375c2ff806080eb26ecab189b3014606943f191e7134e1acc0bb40438086007c36b89b3156a26d438380750d0a1a3403689a70d3e11ec12f8933011f0af400280a11096007432b8d0121dd01b62b0858d0f7a506c4db885d103255a4785806c80eb1b5c00f89b3156a26d42b0850500ea269c2c687bd2836316c4db885d0cb60bc4ab4806d820225fa021c1911376007c4d980430dae2ad44da806d0bfe1584444888700ea269c2c6941b1c6a3b7442e82470266038440c903b06c650f203ac933014207dc05b896c80db15840364043832226ec00f89b3156a26d42b086d7008617fc036c3771016269c882896c8087007c4d98ab5136a50149908561000a36c42c0857d25ee1ae436686bf26f626e409f8669136e048c32d85db0bb22634125846521760d42005c52f136a426c20c8fd900061bbc005401f803e015c021806d000a1c642c481bf0fa6215c4c688051e0223141df895d0dc61c744cd897f0c4610dca1c406d800a2c0c4c889b50dc619bc026922b21c625c403a899e8087007c02b80050e3201fc0368991008621a43a0922b232a267c058897080db01fc036801f000a1c644ca895d130a48ac05f8b09106226ba00fc067003d00a60028cd4803f007c05d899f005226d414389c70dbe19a410c8b09112100a600f80bb0946267c002866f011e271432780290c561f02047c01f0176267c19789710cde1b5c8a682191306065c4484029800a0994355401f81761bd4002870727be02a428581e72006064c48381790c6a1b4c0628131011e007c05785dd040e082c1b98029069a195c36b83b51f62370c87140af9ee22fb42a0401f8c92142c383890705ce1bd42ea801f03e24bac92a408f8c92009c015915d0baa124200fc63d0a161c1c48380c50a9614fc32482e700561c642ff85d503e20f6404790b7043e007c41c80af1371031631e86490dea15742ab856720e646cc7a040bba9c602ea060c60d11d502ee002867107821b5c8a190e3015725c403ac6550af626aa021c9c70936264201dd3390dea15542328c5080330064051803a803344fc00c8075006300140df401980620074002949d27de527ca5a86b90d7e010c00c83bf0dae19c48718655195623340b24043803a079c01194b50a260604242949d0dae001413f86710782438c32a8cab00860e048a689d480eb1b5c0028b2900ea163450040758dae00740ee800509f61974a88926f10d621a440c87411bb601d405d8a110156373c2d4806f29c102ee2b094fd1e16006489a89d880eb001436b926f10d21d046ed87c310d6206432e84fb2a2200740ee80d713ea0eec8a68f1d13b205bc08080ab1422219ca3980750bfe044c50585db035e243466040ab83ba0e1487385a880eb200c2ca856128fa124c50c403b806200ec03a801d015601ec0ee95170b82281c002870f10ba206442b885f0b160074093816f017628546e794ad13f60ed4250949504ca283c7018287144102ee36d856103c63c2c08089dc815709fc02c81dd2a2e4fbc0808a07142a16340f140758076019c36b801d000a)))) (q (q (ReplayFast.packedGroup 6 0xc0038005011a00741af803d06d6000c003800500a20ebc0f5807b00c226c200ec03d06d60d7c0018007000a1c6436b8051075e07ac004805d1c96162c4c582cd077e0104a08809f0ade4472001c01d21de217c3d48657000a000c00f804f0cea00c43798e2120de37e44e681f30cb618342ee937b185e4ce2018c01f009e000c00e90ef10ae3c040038e230062002c0218a3d009a01b44c84043800600f44ac4031a1de217440c8e2303a617fc1af915f287a03e200fc03d003a43bc42b8f0100064f544c34007800e007c4d28677007a25ec1af80052ac61cc402a899d0002012c02c89a900161b0c84d81210062017c934804301060a3c2ff855f1bee2fec3e282f31c4d007e003801f000e1b5c01e897b06be5644a1e4041877e0014403805b10d21ee43a28741013e3c9c00e403d80d600f4003806b008226944ce8ab5133e011c2ca80850015011e0038ab5133e158405e912310062624497947d084202fc03284230015007e00f899c808301bc03580070e62558c018804b133a02ec020885700161b0c023406f80d6001c32786550cae26840908197003901ae201805d0b120eb404b88571e0200140198000807b001c00f9563134900ce9ea80a2800f034c04e8079000e0cac019801d000a00f417783b111e601bc03580b108323a6c6ca8fdf1ad2046c082889080df01bc04740b1807a00cc00e91b707620274047807906ea001405188911ab100f601e809d011e01e4019801d00de028c20c91b711222d2201ec09d011e01e406b803d01460eec40d81070162260a06bc033003a46dc005808f00f2028c1dd8029020e260a01ec9b1007a25f2069c0d3011e028c06ac5891691034e322809d011e01e4019801d000a01ec1dd806f137a1ac44c180d30bfe1a441bb90f11355034e0028b23265e271204ec731011f023c5a18006811f023c5a485890095023e03c89c90b1200140008033003a0ec40028987059e1c4465e885680f301e42b6804b229a028a03cc033003a15b40038375000a1f8c0258079011e0ec46ac80a2811f2d244c34079806600744a480790b1a25f203cc56d0096001c019801d12920b74189807310ae001406580a280e700148308f0d1359001e1ba83d312aa01e4002922b000e0cd44e1400780f20edc78d87d1000a48ac03989871e6e075400384be80f301cc4bc8079132e0e5c00f898e80f30dd40cd40738066007403c8073006600744cb801f131e2ad44c88b490b1a25244c54079800a03a2039c005245600cc00e805387620392019c0330e62195c02580310082254400540338cae00cc005832f014601ca019c05300fe19d4877885d04ce418c4cb809d1386028c37984dd06fe15b429e84cd0065014e87788571e7e014c13a89cf00f20eec005900702de007c4e08ab52996271a029c2750bc601e40058d5504c602740698589011e014c4d8408f8cf211dcab78df118be023a069cd55014501e600e826321de215c32b832f00f2273c872809d8146012a03cc73100e72544025404f803a3c9c42e881906be013c039943d138101ceab1801f139d013e1af801d1e4e215c79f82ef0db21ad4027805900de028c1ce8382809f01cc00e8f270db20d7c35a88571e0201b402e80790016013c93784a680f3027451e84a680e7007479388570cae01cc005806d00ba098487240738cf21c2400e8f2710ba206436c81d30bfe0d7c35a855f1296218c3a282ef000a2c24278807306d616a40ea83f7057a1a7456e93ab16ca196c03c91b9021226b2039c01d1e4e218c3a282ef0dea0b94278800501a607540f081df07e20fdc1da82bd069e4eac5b280730725034e2d7806f803e028a02bce2900ae2e241af81ac80af015c037943b019b0014064d13f0e21015e0648057045e33bc3398e2903ba05d4a5a818128761b3408594270dae16541ca83b507aa1c8ca1788690e82465400c40c9a93e38a2062c727236e0162021c0432add03060ee953c815f077405740bd800a049202ac04f00a9011617580448023191c008405f8cee017a05dc0050e1d02c62c591670e86424a041c4fb0b62514404140af8302073a055ca39149e292c3748a56814b2b540f78ad8810f021c20380a4809f1cc402740a9aa2a06ba04bc0050e21022632a802e80c3162c72540538062012c2b6858b213a215c7808053001602a4019885a80a700c4a9e40338b5a16ac2788007083100c6025856d006200cc00280010352014c6f8889080a718f4ab78890806700cc018804b00a618d431e8f772ade002c77885930b1e26c4ab180b280a7018466580531dda00cc018800d1be2220444180d9000a1c44000885d033a069c3db8dad1afa03ec044933502a61d643aa90210ede1e0ca6c81730ac6413c11f874880c306a403040538062168435085ff175a344c0b5855f0066012c0028001035237c4029880b003a032404b40538daa1b5c8f389b0806700c42458061006605ac2d086a103522d4c0f0850900a500ce1ca81a70096162c38b885f0fda3bb46be85a709be14849ca403183aa012c15e80050002069c05580310b161c5c2398d7d10ae218c402874501fa0fdc0a8835f00663bb437d8ef30d2a169a019c1a71afa00cc20b85a103523bcc7738b531996115c23280db022e052c3b68b991c2d02ae002800109f603c40ef81a91be210bc0dc8dc88063) (ReplayFast.packedGroup 6 0x617789290126000200ec2ef003a010c32e906b1fca02d4029843516120774aa293450ad21422029c04300a30314349865d1fca119c2788679214a3c3c1fe907f0835007600e85ff000a0bbc02b86550e1e029442e8819050a4f6c047807f00d5007600e869300a5007605c801d0136027c30a8613099a1a2427885ff01461b5c14280431fca01442d4409f806e17fc0018dcf238e0bbc021941b10ba2064551809e803b13c46a3801c817302fc177805900061a2427886790bfe077405c8fe5238e13b42d485090ad2014205fc4f10cf217fca0f91b70173010ca0d885d10322a8c05140b38caa0f12058c09700bd02be7ef8d9e815b0a946ad88490c324942050c59308ea37b2007c0a1015a0284007807a815b02ac03d40a18146028400c800f800a003c06440a184ea0bbc0028671003218b41e086570142217c38740a18086098432b82bf0f521ebc6fc828320823fec050936b1be21d64237879b0d564b72055c6d70ce216f400c40a584ee3c3204dcdcf000501a604d8068801f00c4015800f002b1634021400f80120ec40078014802f025c00b400b801602b204fc00b0149027600580aa80f7002c03d409b8016057204bc00b03f5025600589008127002c45d4091801629aa047c00b01c502360058c488117002c564408780161062042c00b23fd020e0058aa480f3002c56d407380162942037c00b15a501b60058a9c80d7002c53e40698016295a032c00b15a9018e0058a4c80c3002c557405f80162b6202ec00b15a1016e00583d480ab1c5c7bc909280a70304001405188ca15ac278867926e613c48db8c55238e3c3ca36907e809f18cc31d8698809b42340c684f9095d012e24a80438056002c0218ac30b12002c0218ac30006012c090800b008605fc0ee804d14e2373c1e580970166215c4029471156e073402184f101462b142d7404d800a010c1de80e5009604840058043075a0ebc5238a0706ae0562025c0030016010c48c891d0772012c05981d9148e013450385c102b20adc0fb92d509f90136002804300a5012e1dc800b0086099c53880050272012c5638063156e00ac56180a30e8e553400085c11e420ec4523404b8016010c1338a710bc60e8456186d90b6a0ee400280a32a9a141c3dd8001029e24fc52383b10fa221245038fe70f3e4a9c0fb40438086011e9ea88690e82002403a40438006011c0598043027200ec015812101aa00140908b490e7a51ec0c28b0f21be2bda023c02b024200141cb8ab5148a1cf40658b0f15ee211c3e34043824200ac06a8a6c807b1b6c37e90c7017500ae018802b00734fbc001402b805600dc0f3802300724e7c8bb80028073079c011802b006e16a40018181007a072a015c039000600dc0f380230b5200ac057803da5b2031a015c003296a1afc38380390b521ae40ab827f03ce00ac01b93210302160431e853f0c9218d4366949d03920d1c0f8803d008606cc96c809280870ecc102820d062e4a540f6403d8412042c14d80a8807300e40b093be8073000c01b818f0b56008c9cf80af000607142c086490afe1b3493a818f004e2d84398802300720d1c09681f1007a3dd418b80eb037900f60d781b10536553a01cc3d51782079c01194fb031653a40344037a93e000a01ac0b7035d0086357858515c6010a005d56300061cc40f481dd0b5a050400187312ac60774a91802100061cc4ab1895503ba06bc0e385ad036e002c1d891e70d820c940678b8307a23e0417781c50dd604440f48bd9006a00dc6024035974a00d46e58d7f1b8e2fdc69f403583ae1e343b68d93115e357a005c0030e62225cab1895503ba00840d7817d038e07142d684ff0a0207a48f386eb0d6622f408883d1076a00e433b870500ae06b40db83b304ea2e940d7816f17b22fa4118804b006a0ffc20f803d0016170c5c1803f0bfe075c3c690210f32011c6318c8b12b6339a023c0471be9012e0f9828f299217fc68d80479a7621143df80be806b2e9488492952992012c01a815b008d012e6e58d7f1906337c6e38d3f1bb2299a023c973170a00d4621958118d500d606881d70f1a40840438c7718fa326c6518879194900860018731112e558c4aa81dd0b5a14048f386eb022207a45ec86c1117a0f4401c86770e0a4f5ca918021008e07140d18ba50646015c0258095035a2e4c48686950dce022c01a804d19e6391c72280d1023d01362c68b20806b2ee401a8bb6809700f45c94047869206c483c829c8043024405c80210691002e01e800b29920ecc0db404382420b3c4ed404185120eca00fc01f273e026440f403d807a0ecc57f403d8512212c0db403183ba000a00fc09b098e4e7a004c00927e6000a004c0091076000a004c03d0012506c42b8f01003e243a004d4fb04d600740f5803d00621b5c1d780570df20b2c41f8b1d148a00249e7926e807b0ebc00280e480630ebc1da900127c22d6200fc3b52002000a00ed4230005002e82b86a129923592003c17f000700f40058003000e001400e808d130d0076003806d00ce0172005c0030cbe001c1358709007a001400e82e50c5e07ac8b483b506be002c33c84f107ce007ca0883ef057a1aa434e820b0bfe01cc014d0c71545007e0028003022a001a005c01d003e000c0038051000a0ebc02e8001001600a4051401f800e0b941e68002803b)) (q (ReplayFast.packedGroup 6 0x10c78688571e024f540008011000a077c006923d00863c3442f87ed005616bc27884df000e01ec03183a3272a01cc20486f5026201a48908cfd16690036002800d00863c3442b8f010065003627d81df0b51001e00680070023077c015800f0b55003600081ad0002011c04840078002157c003809100ae1b5cac94007800e00ac0074007800e0e540b3816d156604042b481df0b5a157c26f84fb008600ac2c686551e1a0224006885d063a16ea006c4fb1ffe010c006807b12c62a9a006c4fb0086137c017400782ce05b40ef807d172623b419180710d8e0b840db81b10522004420e40018026003400a84fb21e236c416380310b5202dc60c82c502c20bbc00384af08f20bdc147936902760ed42af8609000200ac2c4807a802b005400040138056004c2c48000802701ec00c8f2710ae3c0400d890e8003000c00980cd003a000400b81dd2a2e010c32a836e802f00ac03d82ef000e025c0ee9517027200ec006806100b2196c2ee944709d608448b18a1d163633f2000c0cd003a000466e808280030334177801d0126000c015807b0026077400695170086195484a80170cf213c4350804f1b9201040004017803a033400b401d8026000c003800d28460f2c0bf80c124f6477c9e5401380260f0405140138026001438888630e8a07f400c401b878201ea009c0a30782003400984fb21e236c415e80050e22218c3a284ce802f0dbc03640138086427442b8f01121e028a008c4fb0d1e1a1c4144007800e0ed4177805700b600240ac8018800f0044177805706d60074003801b000607740bf80851cae39647298cf5002e3eac0d18b7c800f004c1778007003e000a003c01d0026001c00882ef00ae0dac00693d7010a333472b8e530096325a00ec01300220bbc00e80e7228a0bbc0088013003a3e0c00fc1dd284d007600d805706d6000c0ee817f03a216a42d68be5087605842b382b1058a028c1d98b17002d006e9e58002802f015c1b5801c80270044177805706d6003425c86790026005c31b86470c922d9494286b7038606ec0bf80851cb6394c6c48dc508ae052406f8794802f004c00882ef00ae0dac0068017003641ac02180852a71006e00682ef06d6015c0088013002e068c00d91b70c9646045f3401b8026067c0d1867900220bbc1b5800d003e120c14880850035007e33c93ab274a46e200bc6790e1200243258043002e042424191b92755005e384864b030619e400b80490716067462685a8802f192c33c84d30bf2196c0c440138cf20044177805706d6004c384800914ee005c1c783930c960bb402280430092196c8ba84d3031246e408440178026003400886790c9209c45b284d3250a039c06181dd039a177c2d440138cf2004400680130c6e191c3248b6509a64a1404c86b703ba07342d4816121a2154401381da80270bbc02b836b010a395c5f5864b0029004600884f1122e0bbc1b58057002200c400981a309f635940048003002e0714042801d800a390a00bc00900b60742009c4fb00860bbc02b836b0026163473f401380060014015801102de0bbc27d817f0042010c32a859f00ae0dac387885d0f6e0bfc17e811303e606dc04680851caa147c4f440118062004400b800305de02a2008c017000600c400984f105de015c1b5800d003a007c2d581cb08763dd42a6937b00b6140427d81b100221c2400484a52a9e18c40118233007e33fc6d38e831ce230842618d3c803f0074001803109f6007c004954f004a040c0b085aa804b000c01880170395007e02d8012803b004c02d84fb0e1200243ec401789e24f5c00e8031035e000c00981c905de015c1b580170b56369c6e68d93194e12c4297876a802f005c009401d802613ec02182ef00ae0dac0958017802e016a009c0310025005e2788709003d004e17784f1284e000a006c5ff0026003401c801d00f600a401286dd006e000c30682ef002e0bbc6e7809700c2162466e40378db2023c588806e804b00a4006803900f600142ff828503a6010c42484fb0e8201d405d871120c2002487880b70c3615bc01292410d2600da014c00d007201ec2ff804d0052074a026c00d007201ec2ff804d00861a9c36c858909f6001400e85ff0e22217c42b8823100a15d481e846f00de43c430680190ca60172026c0050b160a14353805480534014424400d80560074006808703ba00a4026835f000a17fc1778aa3014a453442480430e8213eca8b807520c21a4c0f580b705462a82026c01d010e077401482ef00ca02c42ff860d00f21b6414280430146545a006c0050bfe00341af80ad01450036177800d03be4c540a2400d805217fc17795170086003434a85af0abe02ca006cde5001a3abc06e836b262a057c19581291b4100a602680290a5e54b2014c029009b010c2ff86db050900a62ff80290af601aa014c52f003a17fc17780290db601340298018809b024c34986910d0217fc04080b7095e01341518409274e4d245cb853f012900a6028802b0d261a44340852f003a17fc1778029010202dc7e584af009a0a8c1ca8409274e4d245cb853f00ae022c05640518d2217fc32490f100d500a62ff801900523c9a01bc2a300c1007601b8043003a14bc177805080d7006436d80539e4e190c42e4037803a17fc01b8f450456217201bc01d0bfe00dc03d86e10509) (q (ReplayFast.packedGroup 3 0x360058aef00f5002e00180670146001c0ee951e800f00ac006816702c2157c003832b00ee01f400588f3001e0ec400c80130dae202c2ff80108027002c00388f3001a0b7419583b10032195c0b686110202059c2b4855f00ea217440c80130bfe00b446886fd007a017c36c8b3500f1004e1d8800f02ce058403b807d002355c4021858d002203bc350400b8002001400685690abe004c051807b00e601a436d81bf0b12217442b8dd7103220142ff87012a6613440054013815600045778043001a00140b3856903be00248db803502de0f0404e850701422ad452440118002167c0578d7c801b077c002800d247a) (ReplayFast.packedGroup 2 0x2b00060014000807b0146001c0ee95170086195426f8f490abe00ba003c0030002028c09a40018002000c0ee800715de010c27d85a90ace405400c80b7058a0a8c05340018002002c03d800d008654b40078a4f202a158400c8009236e06b45258595017a200ca3e849314a9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33607 : (runProg 6 (evenMask 217) (s33607,get4 s33607 0) p33607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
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
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6613 := (m.poolC false [33, 45] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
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
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h32 h42 h58 h60 h62 h64 h78 h87 h96 h106 h110 h111 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s33607 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,Z5130,Z887,Z887⟩,⟨(R u65 Z1694 65),Z6534,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u60 Z2668 60),(R Z7535 u110 110),(R u60 Z2668 60),(R u60 Z2668 60)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4073 u15 15),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1098,Z5483,Z1098,Z1098⟩,⟨(R u117 Z1911 117),Z6781,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2890 120),(R Z7730 u111 111),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u1 Z404 1),Z4402,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1313 u58 58),Z6002,(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨(R u120 (R u112 Z2076 112) 120),(R Z6997 u110 110),(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩,⟨⟨(R u78 Z629 78),(R Z4943 u15 15),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1471 u61 61),Z6309,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2345 u110 110) u111 111),Z7204,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z935 23),Z5186,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1765,Z6570,Z1765,Z1765⟩,⟨(R u53 Z2726 53),(R Z7648 u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z228,(R Z4120 u15 15),Z228,Z228⟩,⟨Z1124,Z5553,Z1124,Z1124⟩,⟨Z1950,(R Z6835 u110 110),Z1950,Z1950⟩,⟨(R u120 Z2910 120),(R (R Z7767 u64 64) u111 111),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z493,Z4520,Z493,Z493⟩,⟨Z1336,(R Z6098 u64 64),Z1336,Z1336⟩,⟨(R u42 Z2151 42),Z7022,(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u78 Z684 78),(R Z4973 u15 15),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u62 Z1509 62),Z6370,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u112 Z2498 112),(R (R Z7291 u64 64) u111 111),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3498⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3837,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z984 4),Z5352,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1816,Z6646,Z1816,Z1816⟩,⟨(R u117 Z2747 117),(R Z7687 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z322,Z4266,Z322,Z322⟩,⟨(R u32 (R u23 Z1187 23) 32),Z5682,(R u32 (R u23 Z1187 23) 32),(R u32 (R u23 Z1187 23) 32)⟩,⟨Z1986,(R Z6873 u64 64),Z1986,Z1986⟩,⟨(R u121 Z2938 121),(R Z7800 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z544,Z4628,Z544,Z544⟩,⟨Z1375,Z6162,Z1375,Z1375⟩,⟨Z2213,Z7072,Z2213,Z2213⟩,Z3331⟩,⟨⟨Z737,(R Z5024 u15 15),Z737,Z737⟩,⟨(R u32 (R u23 Z1562 23) 32),(R Z6438 u111 111),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7433 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3878,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z5420,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u68 Z1854 68),(R Z6702 u111 111),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2785 117),Z7707,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4340,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1270 121),Z5831,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2052 u48 48),(R Z6945 u64 64),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z3011 57),Z7835,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4707,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z6234,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R u60 (R u42 Z2245 42) 60),Z7128,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,Z3382⟩,⟨⟨(R u112 (R u78 Z799 78) 112),Z5090,(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u32 Z1611 32),(R Z6492 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2611,(R (R Z7483 u110 110) u111 111),Z2611,Z2611⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3737,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z895,Z5139,Z895,Z895⟩,⟨Z1712,Z6542,Z1712,Z1712⟩,⟨(R u60 Z2681 60),Z7595,(R u60 Z2681 60),(R u60 Z2681 60)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4079 u15 15),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1104,Z5502,Z1104,Z1104⟩,⟨Z1919,(R Z6805 u64 64),Z1919,Z1919⟩,⟨(R u120 Z2896 120),Z7743,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4419,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1322,(R Z6018 u111 111),Z1322,Z1322⟩,⟨(R u57 Z2095 57),(R Z7005 u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z634 78),(R Z4952 u15 15),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1487,Z6322,Z1487,Z1487⟩,⟨(R u62 (R u42 Z2354 42) 62),Z7239,(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,Z5318,Z958,Z958⟩,⟨Z1789,Z6602,Z1789,Z1789⟩,⟨(R u53 Z2732 53),(R Z7656 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z251,Z4136,Z251,Z251⟩,⟨Z1128,Z5561,Z1128,Z1128⟩,⟨Z1962,(R Z6844 u110 110),Z1962,Z1962⟩,⟨(R u57 Z2922 57),(R Z7778 u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z518 u15 15),Z4550,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1340,Z6110,Z1340,Z1340⟩,⟨(R (R u42 Z2160 42) u58 58),(R Z7026 u64 64),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,Z3259⟩,⟨⟨(R u78 Z692 78),(R Z4993 u15 15),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u62 Z1518 62),(R Z6390 u111 111),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u112 (R (R Z2502 u110 110) u111 111) 112),(R Z7358 u110 110),(R u112 (R (R Z2502 u110 110) u111 111) 112),(R u112 (R (R Z2502 u110 110) u111 111) 112)⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3859,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z990 4),Z5364,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1825 4),(R Z6662 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2751 117),Z7692,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z332 u87 87),Z4290,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5719,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2009,(R Z6879 u110 110),Z2009,Z2009⟩,⟨(R u121 Z2942 121),(R (R Z7812 u110 110) u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4645,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1386,Z6178,Z1386,Z1386⟩,⟨Z2223,(R Z7091 u110 110),Z2223,Z2223⟩,Z3351⟩,⟨⟨Z748,(R Z5035 u15 15),Z748,Z748⟩,⟨(R u23 Z1571 23),Z6453,(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2576,(R Z7440 u110 110),Z2576,Z2576⟩,Z3595⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3882,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),Z5430,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1862 68),Z6719,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2817 53),(R Z7711 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4366,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1277 121),Z5958,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2058 112),Z6964,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z3015 57),(R (R Z7841 u64 64) u111 111),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4907 u15 15),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1441 u96 96),Z6253,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u112 Z2275 112),(R Z7134 u111 111),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3390⟩,⟨⟨(R u65 Z840 65),Z5096,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1618 32),Z6498,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2635,(R Z7500 u64 64),Z2635,Z2635⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3752,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z903,Z5157,Z903,Z903⟩,⟨Z1735,(R Z6553 u110 110),Z1735,Z1735⟩,⟨(R u120 Z2699 120),(R Z7617 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4090 u15 15),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1114,Z5526,Z1114,Z1114⟩,⟨Z1937,Z6820,Z1937,Z1937⟩,⟨(R u120 Z2902 120),(R Z7753 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z436,Z4484,Z436,Z436⟩,⟨Z1328,Z6042,Z1328,Z1328⟩,⟨(R u121 Z2126 121),Z7010,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z639,(R Z4958 u15 15),Z639,Z639⟩,⟨Z1498,(R Z6338 u111 111),Z1498,Z1498⟩,⟨Z2413,(R Z7245 u111 111),Z2413,Z2413⟩,Z3472⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3800,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z968 u87 87),Z5326,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1797,(R Z6614 u110 110),Z1797,Z1797⟩,⟨(R u117 Z2738 117),(R Z7672 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4168,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u23 Z1136 23),Z5580,(R u23 Z1136 23),(R u23 Z1136 23)⟩,⟨Z1973,(R Z6860 u111 111),Z1973,Z1973⟩,⟨(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z7787 u110 110),(R (R (R u57 Z2929 57) u58 58) u61 61),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩⟩,⟨⟨Z529,Z4592,Z529,Z529⟩,⟨Z1358,Z6126,Z1358,Z1358⟩,⟨Z2193,(R (R Z7033 u64 64) u110 110),Z2193,Z2193⟩,(R u120 (R u112 Z3298 112) 120)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5001 u15 15),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u78 Z1543 78),Z6409,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u112 (R Z2506 u110 110) 112),Z7400,(R u112 (R Z2506 u110 110) 112),(R u112 (R Z2506 u110 110) 112)⟩,Z3553⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3864,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1006 68),Z5389,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1833 4),(R Z6678 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2759 53),Z7697,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4310,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),Z5742,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2022,(R Z6898 u111 111),Z2022,Z2022⟩,⟨(R u121 Z2981 121),(R Z7819 u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4673,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1391,Z6193,Z1391,Z1391⟩,⟨Z2235,Z7118,Z2235,Z2235⟩,Z3357⟩,⟨⟨(R Z756 u111 111),Z5073,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1598,Z6466,Z1598,Z1598⟩,⟨Z2598,(R Z7450 u111 111),Z2598,Z2598⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3886,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),Z5453,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),Z6729,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z7717 u64 64),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4376,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1291,Z5974,Z1291,Z1291⟩,⟨(R u120 (R u112 Z2064 112) 120),(R Z6981 u64 64),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u121 Z3039 121),(R (R (R Z7850 u64 64) u110 110) u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z619,(R Z4913 u15 15),Z619,Z619⟩,⟨(R (R Z1445 u96 96) u124 124),Z6274,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2299,(R Z7149 u111 111),Z2299,Z2299⟩,Z3417⟩,⟨⟨Z859,Z5104,Z859,Z859⟩,⟨(R (R u32 Z1629 32) u64 64),Z6510,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2648,Z7513,Z2648,Z2648⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3757,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z913,Z5167,Z913,Z913⟩,⟨Z1761,Z6562,Z1761,Z1761⟩,⟨(R u53 Z2721 53),(R (R Z7631 u64 64) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4104 u15 15),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1118,Z5536,Z1118,Z1118⟩,⟨Z1945,Z6831,Z1945,Z1945⟩,⟨(R u120 Z2906 120),(R Z7762 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u78 Z467 78),Z4509,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1332,Z6070,Z1332,Z1332⟩,⟨(R u42 Z2140 42),Z7017,(R u42 Z2140 42),(R u42 Z2140 42)⟩,Z3211⟩,⟨⟨(R u78 Z679 78),(R Z4967 u15 15),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u32 Z1502 32),Z6358,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R Z2424 u15 15) u48 48),(R Z7261 u110 110),(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3823,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z976 4),Z5332,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1808,Z6630,Z1808,Z1808⟩,⟨(R u117 Z2742 117),(R Z7681 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z277,Z4187,Z277,Z277⟩,⟨(R u23 Z1151 23),Z5674,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1977,Z6869,Z1977,Z1977⟩,⟨(R u121 Z2933 121),(R Z7792 u110 110),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z538,Z4604,Z538,Z538⟩,⟨Z1370,Z6146,Z1370,Z1370⟩,⟨Z2198,Z7038,Z2198,Z2198⟩,Z3321⟩,⟨⟨Z732,(R Z5007 u15 15),Z732,Z732⟩,⟨(R u32 (R u23 Z1555 23) 32),Z6422,(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7422 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3874,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1013 68),Z5403,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1838 4),(R Z6694 u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2763 53),(R Z7702 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4316,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1254 57),Z5806,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2027 u111 111),(R Z6916 u64 64),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R (R Z7829 u64 64) u110 110),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R u4 Z566 4),Z4691,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1396,Z6214,Z1396,Z1396⟩,⟨Z2239,Z7123,Z2239,Z2239⟩,Z3375⟩,⟨⟨(R u78 Z785 78),Z5080,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z6482 u111 111),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2607,Z7461,Z2607,Z2607⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4058 u15 15),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1087,Z5473,Z1087,Z1087⟩,⟨(R u117 Z1903 117),Z6743,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7723 u110 110),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4390,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1302,Z5989,Z1302,Z1302⟩,⟨(R u120 Z2068 120),Z6986,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u60 Z3062 60)⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4937 u15 15),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1453,Z6298,Z1453,Z1453⟩,⟨(R Z2320 u61 61),(R Z7160 u111 111),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3424⟩,⟨⟨Z877,Z5110,Z877,Z877⟩,⟨Z1659,Z6526,Z1659,Z1659⟩,⟨Z2661,Z7522,Z2661,Z2661⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z888,Z5132,Z888,Z888⟩,⟨(R u65 Z1698 65),Z6537,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u60 Z2674 60),(R Z7574 u110 110),(R u60 Z2674 60),(R u60 Z2674 60)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4075 u15 15),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1100,Z5487,Z1100,Z1100⟩,⟨(R u117 Z1913 117),Z6782,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2893 120),(R (R Z7731 u64 64) u111 111),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u65 Z415 65),Z4404,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1316,Z6006,Z1316,Z1316⟩,⟨Z2083,(R Z7000 u64 64),Z2083,Z2083⟩,(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩,⟨⟨(R u78 Z631 78),(R Z4944 u15 15),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1472 u61 61),Z6310,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2346 u110 110),Z7205,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z941,Z5313,Z941,Z941⟩,⟨Z1782,Z6578,Z1782,Z1782⟩,⟨(R u53 Z2728 53),(R Z7649 u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z244,Z4126,Z244,Z244⟩,⟨Z1125,Z5554,Z1125,Z1125⟩,⟨Z1951,(R Z6836 u111 111),Z1951,Z1951⟩,⟨(R u120 Z2911 120),(R Z7768 u64 64),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R Z514 u15 15),Z4524,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1337,(R Z6100 u64 64),Z1337,Z1337⟩,⟨(R u42 Z2154 42),(R Z7023 u110 110),(R u42 Z2154 42),(R u42 Z2154 42)⟩,(R Z3237 u61 61)⟩,⟨⟨(R u78 Z686 78),(R Z4974 u15 15),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1511 32),Z6374,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u112 Z2499 112),(R Z7342 u64 64),(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3500⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3841,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z986 4),Z5354,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1817,(R Z6650 u64 64),Z1817,Z1817⟩,⟨(R u117 Z2748 117),Z7688,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z328 u87 87),Z4268,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R u32 (R u23 Z1190 23) 32),Z5686,(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨Z1995,(R Z6875 u111 111),Z1995,Z1995⟩,⟨(R u121 Z2939 121),Z7801,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z545,Z4629,Z545,Z545⟩,⟨Z1377,(R Z6166 u64 64),Z1377,Z1377⟩,⟨Z2215,(R Z7079 u111 111),Z2215,Z2215⟩,Z3337⟩,⟨⟨Z742,(R Z5028 u15 15),Z742,Z742⟩,⟨(R u23 Z1564 23),Z6442,(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2560,Z7434,Z2560,Z2560⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3879,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),Z5423,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1857 68),(R (R Z6706 u64 64) u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2786 117),(R Z7708 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4345,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1271 121),Z5856,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2053 u56 56),Z6948,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3012 57),(R (R Z7837 u110 110) u111 111),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4708,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z6242,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R u60 (R u42 Z2256 42) 60),Z7129,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,Z3384⟩,⟨⟨Z811,Z5091,Z811,Z811⟩,⟨(R u32 Z1612 32),Z6493,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2613,(R (R Z7485 u64 64) u110 110),Z2613,Z2613⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z897,Z5140,Z897,Z897⟩,⟨(R u42 Z1717 42),Z6545,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨(R Z2689 u56 56),(R Z7596 u64 64),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4080 u15 15),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1105,Z5521,Z1105,Z1105⟩,⟨Z1924,Z6807,Z1924,Z1924⟩,⟨(R u120 Z2899 120),(R Z7744 u110 110),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u65 Z428 65),Z4420,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1325,Z6022,Z1325,Z1325⟩,⟨(R u121 Z2121 121),(R Z7006 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u62 Z3178 62)⟩,⟨⟨(R u78 Z635 78),(R Z4954 u15 15),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1495,Z6326,Z1495,Z1495⟩,⟨(R u62 Z2356 62),Z7241,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z964 u87 87),Z5319,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1790,Z6606,Z1790,Z1790⟩,⟨(R u53 Z2735 53),(R Z7659 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z253 u14 14),Z4142,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u23 Z1130 23),Z5565,(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z1963,(R Z6845 u111 111),Z1963,Z1963⟩,⟨(R u57 Z2926 57),(R Z7779 u111 111),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z519 u15 15),Z4551,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1341,Z6114,Z1341,Z1341⟩,⟨(R (R u42 Z2161 42) u58 58),(R Z7028 u111 111),(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,(R Z3260 u111 111)⟩,⟨⟨(R u78 Z695 78),(R Z4994 u15 15),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1531,Z6394,Z1531,Z1531⟩,⟨(R u112 (R (R Z2503 u110 110) u111 111) 112),(R Z7361 u64 64),(R u112 (R (R Z2503 u110 110) u111 111) 112),(R u112 (R (R Z2503 u110 110) u111 111) 112)⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3860,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z999 68),Z5365,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1827 4),Z6666,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2752 117),(R Z7693 u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z333 u87 87),Z4293,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1235,Z5724,Z1235,Z1235⟩,⟨Z2010,(R (R Z6880 u64 64) u110 110),Z2010,Z2010⟩,⟨(R u121 Z2943 121),(R (R Z7814 u64 64) u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4646,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1387,Z6182,Z1387,Z1387⟩,⟨Z2224,Z7093,Z2224,Z2224⟩,Z3352⟩,⟨⟨(R Z753 u111 111),(R Z5042 u15 15),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1591,Z6454,Z1591,Z1591⟩,⟨(R Z2581 u58 58),(R Z7441 u111 111),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3596⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3883,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),Z5445,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1863 68),Z6720,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2818 53),Z7712,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4367,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),Z5962,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 Z2059 120),(R Z6967 u110 110),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3036 121),(R Z7844 u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4909 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6258,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7136 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3412⟩,⟨⟨(R u65 Z845 65),Z5097,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1620 32),Z6500,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2639,Z7501,Z2639,Z2639⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3753,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z905,Z5159,Z905,Z905⟩,⟨Z1744,(R Z6554 u110 110),Z1744,Z1744⟩,⟨(R u120 Z2704 120),(R Z7624 u111 111),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4091 u15 15),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1115,Z5527,Z1115,Z1115⟩,⟨Z1938,(R Z6826 u111 111),Z1938,Z1938⟩,⟨(R u120 Z2903 120),(R Z7755 u110 110),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z440,Z4490,Z440,Z440⟩,⟨Z1329,Z6054,Z1329,Z1329⟩,⟨(R u121 Z2128 121),(R Z7013 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z640,(R Z4960 u15 15),Z640,Z640⟩,⟨Z1499,Z6342,Z1499,Z1499⟩,⟨Z2415,(R Z7247 u64 64),Z2415,Z2415⟩,Z3473⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3801,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z969 u87 87),Z5328,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1799,(R Z6618 u111 111),Z1799,Z1799⟩,⟨(R u117 Z2739 117),(R Z7677 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4169,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u23 Z1137 23),Z5655,(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨(R Z1974 u110 110),(R Z6862 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2930 121),(R Z7788 u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z531,Z4599,Z531,Z531⟩,⟨Z1363,Z6129,Z1363,Z1363⟩,⟨Z2194,(R Z7034 u111 111),Z2194,Z2194⟩,Z3317⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5003 u15 15),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1548 u96 96) u126 126),Z6410,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7401,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3555⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3866,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u68 Z1008 68),Z5391,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1834 4),Z6682,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2760 53),Z7699,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4311,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1250 57),Z5746,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2024 u111 111),(R Z6900 u64 64),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7822 u64 64),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨(R u4 Z561 4),Z4674,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1393,Z6202,Z1393,Z1393⟩,⟨(R Z2236 u111 111),Z7119,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3359⟩,⟨⟨(R Z757 u111 111),Z5074,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R Z1600 u87 87) u96 96),Z6470,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2600,(R Z7452 u64 64),Z2600,Z2600⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3903,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z1070 u87 87),Z5456,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u53 Z1879 53),(R Z6730 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 (R u23 Z2822 23) 53),Z7718,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨(R u68 Z378 68),Z4378,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1296,Z5978,Z1296,Z1296⟩,⟨(R u112 Z2065 112),Z6982,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z3040 121),(R (R Z7851 u64 64) u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4915 u15 15),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6278 u110 110),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2310,(R Z7155 u111 111),Z2310,Z2310⟩,Z3418⟩,⟨⟨Z864,Z5106,Z864,Z864⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z6517 u110 110),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2649,Z7514,Z2649,Z2649⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z914,Z5171,Z914,Z914⟩,⟨(R Z1762 u106 106),(R Z6565 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2722 53),(R Z7639 u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4117 u15 15),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1119,Z5537,Z1119,Z1119⟩,⟨Z1946,Z6832,Z1946,Z1946⟩,⟨(R u120 Z2907 120),(R (R Z7763 u110 110) u111 111),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u78 Z472 78),Z4510,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1333,Z6078,Z1333,Z1333⟩,⟨(R u42 Z2143 42),(R Z7018 u110 110),(R u42 Z2143 42),(R u42 Z2143 42)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u78 Z680 78),(R Z4968 u15 15),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z6361,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z7275 u111 111),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,Z3491⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3830,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z978 4),Z5334,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1813,Z6634,Z1813,Z1813⟩,⟨(R u117 Z2743 117),(R (R Z7682 u110 110) u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z281,Z4188,Z281,Z281⟩,⟨(R u23 Z1153 23),Z5675,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1982,(R Z6870 u110 110),Z1982,Z1982⟩,⟨(R u121 Z2934 121),(R (R Z7793 u64 64) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z540,Z4618,Z540,Z540⟩,⟨Z1372,Z6150,Z1372,Z1372⟩,⟨Z2207,Z7042,Z2207,Z2207⟩,Z3323⟩,⟨⟨Z733,(R Z5011 u15 15),Z733,Z733⟩,⟨(R u32 Z1557 32),Z6426,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7423,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3875,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1015 68),Z5407,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),(R (R Z6697 u64 64) u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7703,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z347 4),Z4322,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1256,Z5810,Z1256,Z1256⟩,⟨(R Z2028 u111 111),(R Z6931 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R (R Z7831 u64 64) u111 111),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨(R u68 Z574 68),Z4692,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u60 Z1398 60),(R Z6218 u110 110),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R Z2240 u111 111),(R Z7124 u110 110),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3376⟩,⟨⟨(R u78 Z786 78),Z5082,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R (R Z1604 u87 87) u96 96),Z6486,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2608,Z7466,Z2608,Z2608⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4064 u15 15),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1088,Z5475,Z1088,Z1088⟩,⟨(R u117 Z1905 117),Z6746,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2843 117),(R Z7724 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4392,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1305,Z5990,Z1305,Z1305⟩,⟨(R u120 (R u112 Z2070 112) 120),(R Z6989 u111 111),(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u78 Z626 78),(R Z4938 u15 15),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1455,Z6302,Z1455,Z1455⟩,⟨(R Z2321 u61 61),Z7161,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3425⟩,⟨⟨Z879,Z5114,Z879,Z879⟩,⟨(R u1 Z1663 1),(R Z6529 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2663,(R Z7527 u110 110),Z2663,Z2663⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3733,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z892,Z5133,Z892,Z892⟩,⟨(R u65 Z1700 65),Z6538,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u60 Z2675 60),(R Z7577 u64 64),(R u60 Z2675 60),(R u60 Z2675 60)⟩⟩,⟨⟨Z175,(R Z4076 u15 15),Z175,Z175⟩,⟨Z1101,Z5494,Z1101,Z1101⟩,⟨(R u117 Z1914 117),Z6784,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2894 120),(R Z7737 u110 110),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u65 Z418 65),Z4417,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1317,Z6010,Z1317,Z1317⟩,⟨(R u57 (R u42 Z2086 42) 57),Z7002,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u78 Z632 78),(R Z4947 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1476,Z6314,Z1476,Z1476⟩,⟨(R Z2347 u111 111),(R Z7237 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z945,Z5315,Z945,Z945⟩,⟨Z1787,(R Z6588 u110 110),Z1787,Z1787⟩,⟨(R u53 Z2729 53),(R Z7651 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4128,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1126,Z5558,Z1126,Z1126⟩,⟨Z1954,Z6837,Z1954,Z1954⟩,⟨(R u57 Z2920 57),(R Z7773 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4533,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1338,Z6102,Z1338,Z1338⟩,⟨(R (R u42 Z2157 42) u58 58),(R Z7024 u111 111),(R (R u42 Z2157 42) u58 58),(R (R u42 Z2157 42) u58 58)⟩,Z3255⟩,⟨⟨(R u78 Z689 78),(R Z4978 u15 15),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z6378,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u112 Z2500 112),(R Z7349 u110 110),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3854,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z987 4),Z5355,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1818,Z6654,Z1818,Z1818⟩,⟨(R u117 Z2749 117),Z7689,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z329,Z4278,Z329,Z329⟩,⟨(R u120 Z1221 120),Z5697,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2004,Z6876,Z2004,Z2004⟩,⟨(R u121 Z2940 121),(R Z7805 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z546,Z4630,Z546,Z546⟩,⟨Z1381,Z6170,Z1381,Z1381⟩,⟨Z2217,Z7084,Z2217,Z2217⟩,Z3339⟩,⟨⟨Z743,(R Z5030 u15 15),Z743,Z743⟩,⟨Z1566,(R Z6446 u64 64),Z1566,Z1566⟩,⟨Z2572,Z7435,Z2572,Z2572⟩,Z3593⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3880,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),Z5425,(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u68 Z1859 68),(R Z6710 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2789 117),(R Z7709 u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4346,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1274 121),Z5914,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6958 u64 64),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z3013 57),(R Z7838 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4905 u15 15),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1422,Z6246,Z1422,Z1422⟩,⟨(R u60 (R u42 Z2258 42) 60),Z7132,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,Z3385⟩,⟨⟨(R u1 Z814 1),Z5093,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1614 32),Z6494,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2623,(R (R Z7487 u64 64) u111 111),Z2623,Z2623⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3739,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z899,Z5142,Z899,Z899⟩,⟨(R u42 Z1726 42),Z6546,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u120 Z2693 120),(R Z7601 u110 110),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4088 u15 15),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1110,Z5523,Z1110,Z1110⟩,⟨Z1926,Z6812,Z1926,Z1926⟩,⟨(R u120 Z2900 120),(R Z7745 u111 111),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4480,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1326,(R Z6026 u64 64),Z1326,Z1326⟩,⟨(R u121 Z2123 121),(R Z7008 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z637,(R Z4955 u15 15),Z637,Z637⟩,⟨Z1496,Z6330,Z1496,Z1496⟩,⟨(R u62 (R u42 Z2365 42) 62),Z7243,(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3797,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z966 u87 87),Z5321,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1791,Z6610,Z1791,Z1791⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7664 u111 111),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R Z254 u14 14),Z4158,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u23 Z1134 23),Z5572,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨(R Z1971 u110 110),(R Z6847 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z2927 57),(R Z7783 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z525,Z4552,Z525,Z525⟩,⟨Z1349,Z6118,Z1349,Z1349⟩,⟨(R (R u42 Z2162 42) u58 58),(R Z7030 u64 64),(R (R u42 Z2162 42) u58 58),(R (R u42 Z2162 42) u58 58)⟩,(R Z3261 u111 111)⟩,⟨⟨(R u78 Z699 78),(R Z4996 u15 15),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u78 Z1532 78),(R Z6398 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u112 (R (R Z2504 u110 110) u111 111) 112),(R (R Z7394 u64 64) u110 110),(R u112 (R (R Z2504 u110 110) u111 111) 112),(R u112 (R (R Z2504 u110 110) u111 111) 112)⟩,Z3538⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3861,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1002 68),Z5372,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1828 4),(R Z6670 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2753,(R Z7694 u111 111),Z2753,Z2753⟩⟩,⟨⟨Z334,Z4294,Z334,Z334⟩,⟨(R u57 Z1239 57),Z5727,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2013,Z6895,Z2013,Z2013⟩,⟨(R u121 Z2944 121),(R (R Z7816 u64 64) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4647,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1389,Z6186,Z1389,Z1389⟩,⟨Z2225,Z7109,Z2225,Z2225⟩,Z3353⟩,⟨⟨(R Z754 u111 111),(R Z5046 u15 15),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1592,Z6458,Z1592,Z1592⟩,⟨(R Z2582 u58 58),(R Z7443 u64 64),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3884,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),Z5446,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1864 68),Z6726,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 (R u23 Z2819 23) 53),Z7713,(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4368,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),Z5966,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2060,(R Z6970 u64 64),Z2060,Z2060⟩,⟨(R u121 Z3037 121),(R (R Z7845 u64 64) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4910 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1443 u96 96) u124 124),Z6262,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2295,(R Z7141 u110 110),Z2295,Z2295⟩,Z3413⟩,⟨⟨(R u65 Z849 65),Z5101,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 Z1623 32),Z6502,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2645,(R Z7509 u111 111),Z2645,Z2645⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3754,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z908,Z5164,Z908,Z908⟩,⟨Z1750,(R Z6557 u111 111),Z1750,Z1750⟩,⟨(R u120 Z2705 120),(R (R Z7627 u110 110) u111 111),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4092 u15 15),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1116,Z5531,Z1116,Z1116⟩,⟨Z1939,(R Z6828 u64 64),Z1939,Z1939⟩,⟨(R u120 Z2904 120),(R Z7758 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u42 Z450 42),Z4493,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1330,Z6061,Z1330,Z1330⟩,⟨(R Z2131 u106 106),Z7014,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨Z641,(R Z4961 u15 15),Z641,Z641⟩,⟨Z1500,(R Z6346 u64 64),Z1500,Z1500⟩,⟨Z2418,(R Z7254 u111 111),Z2418,Z2418⟩,Z3475⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3803,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z970,Z5329,Z970,Z970⟩,⟨Z1802,Z6622,Z1802,Z1802⟩,⟨(R u117 Z2740 117),(R Z7678 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4185,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u23 Z1146 23),Z5657,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R Z1975 u110 110),Z6863,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2931 121),(R Z7790 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z532,Z4600,Z532,Z532⟩,⟨Z1364,Z6138,Z1364,Z1364⟩,⟨Z2195,(R (R Z7035 u64 64) u111 111),Z2195,Z2195⟩,Z3318⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z5004 u15 15),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1553,Z6414,Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7410 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3563⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3868,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z1010 68),Z5392,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1836 4),(R Z6686 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7700,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u4 Z341 4),Z4312,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1251 57),Z5795,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2025 u111 111),Z6910,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z2999,(R Z7824 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z563 4),Z4689,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1394,Z6206,Z1394,Z1394⟩,⟨(R Z2237 u111 111),Z7120,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3372⟩,⟨⟨Z758,Z5076,Z758,Z758⟩,⟨(R (R Z1601 u87 87) u96 96),Z6474,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2601,(R Z7457 u110 110),Z2601,Z2601⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3954,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1076,Z5458,Z1076,Z1076⟩,⟨(R u53 Z1885 53),Z6734,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7719 u110 110),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z379 68),Z4380,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1299,Z5982,Z1299,Z1299⟩,⟨(R u120 Z2066 120),Z6983,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u121 Z3041 121),(R (R Z7852 u64 64) u111 111),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4916 u15 15),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1447,(R Z6282 u111 111),Z1447,Z1447⟩,⟨(R Z2316 u61 61),Z7158,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3420⟩,⟨⟨Z871,Z5107,Z871,Z871⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z6518 u110 110),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2659,(R Z7518 u110 110),Z2659,Z2659⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3775,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z915,Z5178,Z915,Z915⟩,⟨(R Z1763 u106 106),(R Z6566 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2724 53),(R Z7640 u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4118 u15 15),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1122,Z5541,Z1122,Z1122⟩,⟨Z1948,Z6833,Z1948,Z1948⟩,⟨(R u120 Z2908 120),(R (R Z7765 u64 64) u110 110),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u78 Z478 78),Z4511,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1334,Z6082,Z1334,Z1334⟩,⟨(R u42 Z2147 42),Z7020,(R u42 Z2147 42),(R u42 Z2147 42)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u78 Z681 78),(R Z4970 u15 15),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1505,Z6362,Z1505,Z1505⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z7280 u111 111),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3833,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z980 4),Z5335,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1814,(R Z6638 u110 110),Z1814,Z1814⟩,⟨(R u117 Z2744 117),(R (R Z7684 u64 64) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z303 u15 15),Z4254,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1182,Z5679,Z1182,Z1182⟩,⟨Z1984,(R Z6871 u111 111),Z1984,Z1984⟩,⟨(R u121 Z2936 121),(R (R Z7795 u64 64) u111 111),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z541,Z4619,Z541,Z541⟩,⟨Z1373,(R Z6154 u110 110),Z1373,Z1373⟩,⟨Z2210,Z7068,Z2210,Z2210⟩,Z3325⟩,⟨⟨Z734,(R Z5021 u15 15),Z734,Z734⟩,⟨(R u32 (R u23 Z1558 23) 32),Z6430,(R u32 (R u23 Z1558 23) 32),(R u32 (R u23 Z1558 23) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7430 u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3876,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1016 68),Z5411,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1851 68),(R (R Z6698 u64 64) u110 110),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7704 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z351 4),Z4324,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1265 121),Z5823,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2029 u111 111),Z6934,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z7833 u110 110),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R u68 Z577 68),Z4705,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R Z6222 u111 111),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨(R Z2241 u111 111),Z7126,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3378⟩,⟨⟨(R u112 (R u78 Z788 78) 112),Z5087,(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u32 Z1608 32),(R Z6489 u64 64),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2609,Z7472,Z2609,Z2609⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4066 u15 15),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1090,Z5480,Z1090,Z1090⟩,⟨(R u117 Z1907 117),Z6753,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2844 117),(R Z7726 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u1 Z396 1),Z4398,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1310 u58 58),Z5994,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R u112 Z2071 112),Z6990,(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩,⟨⟨(R u78 Z627 78),(R Z4940 u15 15),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1469 u61 61),Z6305,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z7169 u64 64) u110 110),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3427⟩,⟨⟨Z882,Z5127,Z882,Z882⟩,⟨(R u65 Z1689 65),(R Z6530 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,(R Z7528 u111 111),Z2665,Z2665⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3735,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z894,Z5137,Z894,Z894⟩,⟨Z1706,Z6541,Z1706,Z1706⟩,⟨(R u60 Z2680 60),(R Z7587 u64 64),(R u60 Z2680 60),(R u60 Z2680 60)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4077 u15 15),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1103,Z5498,Z1103,Z1103⟩,⟨(R u117 Z1917 117),(R Z6803 u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 Z2895 120),(R Z7740 u64 64),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4418,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1320,(R Z6014 u110 110),Z1320,Z1320⟩,⟨(R u57 (R u42 Z2089 42) 57),Z7003,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z633 78),(R Z4951 u15 15),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1478,Z6318,Z1478,Z1478⟩,⟨(R u42 Z2353 42),Z7238,(R u42 Z2353 42),(R u42 Z2353 42)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z952,Z5316,Z952,Z952⟩,⟨Z1788,(R Z6598 u64 64),Z1788,Z1788⟩,⟨(R u53 Z2731 53),Z7655,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4134,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1127,Z5560,Z1127,Z1127⟩,⟨Z1957,(R Z6838 u64 64),Z1957,Z1957⟩,⟨(R u57 Z2921 57),Z7776,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z517,Z4536,Z517,Z517⟩,⟨Z1339,Z6106,Z1339,Z1339⟩,⟨(R (R u42 Z2159 42) u58 58),Z7025,(R (R u42 Z2159 42) u58 58),(R (R u42 Z2159 42) u58 58)⟩,(R Z3258 u111 111)⟩,⟨⟨(R u78 Z690 78),(R Z4991 u15 15),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R Z6386 u110 110),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u112 (R (R Z2501 u110 110) u111 111) 112),(R Z7352 u64 64),(R u112 (R (R Z2501 u110 110) u111 111) 112),(R u112 (R (R Z2501 u110 110) u111 111) 112)⟩,Z3506⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3858,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z989 4),Z5362,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1822 4),(R Z6658 u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2750 117),Z7690,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z330 u87 87),Z4282,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u120 Z1224 120),Z5701,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2007,(R (R Z6878 u110 110) u111 111),Z2007,Z2007⟩,⟨(R u121 Z2941 121),(R Z7807 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4632,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1384,Z6174,Z1384,Z1384⟩,⟨Z2219,Z7086,Z2219,Z2219⟩,Z3341⟩,⟨⟨Z745,(R Z5031 u15 15),Z745,Z745⟩,⟨(R u23 Z1568 23),Z6450,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2573,Z7437,Z2573,Z2573⟩,Z3594⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3881,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1043 53),Z5426,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1860 68),Z6716,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2806,Z7710,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z366 68),Z4347,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1276 121),Z5954,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6960,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z3014 57),(R (R Z7839 u64 64) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4906 u15 15),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1423,Z6250,Z1423,Z1423⟩,⟨(R u112 Z2273 112),(R Z7133 u110 110),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3386⟩,⟨⟨(R u1 Z819 1),Z5094,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u32 Z1617 32),Z6496,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2634,(R Z7488 u64 64),Z2634,Z2634⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3750,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z901,Z5147,Z901,Z901⟩,⟨(R u42 Z1729 42),Z6549,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u120 Z2698 120),(R Z7604 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4089 u15 15),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1113,Z5524,Z1113,Z1113⟩,⟨Z1935,Z6818,Z1935,Z1935⟩,⟨(R u120 Z2901 120),(R Z7747 u64 64),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4482,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1327,Z6030,Z1327,Z1327⟩,⟨(R u121 Z2125 121),Z7009,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z638,(R Z4957 u15 15),Z638,Z638⟩,⟨Z1497,(R Z6334 u110 110),Z1497,Z1497⟩,⟨Z2412,(R Z7244 u110 110),Z2412,Z2412⟩,Z3471⟩⟩,⟨⟨⟨Z35,Z3799,Z35,Z35⟩,⟨Z967,Z5322,Z967,Z967⟩,⟨Z1796,(R Z6613 u110 110),Z1796,Z1796⟩,⟨(R u117 Z2737 117),(R Z7666 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z262 78),Z4166,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u23 Z1135 23),Z5576,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R Z1972 u110 110),(R Z6852 u110 110),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2928 57),(R Z7784 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z526,Z4590,Z526,Z526⟩,⟨Z1352,Z6122,Z1352,Z1352⟩,⟨Z2189,(R (R Z7031 u110 110) u111 111),Z2189,Z2189⟩,(R Z3263 u111 111)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4997 u15 15),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u78 Z1534 78),Z6406,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u112 (R Z2505 u111 111) 112),(R Z7397 u64 64),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,Z3540⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3862,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1004 68),Z5382,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1831 4),(R Z6674 u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z7696 u64 64),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u4 Z335 4),Z4296,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),Z5731,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2016,(R Z6897 u110 110),Z2016,Z2016⟩,⟨(R u121 Z2945 121),Z7818,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4648,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1390,Z6190,Z1390,Z1390⟩,⟨Z2230,(R Z7117 u64 64),Z2230,Z2230⟩,Z3355⟩,⟨⟨(R Z755 u111 111),(R Z5050 u15 15),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1595,Z6462,Z1595,Z1595⟩,⟨(R Z2585 u58 58),(R Z7449 u110 110),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3885,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),Z5448,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,(R Z6728 u111 111),Z1871,Z1871⟩,⟨(R u53 Z2820 53),(R Z7715 u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4374,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,Z5970,Z1288,Z1288⟩,⟨(R u112 Z2061 112),(R Z6978 u110 110),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z3038 121),(R (R Z7847 u64 64) u111 111),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨Z599,(R Z4912 u15 15),Z599,Z599⟩,⟨(R Z1444 u124 124),Z6266,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2296,(R Z7142 u111 111),Z2296,Z2296⟩,Z3415⟩,⟨⟨(R u65 Z851 65),Z5103,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6506,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2646,(R Z7511 u64 64),Z2646,Z2646⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,Z5166,Z911,Z911⟩,⟨(R Z1760 u106 106),Z6561,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2716 u124 124),(R (R Z7629 u64 64) u110 110),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4101 u15 15),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1117,Z5534,Z1117,Z1117⟩,⟨Z1942,Z6830,Z1942,Z1942⟩,⟨(R u120 Z2905 120),(R Z7759 u110 110),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R Z461 u14 14),Z4496,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1331,Z6066,Z1331,Z1331⟩,⟨(R u42 Z2137 42),(R Z7015 u64 64),(R u42 Z2137 42),(R u42 Z2137 42)⟩,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z651,(R Z4965 u15 15),Z651,Z651⟩,⟨(R u32 Z1501 32),Z6350,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z7256 u64 64),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3806,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z973 4),Z5331,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1805,(R Z6626 u64 64),Z1805,Z1805⟩,⟨(R u117 Z2741 117),(R Z7679 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4186,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u23 Z1150 23),Z5662,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z1976 u110 110),Z6864,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2932 121),(R (R Z7791 u110 110) u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z535,Z4601,Z535,Z535⟩,⟨Z1366,Z6142,Z1366,Z1366⟩,⟨Z2196,(R Z7036 u64 64),Z2196,Z2196⟩,Z3319⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5006 u15 15),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u32 Z1554 32),Z6418,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7412,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3566⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3873,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1012 68),Z5396,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1837 4),(R (R Z6690 u110 110) u111 111),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z7701 u110 110),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u4 Z345 4),Z4314,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1253 57),Z5802,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2026,(R Z6914 u111 111),Z2026,Z2026⟩,⟨(R u60 (R u57 Z3000 57) 60),(R (R Z7827 u110 110) u111 111),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R u4 Z564 4),Z4690,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1395 32),Z6210,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2238 u111 111),Z7122,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3373⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z5077,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R Z1602 u96 96),(R Z6478 u110 110),(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2602,(R Z7460 u64 64),Z2602,Z2602⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4052 u15 15),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1082,Z5463,Z1082,Z1082⟩,⟨(R u117 Z1900 117),Z6737,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7720 u111 111),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z387,Z4388,Z387,Z387⟩,⟨Z1300,Z5986,Z1300,Z1300⟩,⟨(R u112 Z2067 112),Z6985,(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R u60 Z3060 60)⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4920 u15 15),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1450,Z6294,Z1450,Z1450⟩,⟨(R Z2319 u61 61),(R Z7159 u110 110),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3422⟩,⟨⟨Z875,Z5109,Z875,Z875⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z6522 u111 111),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2660,(R Z7521 u64 64),Z2660,Z2660⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3776,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,Z5182,Z917,Z917⟩,⟨(R Z1764 u106 106),(R Z6568 u64 64),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2725 53),(R Z7642 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z225,(R Z4119 u15 15),Z225,Z225⟩,⟨Z1123,Z5551,Z1123,Z1123⟩,⟨Z1949,Z6834,Z1949,Z1949⟩,⟨(R u120 Z2909 120),(R Z7766 u111 111),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R Z490 u106 106),Z4512,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1335,(R Z6086 u110 110),Z1335,Z1335⟩,⟨(R u42 Z2149 42),(R Z7021 u64 64),(R u42 Z2149 42),(R u42 Z2149 42)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u78 Z683 78),(R Z4971 u15 15),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u62 Z1507 62),Z6366,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u112 Z2497 112),(R (R Z7289 u64 64) u110 110),(R u112 Z2497 112),(R u112 Z2497 112)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3835,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z982 4),Z5339,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1815,(R Z6642 u111 111),Z1815,Z1815⟩,⟨(R u117 Z2745 117),(R (R Z7686 u64 64) u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z316,Z4258,Z316,Z316⟩,⟨(R u32 (R u23 Z1184 23) 32),Z5681,(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨Z1985,Z6872,Z1985,Z1985⟩,⟨(R u121 Z2937 121),Z7797,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z543,Z4626,Z543,Z543⟩,⟨Z1374,(R Z6158 u111 111),Z1374,Z1374⟩,⟨Z2212,Z7071,Z2212,Z2212⟩,Z3327⟩,⟨⟨Z736,(R Z5023 u15 15),Z736,Z736⟩,⟨(R u32 Z1560 32),(R Z6434 u110 110),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7431 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3577⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3877,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1023,Z5419,Z1023,Z1023⟩,⟨(R u68 Z1853 68),(R (R Z6700 u64 64) u110 110),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7706,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u4 Z352 4),Z4338,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1268 121),Z5827,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2030,Z6935,Z2030,Z2030⟩,⟨(R u57 Z3010 57),(R Z7834 u111 111),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4706,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z6226,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2242,(R Z7127 u64 64),Z2242,Z2242⟩,Z3380⟩,⟨⟨(R u112 (R u78 Z797 78) 112),Z5088,(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,⟨(R u32 Z1609 32),(R Z6490 u64 64),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2610,(R Z7480 u111 111),Z2610,Z2610⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4068 u15 15),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1093,Z5482,Z1093,Z1093⟩,⟨(R u117 Z1909 117),(R Z6761 u111 111),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2846 117),(R (R Z7729 u64 64) u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4400,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1311 u58 58),Z5998,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R u120 (R u112 Z2073 112) 120),(R Z6991 u64 64),(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩,⟨⟨(R u78 Z628 78),(R Z4941 u15 15),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1470 u61 61),Z6306,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2344 u110 110) u111 111),Z7191,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3428⟩,⟨⟨Z885,Z5129,Z885,Z885⟩,⟨(R u65 Z1692 65),Z6533,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,(R Z7530 u64 64),Z2666,Z2666⟩,Z3712⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33607 ok33607)
