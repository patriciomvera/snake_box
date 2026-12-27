import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s33134 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457359) (lf 155653) (lf 155653)) (node (lf 2751782949) (lf 1035953267681312868) (lf 2751782949) (lf 2751782949)) (node (lf 6107537483) (lf 1008919572671791182) (lf 6107537483) (lf 6107537483)) (node (lf 909355) (lf 846773496498749454) (lf 909355) (lf 909355))) (node (node (lf 11476770955) (lf 3424633) (lf 11476770955) (lf 11476770955)) (node (lf 1071961176731369638) (lf 927836086876094508) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 62128917192777) (lf 1026940569861783642) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419363561) (lf 7231952429390097743908) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10182981044251920580612) (lf 981883683739484212) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3825524759) (lf 8412643138097551884340) (lf 3825524759) (lf 3825524759)) (node (lf 66526426865689) (lf 1022408384407977998) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007675) (lf 140751448539216) (lf 1007675) (lf 1007675))) (node (node (lf 12819112087) (lf 113255335444487) (lf 12819112087) (lf 12819112087)) (node (lf 175926021652512) (lf 102263037788218) (lf 175926021652512) (lf 175926021652512)) (node (lf 1876195) (lf 1022435875017654328) (lf 1876195) (lf 1876195)) (lf 3326231))) (node (node (node (lf 7158066364012550996100) (lf 3293529) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 126452897923174) (lf 12416589993) (lf 12416589993)) (node (lf 1679437) (lf 8486529207877977800782) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 846777894947979284) (lf 1859755) (lf 1859755))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 16174686353) (lf 8265123224305089069100) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609906966728) (lf 1026943868799320160) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 9445818463007429755056) (lf 1153022670817132582) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 5972959257) (lf 98965107228724) (lf 5972959257) (lf 5972959257)) (node (lf 3825639449) (lf 8855419039062914973748) (lf 3825639449) (lf 3825639449)) (node (lf 1126021967331868826) (lf 1022401787874983958) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 1153060609606910140) (lf 17181474884) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 999887088542466190) (lf 119855827861588) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 55531042054213) (lf 1026922977675739194) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 17181728956) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3309861))) (node (node (node (lf 1237127) (lf 3375461) (lf 1237127) (lf 1237127)) (node (lf 12550758563) (lf 138546921832453) (lf 12550758563) (lf 12550758563)) (node (lf 1062962225558880396) (lf 1035947767908483156) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175177957) (lf 1153025968278323222) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288604689) (lf 981879282806915077) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 8855473077860397006892) (lf 12550824099) (lf 12550824099)) (node (lf 14698569875) (lf 1080989263351119972) (lf 14698569875) (lf 14698569875)) (node (lf 2023635) (lf 7969876242132420296752) (lf 2023635) (lf 2023635))) (node (node (lf 1269907) (lf 1035930175722176517) (lf 1269907) (lf 1269907)) (node (lf 11585104751532957843482) (lf 1080962874669400116) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15101321423) (lf 828750299010629664) (lf 15101321423) (lf 15101321423)) (node (lf 3227907) (lf 1153043564893814872) (lf 3227907) (lf 3227907))) (node (node (lf 2885984291) (lf 138547525812308) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 9298086866831360507980) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755045) (lf 1044959922616074328) (lf 66527500755045) (lf 66527500755045)) (lf 3391797))) (node (node (node (lf 1646725) (lf 3539307) (lf 1646725) (lf 1646725)) (node (lf 8707655931444491223180) (lf 7600896322462261133356) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967695) (lf 1135033558256894036) (lf 131405666967695) (lf 131405666967695)) (node (lf 7449927759) (lf 846777895753285664) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812127763) (lf 1135001673158066220) (lf 1812127763) (lf 1812127763)) (node (lf 103916265447573) (lf 8486340042399976734772) (lf 103916265447573) (lf 103916265447573)) (node (lf 14564253847) (lf 1022399588180606988) (lf 14564253847) (lf 14564253847)) (node (lf 991351) (lf 7969876246530466807864) (lf 991351) (lf 991351))) (node (node (lf 12684845205) (lf 102263037575175) (lf 12684845205) (lf 12684845205)) (node (lf 12685058221) (lf 927843783457488954) (lf 12685058221) (lf 12685058221)) (node (lf 141302345490641) (lf 1022413883576811558) (lf 141302345490641) (lf 141302345490641)) (lf 3260685)) (node (node (lf 99517413499043) (lf 1135026961187028999) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973352521) (lf 8486529206778466173004) (lf 5973352521) (lf 5973352521)) (node (lf 128108608659657) (lf 7231952416195958210572) (lf 128108608659657) (lf 128108608659657)) (lf 3440961)))) (node (node (node (node (lf 548875) (lf 3260753) (lf 548875) (lf 548875)) (node (lf 3288670245) (lf 125352379449351) (lf 3288670245) (lf 3288670245)) (node (lf 6107521091) (lf 1135020364117213262) (lf 6107521091) (lf 6107521091)) (node (lf 614443) (lf 140750105985038) (lf 614443) (lf 614443))) (node (node (lf 13624369291) (lf 3187075) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176328683662) (lf 8855364991469339918380) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 123709085573325) (lf 1035947769116541018) (lf 123709085573325) (lf 123709085573325)) (node (lf 141303419347153) (lf 140750106165284) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 810731505810817156) (lf 1035926879268028468) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437260579666500304918) (lf 927840487741177908) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 12691900407449987383320) (lf 1022425976594284558) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2072701) (lf 2097340) (lf 2072701) (lf 2072701))) (node (node (lf 14966841505) (lf 1035941173053407310) (lf 14966841505) (lf 14966841505)) (node (lf 1597507) (lf 8855419042361449857082) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1044959920468590648) (lf 1876069) (lf 1876069)) (lf 3277083))) (node (node (node (lf 303109) (lf 3473755) (lf 303109) (lf 303109)) (node (lf 3020251171) (lf 1135039056553410672) (lf 3020251171) (lf 3020251171)) (node (lf 100344827885064449117683724) (lf 8855473096552094679118) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 9224444023323630321834) (lf 12617678868) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1187983) (lf 810742499852582956) (lf 1187983) (lf 1187983)) (node (lf 1466419) (lf 981879284820557868) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906933904) (lf 1080987063925211232) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974899) (lf 17181229094) (lf 974899) (lf 974899))) (node (node (lf 14563877015) (lf 927843783054671879) (lf 14563877015) (lf 14563877015)) (node (lf 8120639529) (lf 8855446060660679245876) (lf 8120639529) (lf 8120639529)) (node (lf 1826911) (lf 124807187447830) (lf 1826911) (lf 1826911)) (node (lf 14093884496544902398014) (lf 1153035867104346182) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 999903581216882830) (lf 125353386082388) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 97926681115941660810297348) (lf 1035930176930496570) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 140752723623998) (lf 57731273252903) (lf 57731273252903)) (lf 3309863))) (node (node (node (lf 335879) (lf 3506533) (lf 335879) (lf 335879)) (node (lf 24741897609229) (lf 6862999537914772619308) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523106831) (lf 1026943867054456916) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980484325) (lf 17181098006) (lf 16980484325) (lf 16980484325))) (node (node (lf 11879456911) (lf 1026915281966759980) (lf 11879456911) (lf 11879456911)) (node (lf 31339638579237) (lf 1080958476622889004) (lf 31339638579237) (lf 31339638579237)) (node (lf 48933972254741) (lf 1080990362460094566) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056371) (lf 118759067680816) (lf 2056371) (lf 2056371))) (node (node (lf 12550627475) (lf 1080966172666970117) (lf 12550627475) (lf 12550627475)) (node (lf 103916399648939) (lf 98964503199796) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827023) (lf 1022435873407041568) (lf 1827023) (lf 1827023)) (lf 3514795)) (node (node (lf 11476983971) (lf 9060728916) (lf 11476983971) (lf 11476983971)) (node (lf 15503794375) (lf 1035940071327039564) (lf 15503794375) (lf 15503794375)) (node (lf 66527500755017) (lf 2097379) (lf 66527500755017) (lf 66527500755017)) (lf 3359031))) (node (node (node (lf 1384601) (lf 3441009) (lf 1384601) (lf 1384601)) (node (lf 11879669927) (lf 8412553061706957799468) (lf 11879669927) (lf 11879669927)) (node (lf 8781650092566125297806) (lf 131949851967572) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974511) (lf 999902482107449376) (lf 1974511) (lf 1974511))) (node (node (lf 10134659219) (lf 837768495663366196) (lf 10134659219) (lf 10134659219)) (node (lf 103915996881045) (lf 837768495193604148) (lf 103915996881045) (lf 103915996881045)) (node (lf 14966907031) (lf 828739303894351884) (lf 14966907031) (lf 14966907031)) (node (lf 2023655) (lf 114361557975096) (lf 2023655) (lf 2023655))) (node (node (lf 12684894349) (lf 981896878013235276) (lf 12684894349) (lf 12684894349)) (node (lf 1135011022429913260) (lf 8486430117691059191866) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 141302345441441) (lf 1044959919260631078) (lf 141302345441441) (lf 141302345441441)) (lf 3244303)) (node (node (lf 6641602578041397330052) (lf 119855223881735) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399367) (lf 1026932873683042380) (lf 14027399367) (lf 14027399367)) (node (lf 1080992019110461608) (lf 7969876222341210996748) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359043)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 7046832169) (lf 1080990363466727526) (lf 7046832169) (lf 7046832169)) (node (lf 14698520779) (lf 8486484171881704013902) (lf 14698520779) (lf 14698520779)) (node (lf 2056429) (lf 1153030365788028942) (lf 2056429) (lf 2056429))) (node (node (lf 42334217707533) (lf 3416479) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583703085) (lf 981879282807242796) (lf 7583703085) (lf 7583703085)) (node (lf 132506252353743) (lf 9298239996915272777818) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419314353) (lf 1153030367264423972) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1237139) (lf 98964099989509) (lf 1237139) (lf 1237139)) (node (lf 11437512784544570589206) (lf 1035926877187506228) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1794139) (lf 140754333843470) (lf 1794139) (lf 1794139)) (node (lf 208915598884972) (lf 108864402407486) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 12819062927) (lf 113258758340686) (lf 12819062927) (lf 12819062927)) (node (lf 13624713411) (lf 8412724206189379584058) (lf 13624713411) (lf 13624713411)) (node (lf 13134568226422340206660) (lf 140754334187576) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3277089))) (node (node (node (lf 1351813) (lf 3244383) (lf 1351813) (lf 1351813)) (node (lf 10994520700901422022666) (lf 138546787581957) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912724082829) (lf 1080977168320561230) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 1153043560330412052) (lf 7584194637) (lf 7584194637))) (node (node (lf 1695887) (lf 927836086473162757) (lf 1695887) (lf 1695887)) (node (lf 3557187603) (lf 1008900882584829996) (lf 3557187603) (lf 3557187603)) (node (lf 5704933443) (lf 123153759010912) (lf 5704933443) (lf 5704933443)) (node (lf 13651140118577370775602) (lf 1153022671488221232) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 14563942553) (lf 102260219002887) (lf 14563942553) (lf 14563942553)) (node (lf 12416614552) (lf 8486529193584326639668) (lf 12416614552) (lf 12416614552)) (node (lf 69825364451407) (lf 15234940950) (lf 69825364451407) (lf 69825364451407)) (node (lf 141304157569248) (lf 1153043563685855302) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1297089471455625232) (lf 131948912214023) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 918844288368394372) (lf 9298239979323086733370) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 135805324288167) (lf 15235334214) (lf 135805324288167) (lf 135805324288167)) (lf 3440941))) (node (node (node (lf 79791760605869320014184452) (lf 3457383) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11068532857727317475340) (lf 8264952087519248678956) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100949364644900102929465414) (lf 123153758814292) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484269) (lf 1153030366593335322) (lf 16980484269) (lf 16980484269))) (node (node (lf 14027071633) (lf 1080958477495304236) (lf 14027071633) (lf 14027071633)) (node (lf 1387139475112869924) (lf 94566456688684) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1531272257522401300) (lf 126452293894246) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 9224480056518695862450) (lf 12617973816) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14698111123) (lf 102263507845178) (lf 14698111123) (lf 14698111123)) (node (lf 9224218816401005428890) (lf 8043699252721969889338) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332689952801) (lf 1022408385884373028) (lf 53332689952801) (lf 53332689952801)) (lf 3211529)) (node (node (lf 29140078338083) (lf 1026940570868416602) (lf 29140078338083) (lf 29140078338083)) (node (lf 8486430125394151096454) (lf 8265123241897275113548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738633) (lf 140753059471464) (lf 66527500738633) (lf 66527500738633)) (lf 3391803))) (node (node (node (lf 1006739467) (lf 3359091) (lf 1006739467) (lf 1006739467)) (node (lf 11879637135) (lf 9297996777246626889772) (lf 11879637135) (lf 11879637135)) (node (lf 53331750412365) (lf 8412724223781565628506) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974385) (lf 1153030366995988512) (lf 1974385) (lf 1974385))) (node (node (lf 10403111059) (lf 918833288956182580) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 8412634130898297126964) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568621060246) (lf 1022431474018287628) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 1693419988264484952) (lf 1153040264211398712) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 103364831690892) (lf 112159112495180) (lf 103364831690892) (lf 103364831690892)) (node (lf 1040447) (lf 927843786276061242) (lf 1040447) (lf 1040447)) (node (lf 1153045214564909216) (lf 15235153968) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3195157)) (node (node (lf 8412526040113757855876) (lf 123154362990688) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 14564270277) (lf 1035940072937799756) (lf 14564270277) (lf 14564270277)) (node (lf 1080992018976014504) (lf 1153049057351761932) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3342661)))) (node (node (node (node (lf 1597579) (lf 3178841) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 1135033558256893959) (lf 15637749927) (lf 15637749927)) (node (lf 13893197963) (lf 981897976920883278) (lf 13893197963) (lf 13893197963)) (node (lf 2056431) (lf 122055320911886) (lf 2056431) (lf 2056431))) (node (node (lf 13758472331) (lf 3539325) (lf 13758472331) (lf 13758472331)) (node (lf 11879686313) (lf 1080958476085788716) (lf 11879686313) (lf 11879686313)) (node (lf 132506252353741) (lf 1135026961321525338) (lf 132506252353741) (lf 132506252353741)) (node (lf 9445818464107210014896) (lf 1153043561404153892) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 2214797333) (lf 1135006070465789957) (lf 2214797333) (lf 2214797333)) (node (lf 8120639541) (lf 98964502904884) (lf 8120639541) (lf 8120639541)) (node (lf 12765696389844702937114) (lf 1022435872601735188) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304224653501) (lf 17181425726) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14966513807) (lf 1135020364855738446) (lf 14966513807) (lf 14966513807)) (node (lf 1613893) (lf 9298167921729048674362) (lf 1613893) (lf 1613893)) (node (lf 9003074085041039229124) (lf 1540195) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178789))) (node (node (node (lf 188423) (lf 3375457) (lf 188423) (lf 188423)) (node (lf 11611234443) (lf 8456699909) (lf 11611234443) (lf 11611234443)) (node (lf 1062963875027697860) (lf 113258154360910) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7315693613) (lf 8560117995003019984918) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957263) (lf 94563637493765) (lf 5435957263) (lf 5435957263)) (node (lf 3959840787) (lf 8855464070661142249516) (lf 3959840787) (lf 3959840787)) (node (lf 1794259) (lf 9298194966416557129828) (lf 1794259) (lf 1794259)) (node (lf 2007251) (lf 999902483181191216) (lf 2007251) (lf 2007251))) (node (node (lf 50031738707987) (lf 1008908577555300359) (lf 50031738707987) (lf 50031738707987)) (node (lf 1531963) (lf 8855473082258443518004) (lf 1531963) (lf 1531963)) (node (lf 123710025195727) (lf 124807187480602) (lf 123710025195727) (lf 123710025195727)) (node (lf 17248944352) (lf 17181573200) (lf 17248944352) (lf 17248944352))) (node (node (lf 15100813465) (lf 9060679764) (lf 15100813465) (lf 15100813465)) (node (lf 1026932878649892996) (lf 1135009369135480890) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076843046387410583718) (lf 1044959922079203408) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244337))) (node (node (node (lf 1646727) (lf 3359083) (lf 1646727) (lf 1646727)) (node (lf 103915728511117) (lf 810742498980167724) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858300559) (lf 1135032458745249876) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211047) (lf 90170691190816) (lf 7584211047) (lf 7584211047))) (node (node (lf 1543675923) (lf 94566053412871) (lf 1543675923) (lf 1543675923)) (node (lf 1387139475112755220) (lf 837768492375031860) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 14967054535) (lf 1135039055949430896) (lf 14967054535) (lf 14967054535)) (node (lf 138554908639412) (lf 7231979461982978293816) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10805797013) (lf 1135009369000722439) (lf 10805797013) (lf 10805797013)) (node (lf 139100906021045) (lf 8855355991966666555450) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401457250336) (lf 1022421580024102948) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3326217)) (node (node (lf 55528894341157) (lf 1080983766396960858) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047028807) (lf 981896877409255500) (lf 7047028807) (lf 7047028807)) (node (lf 108807456308923179341512744) (lf 7674566187574735667212) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3522875))) (node (node (node (lf 2885902347) (lf 3539315) (lf 2885902347) (lf 2885902347)) (node (lf 11476983951) (lf 8855355984270085161004) (lf 11476983951) (lf 11476983951)) (node (lf 62128917192783) (lf 9298167939321234718810) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577312605488510992432) (lf 17181179936) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220629) (lf 927840488345157684) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424645268) (lf 918833288486420532) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1777753) (lf 1022398488803180558) (lf 1777753) (lf 1777753)) (node (lf 1693419987324829752) (lf 140750240579646) (lf 1693419987324829752) (lf 1693419987324829752))) (node (node (lf 10805797007) (lf 1135019265344110668) (lf 10805797007) (lf 10805797007)) (node (lf 4228325409) (lf 1035930175722389562) (lf 4228325409) (lf 4228325409)) (node (lf 827491) (lf 124807187726392) (lf 827491) (lf 827491)) (lf 3211543)) (node (node (lf 15503532199) (lf 123153758814213) (lf 15503532199) (lf 15503532199)) (node (lf 15638143177) (lf 1135019264605880396) (lf 15638143177) (lf 15638143177)) (node (lf 893003) (lf 8191075022739054264334) (lf 893003) (lf 893003)) (lf 3375437))))) (node (node (node (node (node (lf 90119) (lf 3178833) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 1080989263820882020) (lf 3288670247) (lf 3288670247)) (node (lf 5302214723) (lf 1026933971449708622) (lf 5302214723) (lf 5302214723)) (node (lf 811083) (lf 8191147080333092323342) (lf 811083) (lf 811083))) (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 1071953479747289230) (lf 8043708252224643252268) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 101553310987325458780586000) (lf 9298185953719744233562) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 141303419363537) (lf 101166076067876) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10182981059645284720644) (lf 981883680853491719) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4228276263) (lf 8855364995867386429492) (lf 4228276263) (lf 4228276263)) (node (lf 66526963769417) (lf 1022413881966198798) (lf 66526963769417) (lf 66526963769417)) (node (lf 2072827) (lf 14497054808) (lf 2072827) (lf 2072827))) (node (node (lf 14966595735) (lf 113258758045774) (lf 14966595735) (lf 14966595735)) (node (lf 175926021586976) (lf 8265123232001670463546) (lf 175926021586976) (lf 175926021586976)) (node (lf 1892579) (lf 12348842040) (lf 1892579) (lf 1892579)) (lf 3162395))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 15637815465) (lf 131950321795184) (lf 15637815465) (lf 15637815465)) (node (lf 44535388921869) (lf 8855464089352839921742) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056395) (lf 7231952420594004721684) (lf 2056395) (lf 2056395))) (node (node (lf 1215980696489771014) (lf 3473791) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 132503030833321) (lf 8412697176895033917484) (lf 132503030833321) (lf 132503030833321)) (node (lf 8265082710607389065360) (lf 8855473106447699329120) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1007735) (lf 1153025969352065062) (lf 1007735) (lf 1007735))) (node (node (lf 5973155865) (lf 918836587491065914) (lf 5973155865) (lf 5973155865)) (node (lf 8120639541) (lf 981883682867068980) (lf 8120639541) (lf 8120639541)) (node (lf 1126021967331803290) (lf 1022405086409916438) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1139548161054703804) (lf 1153043563551637572) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 999903581619568790) (lf 123154228576340) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 55531042086981) (lf 9298185936127558189114) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1022425979815510078) (lf 1892455) (lf 1892455)) (lf 3162407))) (node (node (node (lf 1368199) (lf 3391845) (lf 1368199) (lf 1368199)) (node (lf 12550758539) (lf 138547391611004) (lf 12550758539) (lf 12550758539)) (node (lf 1062963875027648652) (lf 119854821228628) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16980517101) (lf 1153029266813255702) (lf 16980517101) (lf 16980517101))) (node (node (lf 5436088337) (lf 981879285692973100) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 1035922480349102124) (lf 12550824083) (lf 12550824083)) (node (lf 48933972369477) (lf 1135032458745413732) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023603) (lf 1153029268558086192) (lf 2023603) (lf 2023603))) (node (node (lf 1269899) (lf 1035930177802911802) (lf 1269899) (lf 1269899)) (node (lf 11585104749883086422042) (lf 9298239976024551850036) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967070927) (lf 1022418281220735008) (lf 14967070927) (lf 14967070927)) (node (lf 3260675) (lf 17181687902) (lf 3260675) (lf 3260675))) (node (node (lf 3422855203) (lf 8456404997) (lf 3422855203) (lf 3422855203)) (node (lf 12027736542807803314182) (lf 927853681880711244) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642343) (lf 140752723837016) (lf 66528037642343) (lf 66528037642343)) (lf 3424565))) (node (node (node (lf 1253521) (lf 3285391) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486540) (lf 837764094328520748) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8781650092566125297862) (lf 126452293746772) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735119) (lf 101165807632416) (lf 8523735119) (lf 8523735119))) (node (node (lf 5570224147) (lf 94566456066053) (lf 5570224147) (lf 5570224147)) (node (lf 134702859493557) (lf 8855274923874838855732) (lf 134702859493557) (lf 134702859493557)) (node (lf 16577667223) (lf 1022401787203895308) (lf 16577667223) (lf 16577667223)) (node (lf 8523800679) (lf 107764488110136) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684845197) (lf 102263642112058) (lf 12684845197) (lf 12684845197)) (node (lf 139100905971885) (lf 8043708259921224646714) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345490593) (lf 124807187578918) (lf 141302345490593) (lf 141302345490593)) (lf 3326221)) (node (node (lf 125905692565667) (lf 1135026961925505114) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047094345) (lf 8855464088253328293964) (lf 7047094345) (lf 7047094345)) (node (lf 132506789388489) (lf 1153022669072302092) (lf 132506789388489) (lf 132506789388489)) (lf 3473729)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342673) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 1135032458745249797) (lf 3825541157) (lf 3825541157)) (node (lf 6107521035) (lf 113258154065998) (lf 6107521035) (lf 6107521035)) (node (lf 109412288176133264657432618) (lf 104463134605326) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 927836089292013612) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 9298194960918998990938) (lf 132505178595533) (lf 132505178595533)) (node (lf 141303419347121) (lf 1153025969217847332) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1237015) (lf 1035926879402246196) (lf 1237015) (lf 1237015)) (node (lf 11437512784544570687526) (lf 981883680853753908) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 15101272265) (lf 1022431474152505358) (lf 15101272265) (lf 15101272265)) (node (lf 208915598884972) (lf 140752388063326) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10403111055) (lf 1080977169192976462) (lf 10403111055) (lf 10403111055)) (node (lf 4765294659) (lf 981886981401952314) (lf 4765294659) (lf 4765294659)) (node (lf 59930430971973) (lf 140749837197368) (lf 59930430971973) (lf 59930430971973)) (lf 3178785))) (node (node (node (lf 565253) (lf 3490139) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 131949851967493) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531386380) (lf 1035941172046774350) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1941613) (lf 104463537258516) (lf 1941613) (lf 1941613))) (node (node (lf 13892722831) (lf 837764097616855084) (lf 13892722831) (lf 13892722831)) (node (lf 434227) (lf 9298140892434703007788) (lf 434227) (lf 434227)) (node (lf 8855446076609772716176) (lf 9298240000213807661152) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 811091) (lf 7231952435987167510576) (lf 811091) (lf 811091))) (node (node (lf 12416393365) (lf 927843786880041018) (lf 12416393365) (lf 12416393365)) (node (lf 8120639513) (lf 1008905280631341108) (lf 8120639513) (lf 8120639513)) (node (lf 53332690034767) (lf 1022425977131155478) (lf 53332690034767) (lf 53332690034767)) (node (lf 14093884496544365527102) (lf 1153040265150922822) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1318945) (lf 126452897726548) (lf 1318945) (lf 1318945)) (node (lf 125907571876035) (lf 9298194943326812946490) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118798918) (lf 15235317828) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3244331))) (node (node (node (lf 204817) (lf 3539301) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 7527082324569524437036) (lf 26941055082509) (lf 26941055082509)) (node (lf 61029271347279) (lf 1035951066443415636) (lf 61029271347279) (lf 61029271347279)) (node (lf 15906676941) (lf 1153018271965249562) (lf 15906676941) (lf 15906676941))) (node (node (lf 11879456909) (lf 1026915282100977708) (lf 11879456909) (lf 11879456909)) (node (lf 31339638579221) (lf 9298239971626505338924) (lf 31339638579221) (lf 31339638579221)) (node (lf 1531272257522516036) (lf 9298240003512342544486) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1859795) (lf 17181311024) (lf 1859795) (lf 1859795))) (node (node (lf 12550627467) (lf 1080966174076698682) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 1135006070600597556) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 15235022880) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 12013854883) (lf 1008926172224684122) (lf 12013854883) (lf 12013854883)) (node (lf 13893165251) (lf 112158239785036) (lf 13893165251) (lf 13893165251)) (node (lf 66528037642341) (lf 2097403) (lf 66528037642341) (lf 66528037642341)) (lf 3408183))) (node (node (node (lf 1646745) (lf 3457393) (lf 1646745) (lf 1646745)) (node (lf 12819243179) (lf 8486340038001930223660) (lf 12819243179) (lf 12819243179)) (node (lf 8781650092566125265038) (lf 138546787582036) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 104464342564896) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 837768490630152199) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460773) (lf 7600977391653600460852) (lf 134702859460773) (lf 134702859460773)) (node (lf 16577519767) (lf 124807187365900) (lf 16577519767) (lf 16577519767)) (node (lf 66528440295513) (lf 8191291218610912624696) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12684796045) (lf 1026932874152804428) (lf 12684796045) (lf 12684796045)) (node (lf 1564735) (lf 8855364999165921312826) (lf 1564735) (lf 1564735)) (node (lf 141302345375905) (lf 1022418282294476848) (lf 141302345375905) (lf 141302345375905)) (lf 3260687)) (node (node (lf 8412490009117514285188) (lf 119855828156506) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14564270279) (lf 8855473095452583051340) (lf 14564270279) (lf 14564270279)) (node (lf 8855486620552901755048) (lf 1153030365653811212) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3457347)))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 7046897705) (lf 126451891093511) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 8855419053356566134862) (lf 13758980235) (lf 13758980235)) (node (lf 1941707) (lf 114358739402766) (lf 1941707) (lf 1941707))) (node (node (lf 9887652990688889487364) (lf 3441021) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583703081) (lf 1008900880974118956) (lf 7583703081) (lf 7583703081)) (node (lf 123709085573265) (lf 1080983765792981082) (lf 123709085573265) (lf 123709085573265)) (node (lf 132506789224625) (lf 1153035864822644772) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1677910037) (lf 98964972961844) (lf 1677910037) (lf 1677910037)) (node (lf 11437512784544167936022) (lf 1080962874132299828) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 52232909905947) (lf 1022401787740766228) (lf 52232909905947) (lf 52232909905947)) (node (lf 208915598884972) (lf 1153030369009254462) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 14966546575) (lf 1135020364117164037) (lf 14966546575) (lf 14966546575)) (node (lf 14161584323) (lf 8486511182484352008250) (lf 14161584323) (lf 14161584323)) (node (lf 13134568226422340206628) (lf 124807321976894) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3326241))) (node (node (node (lf 1613957) (lf 3277151) (lf 1613957) (lf 1613957)) (node (lf 1417387) (lf 138547391594616) (lf 1417387) (lf 1417387)) (node (lf 112713566560397) (lf 9298239990318203011150) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 7305658333195195957270) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187857) (lf 927836090164428844) (lf 1187857) (lf 1187857)) (node (lf 483379) (lf 9298167914032467279916) (lf 483379) (lf 483379)) (node (lf 5704933395) (lf 1135030259856408672) (lf 5704933395) (lf 5704933395)) (node (lf 2023669) (lf 891816092124102704) (lf 2023669) (lf 2023669))) (node (node (lf 14564139161) (lf 102263641767994) (lf 14564139161) (lf 14564139161)) (node (lf 101716906541208) (lf 8855464075059188760628) (lf 101716906541208) (lf 101716906541208)) (node (lf 1576312652513886286) (lf 1044959918186889238) (lf 1576312652513886286) (lf 1576312652513886286)) (node (lf 17249042672) (lf 1153049061244076102) (lf 17249042672) (lf 17249042672))) (node (node (lf 1319065) (lf 131950455947348) (lf 1319065) (lf 1319065)) (node (lf 8412634141899923931268) (lf 1080966173606936634) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 1044959921408114758) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457325))) (node (node (node (lf 1187975) (lf 3228009) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 8412526040109193527340) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644900102929465358) (lf 1035953265466703956) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906480301) (lf 1153035864151556122) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027202705) (lf 1080958477629521964) (lf 14027202705) (lf 14027202705)) (node (lf 1387139475112869908) (lf 1135001672554086444) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14967054547) (lf 1135033558391292006) (lf 14967054547) (lf 14967054547)) (node (lf 16980549861) (lf 999902483718062136) (lf 16980549861) (lf 16980549861))) (node (node (lf 14698111115) (lf 102263642062906) (lf 14698111115) (lf 14698111115)) (node (lf 9224227823600260169882) (lf 8265060181606887161914) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332287299617) (lf 1022413883442593828) (lf 53332287299617) (lf 53332287299617)) (lf 3227913)) (node (node (lf 55528357404707) (lf 1035947770123173978) (lf 55528357404707) (lf 55528357404707)) (node (lf 4899528773) (lf 8412697194487219961932) (lf 4899528773) (lf 4899528773)) (node (lf 66527500738601) (lf 1152999579327774732) (lf 66527500738601) (lf 66527500738601)) (lf 3440955))) (node (node (node (lf 1812045835) (lf 3391859) (lf 1812045835) (lf 1812045835)) (node (lf 12819243151) (lf 837764097147093036) (lf 12819243151) (lf 12819243151)) (node (lf 62127843434573) (lf 8486511200076538052698) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856913489) (lf 8191291205416773091360) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 918833285130780679) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 8855355988668131672116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108004269683425430) (lf 15234859020) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 1693419988264484920) (lf 17181376568) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 103364428988556) (lf 112158239719431) (lf 103364428988556) (lf 103364428988556)) (node (lf 8523341883) (lf 981886979388637242) (lf 8523341883) (lf 8523341883)) (node (lf 1153045214564843680) (lf 1044959919931719728) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3277077)) (node (node (lf 1368103) (lf 1135030259721961477) (lf 1368103) (lf 1368103)) (node (lf 15638012101) (lf 1080976068808933452) (lf 15638012101) (lf 15638012101)) (node (lf 909421) (lf 1153002877996924942) (lf 909421) (lf 909421)) (lf 3162439)))) (node (node (node (node (lf 1335443) (lf 3211609) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 1135033558995271782) (lf 11879653541) (lf 11879653541)) (node (lf 14698504387) (lf 1008919574282502222) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 17181032462) (lf 1958091) (lf 1958091))) (node (node (lf 13758505101) (lf 3359103) (lf 13758505101) (lf 13758505101)) (node (lf 11879686289) (lf 94566053740588) (lf 11879686289) (lf 11879686289)) (node (lf 123709085556881) (lf 8486529217773582450784) (lf 123709085556881) (lf 123709085556881)) (node (lf 8892402629997261095088) (lf 6789194543922755797030) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825410069) (lf 1135006071070359604) (lf 3825410069) (lf 3825410069)) (node (lf 466969) (lf 8265123228703135580212) (lf 466969) (lf 466969)) (node (lf 12765696388194831515674) (lf 15234924564) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1153060609606975724) (lf 1153043563148984382) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14966841495) (lf 113258154016773) (lf 14966841495) (lf 14966841495)) (node (lf 55530505150531) (lf 1008908579568877626) (lf 55530505150531) (lf 55530505150531)) (node (lf 9003074085041039229092) (lf 1859772) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195173))) (node (node (node (lf 319495) (lf 3408225) (lf 319495) (lf 319495)) (node (lf 1400995) (lf 8926511224) (lf 1400995) (lf 1400995)) (node (lf 936861435992506508) (lf 1135020364251758670) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8389501005) (lf 1153022669743390742) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214731789) (lf 94566926155820) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 1026915281094344748) (lf 12550840499) (lf 12550840499)) (node (lf 1728707) (lf 1035953267077333092) (lf 1728707) (lf 1728707)) (node (lf 2007219) (lf 140750106263600) (lf 2007219) (lf 2007219))) (node (node (lf 50031738707979) (lf 1008908580172857402) (lf 50031738707979) (lf 50031738707979)) (node (lf 32439015923739) (lf 1035926878395613236) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101321435) (lf 15234973722) (lf 15101321435) (lf 15101321435)) (node (lf 141304157569248) (lf 1153043564356943952) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 15100813457) (lf 138546787287045) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 927853679062138956) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 140751447810128) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260721))) (node (node (node (lf 1187973) (lf 3391851) (lf 1187973) (lf 1187973)) (node (lf 103915460010125) (lf 9297969755648862617644) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609573945543) (lf 125352782102612) (lf 122609573945543) (lf 122609573945543)) (node (lf 8523751535) (lf 7674638256163890004000) (lf 8523751535) (lf 8523751535))) (node (node (lf 1812111379) (lf 94567060668460) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740181) (lf 8043618184630142189620) (lf 101716973740181) (lf 101716973740181)) (node (lf 16577716441) (lf 138546921832568) (lf 16577716441) (lf 16577716441)) (node (lf 2023543) (lf 104465953177656) (lf 2023543) (lf 2023543))) (node (node (lf 10805797005) (lf 1135009369739460666) (lf 10805797005) (lf 10805797005)) (node (lf 12685107373) (lf 918836586618650682) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401054597152) (lf 15235055652) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3178765)) (node (node (lf 88253503491431971867082756) (lf 119855693889626) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436416069) (lf 1008918474770874444) (lf 5436416069) (lf 5436416069)) (node (lf 108807751488355205487591464) (lf 7231862344203410636812) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3350935))) (node (node (node (lf 5033385995) (lf 3252619) (lf 5033385995) (lf 5033385995)) (node (lf 12819193999) (lf 918828890037256236) (lf 12819193999) (lf 12819193999)) (node (lf 62127843418185) (lf 1008926171754922074) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 1153043561135718432) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 46732801122323) (lf 98964972666932) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228325427) (lf 927840484922605620) (lf 4228325427) (lf 4228325427)) (node (lf 66526963769429) (lf 1022399588314824718) (lf 66526963769429) (lf 66526963769429)) (node (lf 1024123) (lf 13154877508) (lf 1024123) (lf 1024123))) (node (node (lf 12819112091) (lf 112158642372613) (lf 12819112091) (lf 12819112091)) (node (lf 4228259873) (lf 1080966172667183162) (lf 4228259873) (lf 4228259873)) (node (lf 843875) (lf 855785090914435128) (lf 843875) (lf 843875)) (lf 3227927)) (node (node (lf 15503515811) (lf 123153758814215) (lf 15503515811) (lf 15503515811)) (node (lf 8560262142083443769540) (lf 112158642733132) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 892971) (lf 1153009475066789902) (lf 892971) (lf 892971)) (lf 3440973))))) (node (node (node (node (node (lf 548871) (lf 3211601) (lf 548871) (lf 548871)) (node (lf 3825541159) (lf 1080989263955099748) (lf 3825541159) (lf 3825541159)) (node (lf 6107553867) (lf 1080977167783460942) (lf 6107553867) (lf 6107553867)) (node (lf 811051) (lf 101164599672846) (lf 811051) (lf 811051))) (node (node (lf 10403045515) (lf 3473785) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176731369614) (lf 8265069181109560524844) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 101553901283135817486237712) (lf 1026940570264436826) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507191877809) (lf 1153022670682914852) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12147925139) (lf 981883683873701940) (lf 12147925139) (lf 12147925139)) (node (lf 4228177943) (lf 927840487338524724) (lf 4228177943) (lf 4228177943)) (node (lf 12691792317210304249880) (lf 1022418280012775438) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2056411) (lf 14899707998) (lf 2056411) (lf 2056411))) (node (node (lf 12819112079) (lf 981897977524863054) (lf 12819112079) (lf 12819112079)) (node (lf 1441185969377509408) (lf 8412697184591615311930) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1859779) (lf 15235219512) (lf 1859779) (lf 1859779)) (lf 3195163))) (node (node (node (lf 106501) (lf 3391835) (lf 106501) (lf 106501)) (node (lf 15637881001) (lf 131950456012912) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 1026933972792016974) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056363) (lf 101165002326036) (lf 2056363) (lf 2056363))) (node (node (lf 9961593089371192508422) (lf 3506559) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 132503030833297) (lf 8486484153190006341676) (lf 132503030833297) (lf 132503030833297)) (node (lf 8855378520966094717072) (lf 1035951067651424352) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974947) (lf 1153030367398641702) (lf 974947) (lf 974947))) (node (node (lf 10268893333) (lf 918836587625283642) (lf 10268893333) (lf 10268893333)) (node (lf 66524279119913) (lf 9298140896832749518900) (lf 66524279119913) (lf 66524279119913)) (node (lf 1126020317460381850) (lf 1022407285433204758) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14093884496544902529118) (lf 1153049061109858372) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 999903581619568782) (lf 123154362794068) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 97926090784102505085681668) (lf 1026922978078392378) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391796839) (lf 1044959920871243838) (lf 65428391796839) (lf 65428391796839)) (lf 3211559))) (node (node (node (lf 1630343) (lf 3424613) (lf 1630343) (lf 1630343)) (node (lf 1417261) (lf 138546921832455) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1135026961187029076) (lf 1695823) (lf 1695823)) (node (lf 16175177933) (lf 1153030366324899862) (lf 16175177933) (lf 16175177933))) (node (node (lf 5436219409) (lf 981879282806915079) (lf 5436219409) (lf 5436219409)) (node (lf 837768498751226002) (lf 9298194935630231552044) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 48933972369429) (lf 125352782266468) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056419) (lf 8191246178216592326704) (lf 2056419) (lf 2056419))) (node (node (lf 1532059) (lf 1035930175722176519) (lf 1532059) (lf 1532059)) (node (lf 94905178124557991190806554) (lf 1080962875072053300) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1827035) (lf 124807187529760) (lf 1827035) (lf 1827035)) (node (lf 3293443) (lf 17181769832) (lf 3293443) (lf 3293443))) (node (node (lf 87650737709102135901454371) (lf 8926511188) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12027736546106405347334) (lf 1008918473160163404) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 62129454243913) (lf 15235530846) (lf 62129454243913) (lf 62129454243913)) (lf 3473717))) (node (node (node (lf 1384593) (lf 3375473) (lf 1384593) (lf 1384593)) (node (lf 8707709974640019669132) (lf 8043618180232095678508) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8191291231262545068174) (lf 131949449314388) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194343) (lf 1153022670414479392) (lf 16175194343) (lf 16175194343))) (node (node (lf 3422773267) (lf 94566456066055) (lf 3422773267) (lf 3422773267)) (node (lf 101716973625493) (lf 837768494790950964) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967005383) (lf 1022407284762116108) (lf 14967005383) (lf 14967005383)) (node (lf 1040503) (lf 1153029269094957112) (lf 1040503) (lf 1040503))) (node (node (lf 10805747853) (lf 927853682484691020) (lf 10805747853) (lf 10805747853)) (node (lf 16980091061) (lf 8265069188806141919290) (lf 16980091061) (lf 16980091061)) (node (lf 141302345441489) (lf 1022431475763118118) (lf 141302345441489) (lf 141302345441489)) (lf 3162383)) (node (node (lf 99517413531813) (lf 119855223881733) (lf 99517413531813) (lf 99517413531813)) (node (lf 7047159881) (lf 1026932873280389196) (lf 7047159881) (lf 7047159881)) (node (lf 132506789388457) (lf 140750105968652) (lf 132506789388457) (lf 132506789388457)) (lf 3522881)))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 1138821) (lf 1138821)) (node (lf 7046766629) (lf 1135032459349426276) (lf 7046766629) (lf 7046766629)) (node (lf 13893214411) (lf 8265123242996786741326) (lf 13893214411) (lf 13893214411)) (node (lf 1958125) (lf 1153025967741452302) (lf 1958125) (lf 1958125))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 3288703017) (lf 9298086849239174463532) (lf 3288703017) (lf 3288703017)) (node (lf 123709085573321) (lf 1035947769519194202) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057660081) (lf 7969876235535350530084) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1252013892092182534) (lf 1080962875541815348) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 11437512784544570687510) (lf 1008905279020630068) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 15101272217) (lf 15234875406) (lf 15101272217) (lf 15101272217)) (node (lf 208915598884972) (lf 140753059151976) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 12819062935) (lf 1080977169327194190) (lf 12819062935) (lf 12819062935)) (node (lf 97322144410151951708749891) (lf 9298140900131284402234) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 59930430971941) (lf 140752723574840) (lf 59930430971941) (lf 59930430971941)) (lf 3211553))) (node (node (node (lf 1155205) (lf 3539291) (lf 1155205) (lf 1155205)) (node (lf 3959775267) (lf 131949851967495) (lf 3959775267) (lf 3959775267)) (node (lf 12249124496039062568972) (lf 9298194954321929224270) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584194661) (lf 1153029266679037972) (lf 7584194661) (lf 7584194661))) (node (node (lf 1171595) (lf 837764097751072812) (lf 1171595) (lf 1171595)) (node (lf 3959857203) (lf 981879285223211052) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 1080987064327864416) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 101166881374256) (lf 811059) (lf 811059))) (node (node (lf 14563877013) (lf 102260219002885) (lf 14563877013) (lf 14563877013)) (node (lf 101716906541208) (lf 9298167918430513791028) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825498701915) (lf 1022431474689376278) (lf 69825498701915) (lf 69825498701915)) (node (lf 115457101795695841518534718) (lf 122059079008326) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6509830169) (lf 131948912214021) (lf 6509830169) (lf 6509830169)) (node (lf 125907840311491) (lf 1035930177333149754) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798886) (lf 140752723673156) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375405))) (node (node (node (lf 335889) (lf 3359079) (lf 335889) (lf 335889)) (node (lf 11068532859376786292772) (lf 810742496564248620) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232238784527) (lf 123153356161108) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906676909) (lf 7010591495007622332442) (lf 15906676909) (lf 15906676909))) (node (node (lf 14026940557) (lf 1035922481221517356) (lf 14026940557) (lf 14026940557)) (node (lf 29140480991253) (lf 1080958477025542188) (lf 29140480991253) (lf 29140480991253)) (node (lf 1531272257522515988) (lf 1080990362862747750) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1859763) (lf 855787295641944120) (lf 1859763) (lf 1859763))) (node (node (lf 14698373275) (lf 1080966172666970119) (lf 14698373275) (lf 14698373275)) (node (lf 9224227824150620029082) (lf 7600977394952135344186) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332690018385) (lf 1044959918857977888) (lf 53332690018385) (lf 53332690018385)) (lf 3383707)) (node (node (lf 8338730055520019054755) (lf 1008926172358901850) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15503777987) (lf 1135019264605585484) (lf 15503777987) (lf 15503777987)) (node (lf 62129454227529) (lf 140752387334238) (lf 62129454227529) (lf 62129454227529)) (lf 3424567))) (node (node (node (lf 1646761) (lf 3482023) (lf 1646761) (lf 1646761)) (node (lf 11879669903) (lf 8855274919476792344620) (lf 11879669903) (lf 11879669903)) (node (lf 8781650092016033906830) (lf 8456699988) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958119) (lf 1153025968949411872) (lf 1958119) (lf 1958119))) (node (node (lf 12013707411) (lf 837768495797583924) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 8043699249423435006004) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568621060294) (lf 1022421578413490188) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 66528440295481) (lf 1153035866164822072) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 87971266199692) (lf 1080976069681348684) (lf 87971266199692) (lf 87971266199692)) (node (lf 516155) (lf 927843785873408058) (lf 516155) (lf 516155)) (node (lf 1153045214564909264) (lf 124807187660848) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3326223)) (node (node (lf 8412526037914533249156) (lf 1035951068658057312) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012103) (lf 1035940072535146572) (lf 15638012103) (lf 15638012103)) (node (lf 1049465172316979368) (lf 1153035863212032012) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3490115)))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 126452897874022) (lf 11342766245) (lf 11342766245)) (node (lf 13893198019) (lf 981897976518230094) (lf 13893198019) (lf 13893198019)) (node (lf 1941675) (lf 1153035863346249742) (lf 1941675) (lf 1941675))) (node (node (lf 9887797105876965343236) (lf 3473789) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703057) (lf 1026915279752036396) (lf 7583703057) (lf 7583703057)) (node (lf 132505178595473) (lf 1135026961187274842) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419117745) (lf 118758262374436) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2214797335) (lf 98964099989511) (lf 2214797335) (lf 2214797335)) (node (lf 1515577) (lf 98964100251700) (lf 1515577) (lf 1515577)) (node (lf 12765696389844703002698) (lf 1022407285298987028) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 25502392428) (lf 1153035866567475262) (lf 25502392428) (lf 25502392428))) (node (node (lf 14966841499) (lf 1135020364721520718) (lf 14966841499) (lf 14966841499)) (node (lf 13624729795) (lf 8855446063959214129210) (lf 13624729795) (lf 13624729795)) (node (lf 13134568224772871192612) (lf 124807724630084) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3359011))) (node (node (node (lf 1105927) (lf 3318163) (lf 1105927) (lf 1105927)) (node (lf 11611234467) (lf 138546787581959) (lf 11611234467) (lf 11611234467)) (node (lf 114912724033677) (lf 1080977168723214414) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501029) (lf 6789194535126662774806) (lf 8389501029) (lf 8389501029))) (node (node (lf 1140973581) (lf 927836086473162759) (lf 1140973581) (lf 1140973581)) (node (lf 417827) (lf 1008900882987483180) (lf 417827) (lf 417827)) (node (lf 6107586627) (lf 8855473108646722584676) (lf 6107586627) (lf 6107586627)) (node (lf 2056437) (lf 936852088397889584) (lf 2056437) (lf 2056437))) (node (node (lf 7969822190145161576596) (lf 981886982408585274) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12416516248) (lf 1026919679140855860) (lf 12416516248) (lf 12416516248)) (node (lf 1576329145255452750) (lf 1022407285701640218) (lf 1576329145255452750) (lf 1576329145255452750)) (node (lf 17249042656) (lf 1153040265822011472) (lf 17249042656) (lf 17249042656))) (node (node (lf 1319057) (lf 8926462036) (lf 1319057) (lf 1319057)) (node (lf 1026930679425286276) (lf 1135009369001230394) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266394278) (lf 1022435876628267088) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522861))) (node (node (node (lf 1253511) (lf 3309929) (lf 1253511) (lf 1253511)) (node (lf 103915728511141) (lf 8486313016404165951532) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912858300615) (lf 1080989262411497556) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298240007367613317292) (lf 17181130778) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 7674638256168252850316) (lf 94566053412869) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11363446580124630417428) (lf 7527109350565335220276) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14564352199) (lf 1135039055815180400) (lf 14564352199) (lf 14564352199)) (node (lf 16980549813) (lf 1044938479991849016) (lf 16980549813) (lf 16980549813))) (node (node (lf 14698373275) (lf 1135009369000722437) (lf 14698373275) (lf 14698373275)) (node (lf 103916399665325) (lf 8412634134196832010298) (lf 103916399665325) (lf 103916399665325)) (node (lf 1585320401457315920) (lf 1022418281489170468) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260681)) (node (node (lf 55528894275619) (lf 1080983764853276677) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436416071) (lf 981896877006602316) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642313) (lf 6789068428839538032652) (lf 66528037642313) (lf 66528037642313)) (lf 3473723))) (node (node (node (lf 2885787659) (lf 3424627) (lf 2885787659) (lf 2885787659)) (node (lf 16040583345) (lf 918828887621337132) (lf 16040583345) (lf 16040583345)) (node (lf 44535523155985) (lf 8855446081551400173658) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129454063665) (lf 1153035864554209312) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14161207443) (lf 927840488210939956) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 918833288083767348) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568620961942) (lf 1044959917515800588) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 1693419988264353848) (lf 1153043562746331192) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 103364831641740) (lf 112159246712908) (lf 103364831641740) (lf 103364831641740)) (node (lf 1564859) (lf 1008908577555513402) (lf 1564859) (lf 1564859)) (node (lf 9445746397715736690848) (lf 140752723509296) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3293461)) (node (node (lf 10847144904496058220550) (lf 1135030259721961479) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14564335817) (lf 9298239989218691383372) (lf 14564335817) (lf 14564335817)) (node (lf 893027) (lf 1153003977508569102) (lf 893027) (lf 893027)) (lf 3227975)))) (node (node (node (node (lf 1597587) (lf 3227993) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 126452293746693) (lf 12416524453) (lf 12416524453)) (node (lf 14698504331) (lf 9298167932724164952142) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 1153043559927758862) (lf 1958059) (lf 1958059))) (node (node (lf 13758734477) (lf 3383707) (lf 13758734477) (lf 13758734477)) (node (lf 16174686381) (lf 1135001672419541036) (lf 16174686381) (lf 16174686381)) (node (lf 132506252353737) (lf 8855464099248444571744) (lf 132506252353737) (lf 132506252353737)) (node (lf 9445818464107209818288) (lf 8560081975002093977638) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 5972893717) (lf 98964973010996) (lf 5972893717) (lf 5972893717)) (node (lf 991289) (lf 8412697181293080428596) (lf 991289) (lf 991289)) (node (lf 104576584825607806998102042) (lf 1044959918052671508) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 9445872513900345131196) (lf 1153035866970128452) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14966841487) (lf 113258154016775) (lf 14966841487) (lf 14966841487)) (node (lf 55531042021443) (lf 8486529196882861523002) (lf 55531042021443) (lf 55531042021443)) (node (lf 8707908163813707907236) (lf 2056380) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227941))) (node (node (node (lf 581639) (lf 3490145) (lf 581639) (lf 581639)) (node (lf 1532075) (lf 8456699911) (lf 1532075) (lf 1532075)) (node (lf 8707800064226900869260) (lf 1008926169741606996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389500973) (lf 12617695254) (lf 8389500973) (lf 8389500973))) (node (node (lf 3288473613) (lf 94563637493767) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 9298185928430976794668) (lf 12148170915) (lf 12148170915)) (node (lf 1728659) (lf 1080989262948466788) (lf 1728659) (lf 1728659)) (node (lf 2056439) (lf 104465416306736) (lf 2056439) (lf 2056439))) (node (node (lf 1270046982567772170) (lf 1026922978548154426) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 11585104751532957909034) (lf 9298194940028278063156) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101321423) (lf 1044959918455324698) (lf 15101321423) (lf 15101321423)) (node (lf 3162371) (lf 1153049061915164752) (lf 3162371) (lf 3162371))) (node (node (lf 15100813465) (lf 138547391594580) (lf 15100813465) (lf 15100813465)) (node (lf 56630151028807) (lf 8043708269816829296716) (lf 56630151028807) (lf 56630151028807)) (node (lf 1908841) (lf 140752723771472) (lf 1908841) (lf 1908841)) (lf 3309873))) (node (node (node (lf 1253509) (lf 3457387) (lf 1253509) (lf 1253509)) (node (lf 6936768500368374268044) (lf 810742499382820908) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858267791) (lf 1080990361923141716) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584211023) (lf 96767761055776) (lf 7584211023) (lf 7584211023))) (node (node (lf 3422724115) (lf 1135001672419213317) (lf 3422724115) (lf 3422724115)) (node (lf 103915996995733) (lf 8264979113515059462196) (lf 103915996995733) (lf 103915996995733)) (node (lf 14967054487) (lf 1022395190134030348) (lf 14967054487) (lf 14967054487)) (node (lf 8523817079) (lf 8191210153817619808312) (lf 8523817079) (lf 8523817079))) (node (node (lf 12684894363) (lf 102263037575173) (lf 12684894363) (lf 12684894363)) (node (lf 139100906021037) (lf 9298077849736501100602) (lf 139100906021037) (lf 139100906021037)) (node (lf 123710025179345) (lf 1044959919126413348) (lf 123710025179345) (lf 123710025179345)) (lf 3195149)) (node (node (lf 88255274378863047984037892) (lf 119855828107354) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5973286981) (lf 9298167931624653324364) (lf 5973286981) (lf 5973286981)) (node (lf 108807751488355205353373736) (lf 7674638245168773726220) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3375425))) (node (node (node (lf 9597722763) (lf 3375481) (lf 9597722763) (lf 9597722763)) (node (lf 12819161231) (lf 9298077842039919706156) (lf 12819161231) (lf 12819161231)) (node (lf 62128917192781) (lf 8486529214475047567450) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488242360368) (lf 1153049058693939232) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 46732801155093) (lf 98965106884660) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228325415) (lf 8043708256622689763380) (lf 4228325415) (lf 4228325415)) (node (lf 53332287332377) (lf 1022405085873045518) (lf 53332287332377) (lf 53332287332377)) (node (lf 1040507) (lf 13289095238) (lf 1040507) (lf 1040507))) (node (node (lf 14966595739) (lf 112158642372615) (lf 14966595739) (lf 14966595739)) (node (lf 3825606689) (lf 102262635135034) (lf 3825606689) (lf 3825606689)) (node (lf 811075) (lf 1022421581366280248) (lf 811075) (lf 811075)) (lf 3277079)) (node (node (lf 1035920284480454790) (lf 123154363039840) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663051) (lf 1135019264740130892) (lf 1663051) (lf 1663051)) (node (lf 909411) (lf 6789140487533087719438) (lf 909411) (lf 909411)) (lf 3457357))))) (node (node (node (node (node (lf 155659) (lf 3244369) (lf 155659) (lf 155659)) (node (lf 7046766631) (lf 125353252028516) (lf 7046766631) (lf 7046766631)) (node (lf 5302214667) (lf 113257751412814) (lf 5302214667) (lf 5302214667)) (node (lf 1007659) (lf 1153022669206519822) (lf 1007659) (lf 1007659))) (node (node (lf 13624270987) (lf 3539321) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176731336846) (lf 8412643133699505373228) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 101553901350691461298454544) (lf 8855473103149164445786) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507057856721) (lf 12617809956) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12147957909) (lf 1026919680013271092) (lf 12147957909) (lf 12147957909)) (node (lf 7986470951) (lf 9298086853637220974644) (lf 7986470951) (lf 7986470951)) (node (lf 12691900403601361141784) (lf 124807187382286) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 2056379) (lf 15570796648) (lf 2056379) (lf 2056379))) (node (node (lf 14966595727) (lf 1008919575289135182) (lf 14966595727) (lf 14966595727)) (node (lf 175925618933792) (lf 8486484160886587736122) (lf 175925618933792) (lf 175925618933792)) (node (lf 1859747) (lf 12349038648) (lf 1859747) (lf 1859747)) (lf 3244315))) (node (node (node (lf 172037) (lf 3440987) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 1135039056419192944) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531386436) (lf 1026933973194670158) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1663147) (lf 1153022669609173012) (lf 1663147) (lf 1663147))) (node (node (lf 1216014781417381894) (lf 3539327) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 1080961228892078224) (lf 8855419034664868462636) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8855446076609906966672) (lf 1035951068054077536) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 974931) (lf 1153035864956862502) (lf 974931) (lf 974931))) (node (node (lf 10805780631) (lf 927843783054671877) (lf 10805780631) (lf 10805780631)) (node (lf 66524279119897) (lf 981883683269722164) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956382669815962) (lf 1022408384944848918) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 14093884496544902529086) (lf 114362497499206) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 999903581619536014) (lf 125353251864660) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 97926681079912863791333380) (lf 8855473085556978401338) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65427989127239) (lf 140750239850558) (lf 65427989127239) (lf 65427989127239)) (lf 3227943))) (node (node (node (lf 139271) (lf 3457381) (lf 139271) (lf 139271)) (node (lf 26941055131661) (lf 138547525828732) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232238784583) (lf 119855223881812) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175177901) (lf 1153035863883120662) (lf 16175177901) (lf 16175177901))) (node (node (lf 9731956877) (lf 981879285827190828) (lf 9731956877) (lf 9731956877)) (node (lf 1482805) (lf 1035922480751755308) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 1135032458879664228) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056403) (lf 8191291214212866113584) (lf 2056403) (lf 2056403))) (node (node (lf 1794203) (lf 1035930177937129530) (lf 1794203) (lf 1794203)) (node (lf 105016045559979) (lf 1135006070466347060) (lf 105016045559979) (lf 105016045559979)) (node (lf 14967070927) (lf 1022431475360464928) (lf 14967070927) (lf 14967070927)) (node (lf 3416479) (lf 1153049062854688862) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 8456404999) (lf 11208532131) (lf 11208532131)) (node (lf 13893181639) (lf 1026932871938080844) (lf 13893181639) (lf 13893181639)) (node (lf 62129454243881) (lf 15571116136) (lf 62129454243881) (lf 62129454243881)) (lf 3522869))) (node (node (node (lf 1646737) (lf 3408241) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488437388) (lf 8264979109117012951084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781587041621250719886) (lf 1135039055815114836) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175194319) (lf 12617777184) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570256915) (lf 94567060717612) (lf 5570256915) (lf 5570256915)) (node (lf 134702591025301) (lf 9297996781644673400884) (lf 134702591025301) (lf 134702591025301)) (node (lf 16577716423) (lf 1022408384273760268) (lf 16577716423) (lf 16577716423)) (node (lf 974951) (lf 1153030368606601272) (lf 974951) (lf 974951))) (node (node (lf 12684894357) (lf 112159246417996) (lf 12684894357) (lf 12684894357)) (node (lf 16980091053) (lf 8412643141396086767674) (lf 16980091053) (lf 16980091053)) (node (lf 123709622460577) (lf 15235072038) (lf 123709622460577) (lf 123709622460577)) (lf 3211535)) (node (node (lf 125906229502117) (lf 119855693938778) (lf 125906229502117) (lf 125906229502117)) (node (lf 13490512069) (lf 9298185946023162839116) (lf 13490512069) (lf 13490512069)) (node (lf 1080992019110461640) (lf 104463000387596) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 125353386295396) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 8412697195586731589710) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 108861181181966) (lf 1941731) (lf 1941731))) (node (node (lf 42334217674763) (lf 3391869) (lf 42334217674763) (lf 42334217674763)) (node (lf 3288702993) (lf 927836089694666796) (lf 3288702993) (lf 3288702993)) (node (lf 132505178595529) (lf 1080983765390327898) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419314385) (lf 107763145932836) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1253527) (lf 1080962875676033076) (lf 1253527) (lf 1253527)) (node (lf 11437512781245633052694) (lf 1026919677798547508) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 123159866572952) (lf 1044959917650018318) (lf 123159866572952) (lf 123159866572952)) (node (lf 25502392442) (lf 1153029269497610302) (lf 25502392442) (lf 25502392442))) (node (node (lf 14966546583) (lf 113258624122958) (lf 14966546583) (lf 14966546583)) (node (lf 13356277955) (lf 981886981804605498) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 140749837393976) (lf 57731139018789) (lf 57731139018789)) (lf 3244321))) (node (node (node (lf 1220741) (lf 3162463) (lf 1220741) (lf 1220741)) (node (lf 3959775243) (lf 131950456062064) (lf 3959775243) (lf 3959775243)) (node (lf 114912724082885) (lf 1035941172449427534) (lf 114912724082885) (lf 114912724082885)) (node (lf 8389533805) (lf 17181081620) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892706443) (lf 918828890909671468) (lf 13892706443) (lf 13892706443)) (node (lf 3557187619) (lf 8412724198492798189612) (lf 3557187619) (lf 3557187619)) (node (lf 6107603027) (lf 1135030259722158176) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 8560118009296671146032) (lf 679987) (lf 679987))) (node (node (lf 12416458905) (lf 102263507550266) (lf 12416458905) (lf 12416458905)) (node (lf 12416614568) (lf 1008905281033994292) (lf 12416614568) (lf 12416614568)) (node (lf 69825498701903) (lf 1022435872735952918) (lf 69825498701903) (lf 69825498701903)) (node (lf 141304224686305) (lf 17181491270) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 6509830161) (lf 131950321729620) (lf 6509830161) (lf 6509830161)) (node (lf 125907840344261) (lf 1080966173204283450) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563297027211302) (lf 1022435875957178438) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391789))) (node (node (node (lf 598033) (lf 3424615) (lf 598033) (lf 598033)) (node (lf 11068532859376786292748) (lf 8043591158634331406380) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232104501263) (lf 1135030259721961556) (lf 52232104501263) (lf 52232104501263)) (node (lf 16980484301) (lf 1153022670011826202) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879587985) (lf 1080958476085460997) (lf 11879587985) (lf 11879587985)) (node (lf 31339638464533) (lf 1135001672419835948) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531270608053633044) (lf 1135033558257041510) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1728691) (lf 882808893406216248) (lf 1728691) (lf 1728691))) (node (node (lf 12550627475) (lf 1080966174210916410) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150619963546) (lf 918836584202731578) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332690018337) (lf 140752723378208) (lf 53332690018337) (lf 53332690018337)) (lf 3178761)) (node (node (lf 1351717) (lf 1026940570734198874) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 112158642438220) (lf 15503843527) (lf 15503843527)) (node (lf 62129454227497) (lf 140754334498910) (lf 62129454227497) (lf 62129454227497)) (lf 3359035))) (node (node (node (lf 7379454317793767374980) (lf 3539313) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12819243175) (lf 837764096744439852) (lf 12819243175) (lf 12819243175)) (node (lf 1712209) (lf 138546921832532) (lf 1712209) (lf 1712209)) (node (lf 1958095) (lf 8191246169420499304480) (lf 1958095) (lf 1958095))) (node (node (lf 14161191059) (lf 918833285130780677) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 8265060178308352278580) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 999917878626533526) (lf 1022425976460066828) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 66527500640313) (lf 118759604551736) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 103364831690900) (lf 1080976068271767559) (lf 103364831690900) (lf 103364831690900)) (node (lf 8523341883) (lf 9298086856935755857978) (lf 8523341883) (lf 8523341883)) (node (lf 1013431976446263456) (lf 1022431476434206768) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3178773)) (node (node (lf 8412526040113556504708) (lf 123154228772960) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027399365) (lf 9298194953222417596492) (lf 14027399365) (lf 14027399365)) (node (lf 1080992019110232232) (lf 17181016076) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3539285) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 1135033558256893957) (lf 11879653543) (lf 11879653543)) (node (lf 14698537163) (lf 9298140911126400680014) (lf 14698537163) (lf 14698537163)) (node (lf 1958115) (lf 1153040261392826382) (lf 1958115) (lf 1958115))) (node (node (lf 11610988683) (lf 3506557) (lf 11610988683) (lf 11610988683)) (node (lf 11216124826914660876304) (lf 1035922479140995116) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085556937) (lf 119855224127578) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445818464107210014928) (lf 17181212708) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 5972893719) (lf 98965107179572) (lf 5972893719) (lf 5972893719)) (node (lf 466997) (lf 1135006070466052148) (lf 466997) (lf 466997)) (node (lf 12765696389844703002650) (lf 124807187431444) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304224719037) (lf 122058542137406) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12819030159) (lf 1135020364117164039) (lf 12819030159) (lf 12819030159)) (node (lf 8338874188302428700867) (lf 1008908579166224442) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474179749) (lf 124808529936464) (lf 128108474179749) (lf 128108474179749)) (lf 3457315))) (node (node (node (lf 122887) (lf 3342687) (lf 122887) (lf 122887)) (node (lf 12550774955) (lf 138547525812344) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323533) (lf 1135020364117508174) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 7674674279463350894614) (lf 7315693645) (lf 7315693645))) (node (node (lf 2214731791) (lf 927836090298646572) (lf 2214731791) (lf 2214731791)) (node (lf 3959840803) (lf 8486529189186280128556) (lf 3959840803) (lf 3959840803)) (node (lf 6107586579) (lf 1035953266674679908) (lf 6107586579) (lf 6107586579)) (node (lf 2007267) (lf 12617908272) (lf 2007267) (lf 2007267))) (node (node (lf 1269787) (lf 1008908577555300357) (lf 1269787) (lf 1269787)) (node (lf 101716906541208) (lf 1026919679543509044) (lf 101716906541208) (lf 101716906541208)) (node (lf 15101321435) (lf 1022418280818081818) (lf 15101321435) (lf 15101321435)) (node (lf 141304157569248) (lf 122059750096976) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 1843361) (lf 8053751815) (lf 1843361) (lf 1843361)) (node (lf 1026932878448541828) (lf 102263038083130) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8781695141208057757862) (lf 15235416144) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3211569))) (node (node (node (lf 1384583) (lf 3342697) (lf 1384583) (lf 1384583)) (node (lf 97318390243469) (lf 8855247897879028072492) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609573945547) (lf 125352379449428) (lf 122609573945547) (lf 122609573945547)) (node (lf 1957999) (lf 1153049058291286042) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 94566926450732) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 7600896326860307644468) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14564352151) (lf 131949852033136) (lf 14564352151) (lf 14564352151)) (node (lf 16443547829) (lf 140750106329144) (lf 16443547829) (lf 16443547829))) (node (node (lf 120409073868947) (lf 1135009369605242938) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107381) (lf 8486421110491804434490) (lf 12685107381) (lf 12685107381)) (node (lf 1585320401457315872) (lf 124807187562532) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3293449)) (node (node (lf 55528894308389) (lf 1080983764853276679) (lf 55528894308389) (lf 55528894308389)) (node (lf 5973286983) (lf 9298140910026889052236) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642281) (lf 6493974566855176880140) (lf 66528037642281) (lf 66528037642281)) (lf 3506491))) (node (node (node (lf 1812062219) (lf 3473779) (lf 1812062219) (lf 1812062219)) (node (lf 16040468623) (lf 8412634126500250615852) (lf 16040468623) (lf 16040468623)) (node (lf 53331750412361) (lf 1008926171352268890) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488510992464) (lf 1153040262600785952) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7748434236364146507923) (lf 927840484519739399) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857884217955877012) (lf 9298077846437966217268) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568218308758) (lf 140754333827084) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 13872496543862660726840) (lf 12752224318) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10805797015) (lf 1135019265209892940) (lf 10805797015) (lf 10805797015)) (node (lf 4228325425) (lf 1026922976333430842) (lf 4228325425) (lf 4228325425)) (node (lf 1153045214162190496) (lf 103366441852984) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3162391)) (node (node (lf 11342766243) (lf 1135030260460388448) (lf 11342766243) (lf 11342766243)) (node (lf 15638077641) (lf 1080976069211586636) (lf 15638077641) (lf 15638077641)) (node (lf 1007725) (lf 6789122473134578204686) (lf 1007725) (lf 1007725)) (lf 3342663)))) (node (node (node (node (lf 1597603) (lf 3277145) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 126452293746695) (lf 15637749925) (lf 15637749925)) (node (lf 8043708269824413548682) (lf 1008919574685155406) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859787) (lf 6789122476433113088020) (lf 1859787) (lf 1859787))) (node (node (lf 7527046280383705464964) (lf 3408255) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686377) (lf 94566456393772) (lf 16174686377) (lf 16174686377)) (node (lf 132506252353681) (lf 1026943868396666976) (lf 132506252353681) (lf 132506252353681)) (node (lf 9445818464106941382832) (lf 8560118003799113007142) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3825475609) (lf 98964502642695) (lf 3825475609) (lf 3825475609)) (node (lf 3825639465) (lf 8486484157588052852788) (lf 3825639465) (lf 3825639465)) (node (lf 1126021967331868874) (lf 140752723279892) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 1153060609606975676) (lf 1153040265016705092) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 855771900466610318) (lf 113258758389838) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 46734412161093) (lf 8855464078357723643962) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003056068993060733092) (lf 127558584074344) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260709))) (node (node (node (lf 1171591) (lf 3514795) (lf 1171591) (lf 1171591)) (node (lf 1400971) (lf 9060728952) (lf 1400971) (lf 1400971)) (node (lf 1062963875027697804) (lf 1026940568519524436) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7315497005) (lf 104463671476246) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957261) (lf 94567060373548) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 1026915281496997932) (lf 12148170899) (lf 12148170899)) (node (lf 14698569923) (lf 9298240002412830916708) (lf 14698569923) (lf 14698569923)) (node (lf 2023651) (lf 1153025970023153712) (lf 2023651) (lf 2023651))) (node (node (lf 1270064574753816586) (lf 1026922978682372154) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 11585104751532957909018) (lf 1035926878798266420) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1843423) (lf 1022413883174158368) (lf 1843423) (lf 1843423)) (node (lf 3195139) (lf 17181638744) (lf 3195139) (lf 3195139))) (node (node (lf 2617548835) (lf 138546787287047) (lf 2617548835) (lf 2617548835)) (node (lf 12027628456416746422278) (lf 927853681478058060) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 62129454243941) (lf 15235481688) (lf 62129454243941) (lf 62129454243941)) (lf 3375413))) (node (node (node (lf 1384581) (lf 3506539) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486564) (lf 7527109346167288709164) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609573945487) (lf 126451891093588) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523735143) (lf 1153018272367902752) (lf 8523735143) (lf 8523735143))) (node (node (lf 5570207763) (lf 1135001673023848492) (lf 5570207763) (lf 5570207763)) (node (lf 103916265447589) (lf 8412553066105004310580) (lf 103916265447589) (lf 103916265447589)) (node (lf 16577667271) (lf 1022398488668962828) (lf 16577667271) (lf 16577667271)) (node (lf 8121147495) (lf 1153025970560024632) (lf 8121147495) (lf 8121147495))) (node (node (lf 10403094669) (lf 102263507894330) (lf 10403094669) (lf 10403094669)) (node (lf 16980091067) (lf 918836587021303866) (lf 16980091067) (lf 16980091067)) (node (lf 141302345490649) (lf 140752723410980) (lf 141302345490649) (lf 141302345490649)) (lf 3244301)) (node (node (lf 88255274414891845003001860) (lf 1135026961187028997) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7047028805) (lf 1008918475173527628) (lf 7047028805) (lf 7047028805)) (node (lf 132506789404901) (lf 1153018271025725452) (lf 132506789404901) (lf 132506789404901)) (lf 3408193))) (node (node (node (lf 10403029131) (lf 3408249) (lf 10403029131) (lf 10403029131)) (node (lf 855780697633505422) (lf 918828890439909420) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53331750395921) (lf 8855464095949909688410) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577312604388730732592) (lf 1153018272636338212) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10182836929063844724740) (lf 981883680853491717) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7986470969) (lf 8265069185507607035956) (lf 7986470969) (lf 7986470969)) (node (lf 66526426865737) (lf 1022407284896333838) (lf 66526426865737) (lf 66526426865737)) (node (lf 1007707) (lf 13960183888) (lf 1007707) (lf 1007707))) (node (node (lf 10805764239) (lf 112159246762060) (lf 10805764239) (lf 10805764239)) (node (lf 175926021652528) (lf 1135009369000935482) (lf 175926021652528) (lf 175926021652528)) (node (lf 811043) (lf 1022431476971077688) (lf 811043) (lf 811043)) (lf 3293463)) (node (node (lf 1384489) (lf 1035953267547095140) (lf 1384489) (lf 1384489)) (node (lf 5302231115) (lf 981897974504915022) (lf 5302231115) (lf 5302231115)) (node (lf 909387) (lf 1153012773601722382) (lf 909387) (lf 909387)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p33134 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ea23a4c74910793f1e7e3837520521cd41af86270c261c1c1a586bb0e453f1e383823d028a3f1c814837506a60d3c36686290e321cd2814c375169202248144fc7969202247e3902b86ea40a61b88f1a9f8f19a439c4f618e0e0dd41a94089847a02245a444f58e0e05547ff40898e0e0dd40448fc689df07dc14444db89ea1b042774089922e244c16082c309b602248138b230a622c1226dc70709b63d8458244db828a1b3c16182c106ea14a438389171226149c591852d165640a401083cb09b602c40d2856708c940a62948375122e02bc160866f1fbe11b41448217079e07f2813c419082a0082385c6fd0e163f64812c6fd0dc6197c39345af8af616ba811c5830cd60f3c37485baa04318ec38a4089883610742948707122e244c04480210982148280fc219042a166a80ec5150d56182a80dc74d10b2182a415c7491055406631d90178a621bf4385888d0e9a208c44d8f8e82af224441240898112055c80ac41b0041404e209840f00414046392900f894e2092806c89b1ff9402e1618020a0130a4433c50078b7e16b2802c6a70e49400e2c2858700414006327870d168d3ffe25c85450a4d3ff637287249ff722547fcc86d0ff93fde32787209feb19e47f9c88f1122219a7f8cf5310c93fbe3298fb29fdb1c4c44d4feb8cb63fa637e87269fcf0a4433d4fe58e0e0dd411e8fc69fc7160436986490b353f863838fc69fbf02c411e837505093f762c0864d1f653d862948531164605547b04fdb813a09827eccfc311353f5e3378b04909f220c42743318662182a7eac09d04c93f4e3178fd18df61c2a7e7c53916551c9637e87248e271d343894fcd9eb22c527e5c4af16293f26411889d0ff13f1e0a283529f8b208c7e1c89d11193f0607481089f7f218c3aa4fbd8066020c219809e85f300c410a81c703d90bbe17786bb05f103be3b8888b0f1903b607780ed0da13eee15d834a89b71b0c36784ec89a7134c26d86d09f7300bc095806e9f6f071c0f54fb5842e085412f4fb38e0e08dc3144faf84663eba7d8c2330ca6139e208862889cb139c27286d09f5f19b41414e7d9cfa19d473a4fad84b20a9a3cdc88b0f35003e021800e9f57085402181c703f9003e0fe800f00dd1fce44487f2892f125c0374713911a1c4a7d4c5191f4f17e43894fa58e061924369871c9f473e84389888d0e9a1f3c438833d0c0a1ac27d0c5f50bf61ac419e8f9f90ea220c3e9485f8ffe182c3a4885e82a719bc236415182a2054c0104f9d913a1f3a7cdc6fd05661b941a28f7d0e4d3e567c48554894f1d1c44f44a18942019c2534f7588e20ffc2154f499e92149a7b1c3cb00413d3e2bc86391ee91f4666687d1111a1d34411889b18ba3d3c37e8f91190e12bc7c78f951ec630a27c8c7051f211f463e88ccb199a1bf438747d18fa23e662a58f978e0619441b387390e413e4e41184af07461d3440684ca996b068c13981a08fa32b0465a8ccb0fa23d9c6434f4f8a523d3a7b3c1470e063d9a7c8c1471ecf1514508c4b90a411f9637287288b3316042cc47d1999a2b0465a8ccb0a5a1f9438187d1174e0514508836b1def0d341a786bb0c2a1c8a508cccd196a332c29687e506ea3bda3e8cccd158232d46658a11113e1d1c3e886fd04563d9c1b58f8d85660cf27c5c77b10f61da27b3cccd06de152c39c8f1894232b0429687e50e061bf47828f9110561d243eb8f67174e28440a28f7786ea0d327b3c22b06de3e326e7c1cf051609323f2c6fd06be0d945d38b3904560dbc156833d0fa21f5c3a38749113e20ac394872b0d4e1f9265ac63d199a32d43a6888d0dfa1c3265acccd1046226c65a8f931e9e373a7b1cf931f163ddc6434f4f8a5a14bc6438f631851373e6668f930a961bf47a78c290cc61cac392836b0d4e3e5439b836f1b9e2e9c5088f669e9f1b947a74f95826e051c28b8c869e9f3e4c7a78c871ec71c140a38f629e9f1bf439285ff1e9d3e4e2948545190e3e467c7854918513e3e37e8663080a1c9435385149f1b1bf419e83410d5204dc39485290a5a14bc6438c291eef1c147b14cb58f9e333437e8cb506be0d945d38b3904560dbc7bb4cb5999a1c0c44d88591f1a321c0a38cb50e461ae47c885290a4132d67c78beb0c7e1c0c37e86130c2a19242918f4d196a151c5d38579185208ac33183ff0c153e4638186fd0d72149466484170dba30a433187249f1f1c0c32784110e461ae42924f8d9136208c6668f8b8dfa14b46648c5d0dba12bc39287e58bfe14523a5c74b0fc93e267a988389f0f19443914f858e0a12e42a184170a3d3e0e38284b90a86105c2934f818dfa3e027bcc6fd1ef21d344468f6f0fa21d1c44f8f818e563dfe2f9870c9efb227c7bdc8910fa13de637e87cf11360cfc35487289eef0ab419e4f7583b216527b9c3a31df53dc623885549edf0d042fd870c9edb0fcc2f74f6b8dfa208c412874d0e8e223444f870b0be61c927b4c237069d3d9e11e83529ecb13ec37a4f63882e3d8625c85269ebf182c7aec89f0663224442d432f866201a41974f5b86461bd27acc6ff1eaf12bc28a4f558fba3d4e44e889a9ea318f43884f4f8a2a12bc62e4a118dca0b0450887290e4a0dac32b8663185208f40588289050a085c0fe4f4d8a4a1b3c1a84f4b8a4a3d2625f84c1004117a60318069054d179e2f3806d0bd1) (ReplayFast.packedGroup 6 0x21d27cfcf9f0d6141de1398da4a0eb08046b4507384da09cc1a950718cce124434b506f8cca16d2836ce850b1e3b92835cf9d0fb941a67e48426a0cf0d6c1324e8b8b1e3a2a832c86d108d418e2a08574814f00dc05345ab8cbe16aa3a9c87b0ea60142830c4871eaf3d5c028505f908a220c449505d89b213840d3505990321dde4448776819f04bc0674873912221cc35847558eaa01427b4c1b11ed21dea806c81b0ee3222c3b8500b80a2024c3ae8750a00303640864fed893e01ba7ebc03f00860a0a7e7c30d11421f3644187cc9f7f220c43ac8750d611f0644887c09f4f1e2c3b2c8890ec93e360d8881d903a3da643d878e900b20143aec88b0eb9033e067806e93a300e43bc810c939f27444e7806e8f3701440ee879b0ea11d563aa810110c61dca7aec0511f7e207a7abc75310f6201a74cc03f05111e7643d879c91370a84037485d9eaa0dfa42dc22b0681216614e86690509214e7d38f588e4f0514308c35b1ed112ce16182c12025129e3ec87e710590be638083730fc9023e0478ae5011302245a4408f8c5612cc5a386430c9e19445a08af514b20be459184a70bfe0ffc582808f0a5214e45958b4908fa403444e88651fcd129e2598b470ca229641158649166a15e43218b410e0218ac04785291692196c3058f5d1ff9023e2598b470c9e2bd43248b35162a0e8c17c8b2309662d1c3278649011e184c30889130a3e12fc1db8f2085f312cc5a3865114b208ac3278af50c862d04380862b08020be42948b490cb63ff4253885a85f312cc5a386431682192459a87270b7e2cec2de864f011e183c30689130dd22d242da85b305f20f3c1e683c9160a0ecc2988f230b1e3a62393c4b3168e193c57a84010ca229641158649166a15e43218b410e0218ac309860d1692196c3058859113a219433b846f08e640cc58247118fce1f62259c4b314b21c045a48711111a227444d86471682196c37283710e4d2146436885089671c043158713096520ee38083731f1912ce5a4837304561f3c3808f8c811f1854309860d16921bf40448ae5011e2c8c2598b410d121914345864315ea2d1c80c8711160a223444e889b0dca02c423482850a520dac39444b396921bf4315883b1136227444684b31076226c44e888d1eae2cd42bc88a310da21745a4865b011e2c8c0448ae50dfa18ac200860b0456296432888529eaf2d240448ae50c92214e3888b4690772d24412c3711047196c3fec6fd0dca1c9a27ec56509b512ce8008af4811f023c3218b410c92193c38c8b3515ea2c541d186130c22244c77d83b7077212fc1f7851f1dfe11f42398fce811f184c3088b47011e29643238731097214dc28f44b191361f3c0e9c6fd0e4e1aa419e408f96920224572822b0e22224c4418811112a21b43fe88470c5624544888b15104617fc2fe865b0cbe198c5a086450c822bd459a83a3084e16442ca842d017e0f8c10681d3011e176c429885510f620d440387570e8a121c02884fd099612c4259800a9047223444e87cf1692022457286fd0c26184441186a9068604dc7ff482391362d240448ae50dfa0dbc393474d9f3a22323a3c70106da3e32388c7010c561c42395c06d054d1056448883a811310544128747113e208c3a6888d20ae2d1c04483711f0110567ab84150e56198c2a48b04882b10543159057168e1bf47f64fcd8dc6197c3924415a0ae2d1c11e87071f9a10542c085830d9a2cd459d83530c6a0dac38544158dfa3f3482c8b2301121c1c11e8fd70a2a1a9c82b8b47122e244c387888d0e9a226c7c7872b0e522c1432b836b0c520d4c20a84190582402a82cd057168e08f437e870720b21cac44d874d111a1c3a82dc61f0d96149282cc6570cc618a420b8b049f9b08f40448707122e244c0a4814d02962c8c8018fcd1faf0ff42028fd70c51415e1af9055828a414e11e90518e0e0dd41a7504f8bd241361108336a0970e8c2164fcf9f9e2c12824c48b08cd4076206843890b7209442d901ca08f190c39c478391121e0a822c79120873efc0284f4b8e0e189c12082431e951cae37e872aa0831d343d6503f8c8a1a5a81ec65b0e4940a642e860a9eaf3d5c814503b8cd20a0281cc88d1fa1405638386cf05820b0c80a85269eaf3d5c59183751f8f1c1c0a685230a42189c36783529f0f1d1c4474f7f88e619ea7abcb491efe04dc37f8fc701121c1c7ab823706b60d441a786bb05820b0c1b587e51f0e245c4898b471eee2bd404e90130e66191c24c843e9eef1bfc31d8fec9eaf2d2437f8fc7011229647bb8af5080218fc7ab8b470e2222343a688231f993d5e20086ff01121cbc5a0865b162a1cac8078f569eef1bfc7bf81371692296481c8f770c9e1914399503981121c1c2c085830c421b3459a8b3b06a218e4371865f06be1c947f68b469eef29645a48f7f026e1bfc81c8f77168e18f47f6872a9eef1c1c1af87230d763dda81cc7070cae198c582840d206f08f4314503588023d62819c0b108d140c611e835b200b194c04e82629f9722744114f7f81123f2c5a3883d0dfe2d2480288230e9a22347bf872aa00b1bfc28c85170bfe40127e5c6ff1f8e02243978b491682196c395889f0e8e20947e585168e5702241b8872aa05f1bf4395502d8cc61caa77bc7071ded3ea644788910fbd20f637d889b113e1d343a3888d104a)) (q (ReplayFast.packedGroup 6 0x1b42886c23d06a10b2e40888351f7e133416586f49eaf0f8c10984859eae1212885c32305a5442641588a50e51441e7c38fd09def0d7c77b5105846e3eea881c1e104bd44062578f6aa1ff104428f50fd879e118a87dc393076143e6329809d087d43ce7e88fd90e493dae4298f6b0a2a227c87950f78fce201a87acf530a2a43ce2ff8724a1e341942c850ef9056145a876c14d06a143ae2de84f90de143a63a887eb0bb1439e7ec8fd0a1cb19b42d950e39fa21d3419f50e18746132c2138ff9102539c673a8e71089237ea718c4c91c61437e1d290dd8fe2014286dc6490da61c6a86cc47107463c7286bc80910f90ebe32583af0b314356439889ea1a708f414450b58c9242d27a4c3a31e9143467c3887ea19f04cc28745eb844a17aa866c5c10de5432e11b8350a1930d5c1a850c7847a0d2a862d0bb0a31430e156833ea1831704444c63711113d267a49034a17f12242b950bd913e055c81a50bb9f8a3f4285cc3a31e41214e0ab8f8710a542d63698598a0e7184c38d50298b2240062658fd5902a21227d6c4170a3d3e8e27d85549f43193c38d4f9b880214527c7c21b03e13dbe11185ea9e9b101428a4f4989962044413489d89f61bc2448c537111712e428f488987461642441c2230bdd119630d846491033bd43778f4090f720ac28a4879807a42d243bc6fb1f45214e37d885290e31c147a445f78bee3e82436c6fb1edd21ae3838f4c90c714c47c7486186e63e6a22ac57b08a9216e383907290af00e480045ab8af616aa067c221019d2156380885a909b194c7ea44ef847613ba3f2c6fd0fc9210e0658fac86831c041a045918af2164207fc02701fd077601481dc83bf00a40ef41db8052076a1d3c02b074d0e9601583a4875300ac1d44093804a024a04ac0250129043601c810c814700dc05140a5806e02920fac03b03e9040e01381028203009c08043c1807a0f021e1c03d07850efe01e83be878b00f41e247298dfa1ca22d6c57b0b591ebe44887ae901f2244407483f9122210a3cbc89d0f2d1d6644e87588eaf22743ab4809913a21323e4c89d0f91002e431800a8f3f218c3cf476190c61d823ddc8630f751dae431876a8feb218c404474190f61d023f7c87b0fdd1e9e43d87a68ef721ec3bd47e790f61fd23e3c7e70f8d1ed63f387b48f2b20fc3ca4815907e20523ffc83f0ffd21164369028871b21b41c641c590da071241bc86d10d520d644188808f87220c3e1481191062042417c88310891f6e3ed88368fe31f6c3f8480b8fb6215a3fbc7db10151fb63ed87f68fd720d442a47bd906a1ef23d4c8350f511e8641a87a08e7f222c39f478591161e1239ec8890e791fa6444882e8f4722243d146b190f21ac23d5c8770d611e5e43886b08c172184305438d8fd60e323cac7ed07191d663f4838c84631eac11841c58f2e07123abc795038901463ac80508ea31d5c028474f8ea201423a1c74f00a1002e3a1800a8e8b1d1400547418e82002a39fc73f001542de1d18637085a023413281cf0b29401e32c857b200d40b637e902c867b1c0419e43458e020d1219fc701067d0d0e38083428e5b1bf439645198dfe146228ec6ff0a39145637f85148a2f1bfc28b451b8dfe146a2c9c5790b2516562bc8594872b01141ca43978b0a0e5a837c58320dd42162459084911f191444750978c8a425a308c7070c211c9e383872690b308cc42c501f8b02407a7e0c02f1f813f7e3378fde9fef1c0c7fb4fff8e0a3ffa508c70514213eee3838fba9f6f08547db41fd808607f21e8c04507a107ae01881ea8a471c1429145218e0a14821a9c70706a5149e38285268a3f1c1428f45258e0a149238fc7030e3d07362c381cc8b77160c2dd409f805a027a084c02f0211166e2c0859a8b3f16042cf45b98b0616e22dbc5830b6d16d62c185b48b67160c2d941e9806207a20f8c03103e107b601881ec83df00c40f743b380660eca1d8c03307610ede01983b6876b00cc1da43b980660ee21a5c70706950d36383834c869f1c1c1a743518e0e0d427a8c6fb1ea116762c0859c8b4316042d047238e061c8a390c7030e411c76381871c8e371c0c38d50a78df6429a820c031208141f6323907ca0b71c1482d473d8e7a002a85ac0c507aa4182859c0870c5142c602880ff0ee21d42857c6d101ee022a856c6210486090436884bb897612f4010408b8c42187c0459002a15705d40b7807f013d115632f85ac872b11541ca83d0a15318e40ec824ca14f1bfc37e8c98a14b011426d50a387fe11c4229509fa13e4286297852d182d427e60e853118f10e5e1f583f1072d4216333840d08d1410602b801503d9223e333848b0d391f663ec87e721091c4e37d8712882b105444744b18df612c23e7d0410f9d40e631a9038a13b18d47e8509b8b7a0a2c34c50998f8a1ece43687b2a12f00b40198499088542563e68892a12710147ac5091805e00c4847cd171aae0b3c6bc508d8cce12442354f559eaa0e027e1c78302791c3e37d870e8e1b199c248869c89631c347e184b0900321b440047138e261f3a845c8990e960dfa26ac4d50da142260f98280a10707648415087855a0b42842c8a72049420e31c857905560c5c2c9908185a2211e423886d0f8941fe1158746a0fb00b4018829d0466098283dc84511061ec283cc2ab062e0c2a43ac883095a) (ReplayFast.packedGroup 6 0xcda94ac5810b0e4a52651cd850dde36fa64ecc9d1936172c6514c9d8b82170c64e52b79f3a1efa689cd371a6a0b3c68952b5822a0432959c6bf0d96160c2c284f309e2116c1e852b187f217b2957c32315e14ab66a592ab9b6e154c6df52a98b02161c10f81eca05318dc1d190289b8736b42648dc28fd716042c283b48ea31fac3a852a79ef60cf2952cd5d1a3a0b3c6c452a387de0ed2950c5810b06316c63485bf18c54a7e44f8f7b067d4a766c4837d1ae54a6e6a58d8506fa35c294cd0d51fd14a5e06684a28f471e8c3a15295843a07b2949c58f05a135d66a78d8d06fa35d2948c29d0d3121e62248878a51f0fdc349928d81a612a2945c36725131b4c391506b86da41fc8358382a50f196c36e8fe8a2831b5c8a04f5d9eba1412162c1cb05894a161c783b4a5071dc407f4df39be60b3c7034fc1824a3f02940c1c703d149fe1608241069549f62d0821f0b3149ee32583ad0b4149e63298264a40b13ec36e92050aad1a1634686850c5149de020803f035140560aa8871a02a05544388352a02b1b3c80a48718c4e09041218870a26f0dc43f2831d226e228291ac3a324693dae25785311ed5481e903887c83e308740f852758252143a939c76b0f1149c643e86f48d430764896469f8d42183434f526f8c8a126434b526d9f8a146a935cfd11f8a3d32934cfd124cf43443785265a1a21bd280ac527083a40527a0c3cf0dd213b227ac4f502aa189c1a94f238b961bc2718cf231c623d02931c3990b21498638888a71fd1497e29b8a10a42718e419181d9242549761b88fe8a4b716fc32c9008a4b314dc87f5257842202f404982970eba1eda92ad20f0de1494e7f492518c020cf2927c7c3106a3efc16984c50de94936379924b906a21a2924c2910499491e1919086a48b1ba42d950098c66402219dc605067621ca921c66323a149060dc850d0ae948fe37784caa47b21143d5523ba3363fa2896d1c5055644b291cd065105148de919842ca46b164421392338ffe2122918c21f03e148be1f983b8a45b0aac3cb522b8e5e3e82914c65b06de4742913c31d06da41fc912d06b06fd488e148837ea44308ac19e521f8cb61b742e591f91fd14876244901ca4370a2c9005209a412228a90cc1e70c9a097a41fc83f10cd485e8db88a0a42b172c909c593241e1bca908c5cb0b21483e41f887ea1e343c4442516fa0ca45ba906cf531fd1482e2df8590a41320dc33c52079ea61c92902cf890e49480e7f88724a403073c12f51ff828a432a8fec5a91e8947ee0a684b9222145063269140a15b1c1c85651f99fe219da07ac7d1194503ce07a80f30da11db6206866f23d5110e3f6876c8877110c309843aa3ef0b041208350a3eb16a40fa47bd804a02fc3a147818c2a189c21f446b8fda1e02232c46508d51e663a887bd052d17362a98f408b8b081c01d8029037e17140fa87a30f321d0c2e681dca3e70e943f88762a3e301b48cf51ef81a612aa8f6c60d0c3610fa8f5c65322c147a67ce879b8fba0e022e2c0290b8a16fc3cd51e787b21d4a8f2c6130c4e097a8f1c651086f1b543914431886210dc31451bd8cde11a2063c0c72379478606c8100800f03fc0038092a3bf165c1da51dd800e02528edc0d902021dbc3bb8856a3ab01c48ea51d98eba1d9a8c9c0ff232604328eac0a523aa1d9a8ebc0e1027e04343bd8786a3ab1d7404a41d39ea63e740e951d38fbe1f747bd8f5303a5474638091cf108a1f5445181d2a39f1a9435691cd9fd2472e7be833ca347105c2a385269ec712ec8d184ed02223d8a8e4c23721960d6c15d82c104c609948e3c21b03d93fd67fa8fd0a323409c8c851c585560c5c16851c3822a469c07091c18ed246fe3bd810ca37b01f404f51bb881a43e28dcc4cb101e21fa8dbc8350de546d636e86f3110a21f48328f530b2246ce2f98fe8a3631e5c43e51af856621da8d6d05f0b2146ae354833ca35304ac1708336a34f01dc05251a587c236e22eec7510fd617728d1c4bb09e1468607b8020a33f01ac19a519d8dc64094866919b906a22828ccc1bf03b5465e12b81eaa32b40bc7c48558a3271dc43bc51918cd618a28c7c7c305a5463630a8350a31708f48ab5189841a410a8c3c63722b54616200842ca2ff410c8bf51838dba1ca28c0c13706a145fe40f8506a2fb1a9c2ff8514a2f70c5c8bcc2ab061945de11b835b069545d65b5847116b145ce0e782d8a2e31b748a7516f839e164a8b6c66b0dd20f3c2d9516b83b2164a8b4c2ab1f7d459e25786dd1ed5459636a871ca2c717ec7e85161846618a28afc1d905a145762578516a2b70e8c2ca515986ae0aec886515786ae3eea89dc357227542b615d90ad1f75455618e86f4a2a730cc1e78ccaa2a3409c314514f9fa23f64394514d8dd21b4287ec489081a19ac87e514b8dae16628a4c6030a29451e37485baa28b1b943708cd6a2870aac89e514183ce166a89fc6e90b6944f62bd86e71f7d44ee15d834ca273090c1a75137906a1bd289ac797111944ce1459030a26301b4034850ea25f0acc19f512d8f8e1ac2895c5bd0b3544a67e28518825f04bc19a512780c612aa865c35b219544960f3864d0b41448e8108fc5206944862fc8fd0a23f0d64391511d882243e288dc8a10e514466328911786ce1c8a88ac66f0c51444e41a87d2a2231044292510f8576))) (q (q (ReplayFast.packedGroup 6 0x3da418453a98c8e126404e884d087e078480953a7a74e054429085230982107401053a7897e106c28f53a5882202743298440a3931b848e453a38062017c017805d066a0bba894c401225242729d0c1e10399126e0a282bb2195125e24d8496a73f191c11b825ea73b172c9cdd217250d4e6696282250be1482632d862d250e172c90453898dd24e229cbc1d924424adc92353958c5a4e3c3e79220a727196c14892faa723190c3288a989d9b0c5c1b68ecca71f07641159248a71b3f444468f9d06de1b943a3860121cd4e2e11986470c514e2633680b1079e3d042dd846d097a07ec8135387891246ea9c2c5cb26f54e0e25c9258a38f194c93c91c704c5431620090c4a49b493433c53818c72172c9bd920f22d54dfe8cd9286a1cf439c7f44fed893a3fb2910c2ad24414df60058789027d4b862e592e0a6f70c6437086f2a323160c8c84f638a923d8a7afc6fd1ebd1ff631787fca5030f4c94040838256020a89bc6dd226d4bce08c92f2a4c31b94930423986c208e2441c3e911054cf6317933ca38703848e14f6981c23da2303c6dd21e50cee303833aa39f17f48e7536d85664db28bbc36722ed4c0605c9300a6f3045c0865361823204028eac0b523a947d610391f4a48314fc92050cd8dbe43323acc57d0eb107162bf81c48eaf15fc3ab438d8afa0e323cac57d0f294a2e325928aa333032c9b0443786ca10da100c201233148463169210a6ef192494542658c1e09928cbc21b232d4dd629c8fac88ab1b8c22a48578226215a2d5c6e30b55210e1108842a6e700dc70d528587ce4a129b8c3f10fd5449636b9124872b0fa41ca4fb780623eda9b7c66f01620a22930c37324c220ea9b6c22b26d70dcc19e53658bbe1ce27afc57b1ebe40928f5d013096605241a847fda1ce1ff28e4c31d0de510ce8f5843304c144ce9b291c922662c349b691e3189d47269b2936b16ea18ac6248637178a02740a291c8a26731449b2936b16ea0d6c8999289189d44ce2f9936526d62dd41b88c4d0dba3fa4453874b064618ec5e2913306fd403608e900ca6db4d941b089a5134618d431d8c4904722f1293dc3670e410afe0da81b300dd08e636b81e7109a49ec11c823500420afc08282f6a6d717cc628836f189a1b747f4889f1ef617ec3a3516586c645929b4d30b0b654d9e2988518a6cb2a4c31e8639189e31246268c510dba4a241b2835f161a2dd4156836f2399129e2538342a39b17cc2fd91cca6c70fe428753618436095c153535f843607a29aec8730f960c2a98fc3b1263e0ed29adc64f0e4516e637485b8a6b300e408b8752a29707a48a581eaa6af152426d53558cce1a6c9a9c61308d11fbe3378466874b191c34d400580561fbc3a9800507494d4630e862708d9220e94783cf11054d3e3dd8790a69b034425548838d26220a9a5c667081a191431453498c761004213510f8e0e443a9a3c323213a43448665345857a0afc8134fb3a1963ecc9a1c14b0292400a9a0c3ff084d4cfe27d86f50d4e132a99ec2911ea23fce7f9867a8d4716142c186cb0d7e13b4143c3e907a109fe143861d04fd182e35286a30c154cee66292898c924a228bbd1770ca21aec3915339914e40ba99bc89f266b3dec8975333912a4cc68328594a41718b4905488b8a8a222a997c17b0312148a8f0c11323c14cb6821881f0a114cae1d8930b0722118a994c75d260d4c9e320859aa64b1da4978532380e202d404a532180da143a98fc64b0b35470e03b80b7022a470c8eb852b1ed14c761f5806ea60301dc9805315a62a1d0a98dd0430f2206c298cc6710941099e098850e84bb097430a8266a62f035c95a53158eee0432989c46b07854c461f983b4a61f1fcc1e1530d80e2028a985c38f07ce0ec2984c0bf084a0252983c07301293da608a8f6902194c1603880b501494c0e0998334877f0e2c1df51e7807a479a006c00d002201ba033c06300ce143a940c03d0716437a16dc2250bd9020e08482db05ce1b42040c081010618a26fbc0c3017237da8efc3f323bd085610a9280a6031124052475580ca01b404f801907611186013875488b311642308628a5ff0fd42b284aaa5fb19bc23141d386de08ac0e952fb8dca0dc418b885d1fd1478e1b191e2a5f30e4c1db52f784da09dc31452f580c601ac2548645094520760d8881d0a090076034806d076a0074084500d8202403428251db8226476a979c1b101de0402978c07701454bbe36a86d303d94bb61bc8d92a5d735b41be8d78a5d3021480152e7816e470a132c62104c94b9605b8d0a84cb09949678262a5c709cc04552e18b86314a96fc05900aa143a88bc6510d6e445a96ec3f50a1d4b6641b8828a587160c96c92c307462fcc96dc5bf17d94b662e585c117d60e8c62e52c98b02160c5988b350b862cca83ad2c920ea357296bc6910bcd467e8cf85ec9a33048408c8d18a5ab1dcc08052d3806200b413252d180e6024a967c5810b0e471a966c12d0a1d4b2e0c38288a5774aec59d52c9841a081c6a84d73a3364092678c0bb018633c2003c7530e9e1d7c3b880069ac335846b982031ad1358610882071ac14b1e1f5850e8bd71a4c2f552c580d601b419b521f8c5a487a961c5810b063194960cc570b7e317a95fcbcb179217045e352bd822e043482c8504a57716fc5a052b98b02160c11285ed00d6) (ReplayFast.packedGroup 6 0x495e257918524ae4f8a825c14724bd1986330901a8bef13e429bc1b70add0af61c8833b254e0af439791e306ca2b349449145063a0acc1b6907f19821f4c3e68835061643340f98ccd27823b4215ec28b07220cec953854b0e662ff418e86e105660db42fb8c99057a2b4c83f87d31f3a1f3441a87dd061a1bd41c0810b09f206ac29b84b909e2136c2b7851f0dd20e5215ec36d057917de1b682b30dc20c741458701095e10042fb904b15a641fc14787d30fae3e743e6882b0fba0c3428d8f690701412e32383610466366490c82630f2e331c04687f920954ec65a5872f16890af615986e1063a1ccc5238a43277a472443e87c9061607cc15e93b0a77b0d845238a430b7a4504a0c93bca54f2ee43978bb28fc70dfc3f187df0bf64a9aa26c01f075a4f0a9e5c22b049a42649235251a79640223f1c37f0fc61f7c41b8f7b24a219e2345c1571ef608d628d860906810076327836726ee0274802825d0c4e08d4220868b003a07b2a07c65d281d512e3048342a88f19bc20b8628a88b0e8c90853e3a7c61bcaa21c3b50875510609b8522a87b193c21b543581863da2a12c06b00d217c2a07c4730ced4fae32e85cb0c5a0e8c2399211107f20fc33b524b84664012253c4a727a5489691292208ad7509421f433ba87a19c4399831d28820cbca2287170e32492ca158a5d286a15ac09b87d30e8e0cec257925f1559492e370831d072229cc574944305220aac9f5836b036e14fca23940f249616f42e1859b175a0854a24c66d227d511e5748b5f288e04dc0a38b8f0dfe4f4c6c1924f104d511e0d181a51f824fe6063816ca7d74fac0e793f8a88b5104a1f544394e62ba49c08ba4a88350f4338873307221b541b29440a86350c43e9851b0c063efaa07c6570cba2dc42a080b1281d4fe618e93f906fe2e943f0859b106a50e2a20d35b288250ac9448a7f28522afaa20d35b16be50a49448ba4a87b19c43998367287a50fe197831d1da150f633891e30e6550eea1893d2a87316f48e441e5a49e1f4a083c09d020e07929d0c57b0dbe4f3215ec2bd274150ce11388448ad70db4a17837f052a0ab4a19433b86da50bc1bf8295286a1b8415687010c0a0cec358912d0f9621fc3e3856aa86f03f41695435855a0db4a17912f06fe1f4c14a94338f861f3441a92470ad70b4c07e856aa8631c04413882d1f7e1c443028344a85f1b8415683230e021f843ef924f1ef618143a3456b8dc247242e2907883cf0d84329809d109a4b4c0b8817303ce07842b5810521f210ec207901300b20ed2083c361037a041ca09542d880a146a0f2c6530c3a47b493c92d303ca125a9d0c2352741503e206940e886708cca0386530466160489281e70865501e2c0864d224a501ca10542b8522489a0e6c23b03f60732a14c3a32766483c9084423884619eaa10d12522820fcc1d84be78c6218b45f3535f89124146206843e8d1743e42b59412872341443978a43148e336c1ba93c7214e3264257942716960e4414e868b0d222b4c37081451ec21aec160935f0b3650a21c8ccdb1932429c1ba8669047a291c5218285050202b40a28f61069e1aec36682c105861b84010835b169612bc334823d0e0e2b4c10a94210c520e442d09429998e15e4350542786ea462a273c64509cd50961fe851aa84703e41698d870f7d508631586450c822ff466381d9283f0e8c9ff8594a2d31b848b4541b8b7a177ca0d541d8dd241baa0dc6f30dbe334aa0cccc70cca170466954178c7e2112a0ac391083d504e04e8174a20b0d548824f7f8cba3dfa032c06500c60cd2a08c31d062e2d1aa07c48908d132fe66a8cbf0b82332aa05c5cb199d41460a29050a7eb0e8c9fa93d3895e502a828d40f27a608dc828540f86b64f4aa06d0651ff242da90ac62d2429502e200851aa2ef0dd48bb540980e2024c8ec9304a80b1f2443e53f5a47216529f9c40d20654f4e9fa905719b24f4ca048cc715a650149f95409a0ae2b4c66c93f5198e4f4ca0283571695501e1c88628a80b0a440ec93eaa8071834a00c61b08714fae18b91c527d60dfa9ffc84b0f8e47129fec391076d4fee1108334a7f30c749d9837f27ef1d2c44353f5a7c24a2439953f39f762d2a9f8c39107613eee1ba8fbaa7df2c9c1918c96a7db16f40e7859aa7d71f043ef53e9863a0c5c5a453d386d64f849e953e7825a04229f2c045079a00829f1cd8710f94f861af87329b0f361c6c18796a7bf170c65d53dd8cda07ec0e692310b693bbe77793db9c4a132477153d9895e146a9ebc041007e069a2f7d30b0b320fb42f753d581a60a9a2d8c2150b62166a80fd01f03f949f60218e988bdf49f42f78598a7a708f49e8c145069d4f3e319824ea497402492591c8a79b1bfc25788729edb407c2cd8f6d0b414f2e92586f0a7930cd417a40c981920a9a9e3c1550a7621c29e2c541016206929e1c5a124fa07a2819c66f20653d8611e8f60a2df172c3169209250e0a2c451916f04bd4f0633686e90b6a16ec11283ed0be14efe323869ca77b191c34d856122074e9c11a9102a7770db41b88b809f7708f47dd40ab815611929dcc09d036e05c29dbc6e51ea63e747f486010e8d438e84e888d1f3a3d4c31a90e306821aa43008fe8a76b18d42c953b38b9647229d8c53b274d4ebe36e87df0fba4eb67c38f53275746cc7e843098702)) (q (ReplayFast.packedGroup 6 0x2be2184c01d000e1c3c44988350f8622547fc93e9065e0c2437d854b0c764f9464b89e513d22c9c37091c928a60aac8e281b70dea180c6a082d3041a526c26480bb08594f9600e863b0e1e224c41a87c3102222547fc93e9065e1bec2a584af228a4f945db896115d21b848e49453055647140db86f51a820b4c106949b099202ec8c2549b89fe526a9f2c36b003a1c3c4468fcb27a604dc30890350a5212bc44987c3292a1beca4f8a3b15a22d240db8f61034a0aac8e286690d860b0416180ad227a07646688cc50bbe4f92a4fc01d0e1e22347e593d3026e12bc9f4832f0dc222346c382a91ec1001e184836b2276001c8c58b5ea2770dac8c58b8e800f007431d870f111a3f2c4498835102222547fc836b292a100481a93d30a5204dc89d8bb7063a1b848e481b70dea0f940d284f90a02001c12280c702e215bc0b6846f0d2a0b84174842b1d5a092c7414309a93e4fa400e86fb0a961c3c449888d11321f347e5874b07020dfc060830917f62f6457c86e128a60aac301830d1ed24f62184d3e9003a1c3c44c874b06fe0e044468fcb112620d43e6854b06122edc4ae8b8f208a4f4a184d3e9065e007438788930df60c2464b8b272113360ca294309803a1c3c44c874b07020dfc060828b111a3f2c44988350f9a2044a4a854b095e4f4c8a2904516920aac1848669047a0dd4844504581821b8437986f51ed20f941088501062206c401d9044a9434c2c2cc549f803a152ca138bb712c225745af863b063a1b847e888931132527641a874b293a4722003c5bd0c7612bc4ae8961058e29cc8a08ba50746174c8c29349099e02fc003549d87020dfc37a83e501820844a4dc5012635526618e91c906fe16f4145869aa92f3f1484e5495803a1c243995493891215baa48c36b218d52261cf9488a91f0d849dc53f38a824fcaa46c0f902d9522e3048746a91311ec21354878c0a1ab419e548588de15baa41c73d0eb552068e2837f039e0a2c13053e5a7ca16ca402c3e3100951fe75e8eaca8fb0f8c98d4805817e201404a50c985764322a3dc5bd111151e61d19340a8ef16f41cc8598a7e712249f95475862e5142a39c1cf238951c61ba93c4a8df030c98d546d8ade05bc27c9418a8d70dfc1c183e30426030c08f931aa8d30ffc4225467852e1eec3be5465862e0b4aa31c6f109864842a30c1cf0516089c12f545f808601142dd545d852a3da2a2dc88d1f3a224c41a87cd063a1b8415992330e8e1bd4186822f0a02475a8d7c6e1235d5166a29945791261c3aa16c4af2859514e3709452a8ab100421554538556493a9dec0b108c93af69de8ebc900b201424145ad8cb2170c36f85aca8a33d447d49222a6b319342ce47a389e207cc0858310856b0c3418882b500761e8c0fa4833829a497a418c83310624d648214fa79f4e06c29acd35900760c42a27c37706fa39aaa17c0db01fd2b865ce914115c103be07781b0a28b009c01584ce8b3f170c36f86f2872314d43f48802819f1b5c2cf401d819e00743978cda803b033ca178cd7228a336c1c8828b05220074568542f819e335c8a2943d19b5507e28b851b0a520ff420290331871451606791450e662d245fd941f07230e440678bb716924fa4197836d244a2b44a11c3671da1507e067863105160a44568865126ee0d9c119825f198a073ca0f541b8f521d129f1c46f084d4ec611f823b00414cee2399340a54f105c8194fd59faa16528a2c391019e2edc39986d506ca4cec8f1872315a2184c448822b17f61c0464b82bd06771f5483f42bd874615e4200863120ca3fe442288890ce6109a067c0cf057a193c1c8833b254e10dc9d881e50c9e10dc397828b003a2b349f18acd06da4e5c9108cc10fa61b4c3e191450b350af61c8833b254e0af49d881e506760af49d880cf0e660e4495384990c8a19a4145869b23be2b4c1b4941b06f606dc733541b86464e5c9108cc70fa620d4a0d51df813a43e43c0843b04c2103c8ef541981f213329dec3791cb90af615e80cf0e660e4419d92a7277a2b4c24c8645051619a434d93e38b7a4f0206ac0a901a94f0683f911323914ef6145849906c202743c09004a75305049d4523386da44ba712d2332309078e3f48534819f0e4419d92a703c6033c71281e52761389639791e3244e2b320f2c32306da50bc1bf40cf87220cec71293b106461ccc5238a43277a0a7414f82a106d23b4496280cf03c94ef619d8e2527620c8c0f1832f1d5938960f182bc8bef132c29485f6857b0e4419d92a7244e2b4c3998361053a3ada0f1c39106764a9c15e93b103c61cbc7125145839e491a712c2ad06461c041979145274e1f4c83f8e2515994e9e6c1924e9c4b50bc191836d070203048a28a2b145a0ab4122865106ce38943918c93266b1ae492bc147093b14ec29041e59f7242aa0f1c39106764a9c15e93b103c61b8419782ad06461c04569836920fe35dc0f241e38e66152c1c8833b254e0af49d8832f0cd20db4191942f070203043708bfd148e290c5208a45055a0a2c12286470466495c66385811c4a326438286290836078ca0d887f10fa1f241868f692669078e32383a50ac212749d383b103c61672712c4af1b0e4f8ca11887d0422389437a80fd09fe1e6292bc36d0dc20ab419187010af20e8c31b924f0fa61fec3a3912f045e04dc92b925f1931) (q (ReplayFast.packedGroup 6 0x7961a389cb063a0cbc0f286dd06e2363c92782ab1706473c5c986e91b22362ca6694ad1729364615583710dba1bf439c94ad274e17f44508fe89b1f2b7458d8ca18566294625786b083cb0d1c4e5831d065e27ec4fc8b2f173631ec15687010dc20db425794a70f961f7c43f8ca1061a1ce40f2838113ce47249d386710182084408a84ff0fa641fc3cc4347868e47eca6d4347a8ae0dc44e5831d065e1cd476b94db06b6362c6c7834714a251645594347a9b6272c18e832f0e6a3b5c76f834728ae36446c6911b2696514c59693931955514e4e5832f063a1cd46c594512961446ea2b86dd13960cbc18e87351b16363ca6f8b2d2976514c88d54df8dba272c197831d0e6a362c6c78f51297e224c331945315fd515e4e5832f063a1cd46c58d8f165e32cc63d86e1055612bc7df9456a9b73e4439a94df29b62e6aa6fc9cb29be493c596856b1635537e659856b18f553760aa8f60a9b314c484949cba84e272a8a4cfbf02ae4522a56c4af063a1b7437e93cd26ba21fc0f994ad23911ac637e86b093973e444e551cda39a4e32a64c4111115272e4e5943d0e6a5364a6494db973252f418e8371275e1c3c1bf888d05163d4c447882517295326257943d06de15ac4f989f521ae46c4159831d06de1b7437e90d7276e4d743ee837f0702080ca6449cba9b22e0c1b7943d139631e2a6ccb9b06da50f4659856b28b7516c38754d78c663f9aa53c7011ef6529a25fd05b097e1492a6ac40d091640ca650c64f1941534e32d862f21cd53461b391baa99f1c143348fb099431c8486d836719424e5c55a54cd8dba4e7486d8b90a997403c7a654c98182526a927c36f0dba1bf419182ad21ae493ca63c7d3298d1ac686b86b11f7e1c44a63c8a124a5473e81293a1113d435e30291ce88ab170486690d708a953169e6889ea9871d9405350378cd240daa5ecb83173652f4a60c53116c952fe31e90e6a97b2e0c5cc9167173552ee84f8cb2a71719a49c554b987e2143aa5bce791de60df476554b58a9240ca330c57b080a19828b4d16915b952ce9278892a9631bec18e9459165152be32794aa9397516c4e554ad8b7a41baa55c35f0e4152a686d83b49e9705347a549cb939627347a8909d154208e463854a7a90e21caa52c5df0d354ec61b091ba89831044888905b097f12fc26093b10c514146322848b20a146e68dc89e6a6fb100c9be54a38916103421e51bb853a492a7d9c48b237507861b082bb046e3ecc42681e123d5527e1f783b8a08b0e04822837ea92b1c3ca45d0d113cd50ee18e836d13ce221c3a58380a8631c04370836d056650c49195113a466444c4f3541fa58a279a9ccced127323c1a9f7c1cf27cb08cc42652c590fa48b6370922ca3631c0415986e12362279a8b0c651222e4582928c3f10771217e42f934093a304e409d84af06da0acc37089e710fe21f440793cd0f924514266857d0afe0c2c186803b0e7e044c4e8523f8cb2170c36f9250a3bf1b4c32485a0a2ab20d44f350cf895e50ea844c033006216827a4c52b2125361e2de916c93cf1b848aa45f7895e3d221cfd2c5219d079e27d949a800f001c92f8147000d00760a69158800f52540f3839f0932007400383390e1217dc9f78b27055a279c1b48aad04563d44449888d0f863e74169834301f204dc4f4c1b702dd279e3348645053a477c34d45f7873e079c64b801d000e48fc4f389eb1ea2427455682391909079ea4a839f0932007400383390e1212bc3878893111a1f0c7e58f9d1b0e507c09b81b703ce2d242fb82ad06d22b44733816f24420de407c82d283cf525400e80070e1e22346c38f9d073e191424c89e903ce42222fbc70f111a3f2c4498811095e126404e90f908760ff41cc85f71eb1079e04e878103cd0e7e00e80070e1e0e7c64b923f86da516a8d7c889074648fa89dc1f320dd3ab6320869b1b9f373c2cd49e5a8ee132a1cfc01d292a001c3878893102212bc8a2888d1f3a1f0c44a8ff9036e279419793e91b0e28f45fd8b490c76522c159907f238a0b4c56880fd0c8e073c338824504660a74130808d230a10ac7318ead073e030c104879893cb0074003870f111a3e744f28d87211341fc5684d87803a001c2b5c4af0ad5360e40886fb0af222241d18fbf0dd6132a4f2d4950c8e0074003870f111a3e7444a8ff920ca0d844f28bfb29161d1c11390b7198a0a7490c49e5803a525400381b706c212bc14e8e671d6e0dec8d7456b86da46ba003d495003a001c2b58b8f192e1bec370831d13ca2c9c19782ab1a824e9c55688931ea135061ad8ed093cb2e3c4f28aad1ea2224c44c88350e96191424c913b0cd252622b5c0070ad62edc257801d0df6350457483230e1e224c5748bb7065e360c8b44d41a92a2edc00e8645093235045398f51111a3f2c44988350dc20c7437a84f91b0e2dc484985290a6d361e18e86e10dea13e429e85369a83258c4af809d04721e045d281e713d242722b5c56b000d27a64468fcb1126204425781370a3645741fe8529087e10e40ad83990ade13e4265456ba92a425c38384af003a191424c9427065e4fa46c2870f1da222347e5856b13d20dac334823d06a618a415484b31b0e1b8451f49e9865e4fa41ba8eda8ad704dc0b1856a93cb0d5c184c237053a4012003c00727d20cbc00e86fb0e1e224c1848bfb2112) (ReplayFast.packedGroup 6 0x531c3e6830d00721f741c0837f01820c2c10185212a1a3da47c292330e22229c7f486631326526a290c3730dc20acc8aa8521063a4edc35894c7249e21f425787cd23920c2c2de81f306ca233a290c52106e61b84159951c8a4345541b986e10566148418e93b70d62531c927887d095e1f348e4830b0b7a07cc61488cf06c62a9c2cf94491549233e590859f28922c7a290d15506e61b84159831d276e1ac4a63924f0fba21f425687cd07020dfc4f391c9061a0c2c08a8203018213fc27d85bd007207942908363185244bc38888a7250e233c3cc512f93ce13ec89781e498530c741b982b30dc2531c3e6830b03e650ac11592610cbe198ca248c288a430dcc3709513113e3dec290525f9ef644bea7e925e8a4314ec89781370a4145561b29154aa3b4edc358887d095a279c9ba951b89f607927b8c52f1ee145561b986e10566546c0f284fb22aa531aa8dc72f15b954661e784f6aa2f08ac3319260aa2b14bc23c8554aa274a1c7f495118cc62c0aa83c22b2a0d451e1e79146aa1f198c298872caa1b1b84a8550738a42148c35c9072aa170acc8e6c373239954261198282aa0f196c93045b78cca16daa82c4990ae5540e7e081a0aa030eec22850fd8a7a43f2a77c137278951b6a36817108de53baa42c6f10cee13e4a4254ff8132104c21f5179863245e2a7ec137225d4eae25793aaa9f719bc8b0514d8b064532922c66d248953e60e79236a9ef199437485df0b651c4e389833ca8431994a1053aba75617d42fe90e6a4ab0e8c92a54f58f860b42a79c157095e146c30193cca26b15e489a909c8b631acc2d854a18c82177ca50518fa31e224aa78c50f09e544ee374913aa9df0234215514d89724532a76c41126b61ae428f54bb86e60acc28f85250a5204dca5d8728a9d708ac93054a1a94216da2d6c5c30dc2213c41a85ad05fa1bcaa74c6430da627e2a73c6e90a8a12e427b84ed0b6653960879362a9c7458c19e54e1a45a49c2a10c64128411ff632d87fca9bf04dc88854db84664862a66c2f9229222842fe8fbe8e9b08ac7a8874d067949562e5925524214f461af93d0a82f0ffca0b54bd9b4e5312a5dcf7d068921c60aa854510e14eae37d88731f7e227c44993aaa9631b7481e50ad8daa0d6485651498dfe1c944509149113d52b62c185e71ba1527683d90a8a56f0ab411581d906864adc16b54598b9618b436e88a31142516483288350593164c16486f2a90f14a439454639f7e209c28a54598b9615e436e86fd11462284832883528c63efa91ec6fd0af6197c91e54579f3a2102a29c6d506ca1c72a19c48f00dd50862ef86988b3319042cc54078c8e09829d3cf531f3a494a875d16d21d63d022d7c65f0b5d4da60ab8f8722424f6264dc5cb19353076316884497bb1adc2c08fb705e12ca65ee8c1d08e632aa577cb2915dd4d2e9fe92f90a4d4cae05b81b09ef30dbc7bc522fa45e0ee41f7869aa46f1b4c2cd4b29965211cc57f4a1183a61eb20f2c1e5028e28428ffc1cf05a128460f285451421460633194bea0a718fc82951698a1e3bba198cf7b290e0cc2867c14d06a242f63138524a16f02c41e78152a0a7198c1ff91d0a08f18f49c650458daa24e2808cf9d244132867a88c73911a30367ce907e8ad7042c27841e58ad607941af81e5028a414c0f24b91a17a1ca22b5c7350ad62b76197831d1de515ae2b589ca9543225c8104a67828a0dd430849f98cca2c6a49cc71f208e1c8a49bc4af0dfe224c4468fbf1f960aa48c093d28ad70d5c0f2c9f906e207921d5c15d034d07962b58b8313f2079456e83ab0bfa196c32f8c7317290eae56e8323127224dc36e8fe91142527445341e583ca0d9455041e5994215ac6068a67154207945a98b8313f20eac56e83232022196c32f8663172a2e4c5b291fb22da177c5c8501196a612bc36e86fd1fd231d44508531106a2d9437985bd22da2e4c2bd91688757194438181e516a61b7436a871d0e720eac32b823323f6501c5c843ab96a6100437e8fe918ea228c294853116ca199c6c78b91284244948a083ab0d1e4caa6c7cff920ca15e431b9433216d30364fc8371181932861b889f898eb404481a4c7397261ba415594ac981b2a844fc856b181a1ce45ca8fa5052248245c84c0d8ad62e0c0f28b5313f2303432f866317262d9418e8bd117220e8c6c391b4981b07945a989370dba3fa4450889f114e1f3441a81570e964f4c18e9044954315ac0f28b5313f22e64a5e863b1fa2225444690651ea60dc4385928717262e548b685bd0bbe22245c8456b93f21b741b7924f1b1e2a841b2856a954327e42b58ca115412f462ef916c9637177c9b485989543493c1b78b1b0daa2f447d2871d18e2190c3288c75219e2a825e8d24f16362f4439c8c0d15421c0c334829d23f610cc6384c0d84564f0493085bd0cbe198c639916d181947ee31b83a30c861c0c334829d22c208cc1fe91e504c6073c046923722b5433e148920897a307945e88ca1895e0dbc36e90ce98f31ba4a56456b93f20dbc36e856b194231e2867c2b30d6131e663c863b271915ae0f28bdd0ad62f424fccb9b18f612bc4fc81e517be1b841b682b3219e0acc1b6831d0dc2529c3e587df10fe411288dc82b2069272e39a8f0883cb53240f243478c9e1c8c35d91fe83cb07941a3835f139650fa6c8c32f1da1))))) (q (q (q (ReplayFast.packedGroup 6 0xef439192891142227c7bd907f01c620d454a93b327210c4e52b93b314a5039e45087cd06e60acc370831d06160c3444f8f7b20fe038c0ee8313114e1d2c41a87c30daa47244f38a4d07ca081c08b80e68a43190c397872081c707748f188a1106a1f3444f83730dc20acc071831d23920c2c2de81f30afa148492791cf279a15e4a248b308a4315f4450883523921f341b982b30dc20c74185820703e60c344f3811707ca16f418988a70e96227c7bd87c301ce2c3c866900c81cf430c1bf83810d620b4c07380c108c1038e45088350f9a0dcc37082b3063a472418585bd03e614842be80e3249e2c749d990cd225e2c82071c8a1106a091461f80e28afb07741de92888a4307743288245077a1c8439186b924ae1ce433880e283bb54340ee438f871e0eca1c2c29d0d3507761c282b30dc20dcc45087cd0626227c7bd88351146419418e907f061a0c2c0f981dd058e14849e691c913ce18142fa857d0afe16f42808345027604e408687790e7e00ac48c88dc8a432a7418e91c90b7a450462c93b3219a319ca0e8c6083bb22843e6837305661b8418e830b03e60e1441a81dd239e493c8e4952b1679077629081dd162d14861c2889f1ef6228441a87cd06e61b8415995270a420c7483f830b153a07cc8e485bd063a4504a248f65219a31820eec89f1ef6228441a87cd0f860dcc37082b3063248849bd830d06161bd41f28207022e1414410881b0ee247840ee82d48a43152c39a83850a5a22843e683730dc20acc1978521063a0c3477a81950312393c73281af119d0e1644f8f7b114220d43e683730dc20acc1c2831d20fe0c2c55581f3188a493c8e48b250b7a450464193b3219a54dc6484385870a412c0f28c4e8def062496543858a961cd444f8f7b114220d41b982b3070a3e4418e907f276647245628c910b7a19f6323866925210e162a58735114e1d2c44f8f7b114220d44518837077a0dcc3708f9119060c7483f8aab2a7a536c8a0828b053a16f41c28c910dee154c32d867caa7b0cbc76b4f658dc2316418e8f64aa7713ec4f355398cce119aa9bd41d19152b1641a87cd0dc2433418586f3158a07cca95553588f219eaa99c47d0c6219eaa98c65b0ced54be38285830cda3ec2a52c6652949498e34d84390b7a498a9d6c87f275a21f2a96c13702e145463339150862700ec01c8312a8ef19dca3b8428a8d318eca34552b8b7a5122a94c61b0881549e3709384aa4b1b5438f552389f215c2a90c5491e815336380822b0c6621129c2c2b30e0214b425794cc987f30fc9c28b0aa97745bc587487583e65122430c37305661c041a2886129761f4c2fe8874aa3f20d4a63551d88fa2baaa8bc52f205953ee38194faaa2712442a08572a28f07cc8a354018c8a12641fc83f1280249baa65d50f0a62532aa50c665294153f631b8592a9cf14f42b651658ca245928aac66f22a9233e0708edf1dea067470392b50eeb3e2c9784521865e0c7476f43bda9ce0ef43ba88cf2a1a14841b08b16a9cf0ef4a8688cf0a422a721dec3bd2a1a152c467852104564db493087110cae197c33188a705f214b460494e718891dd61b982b30dc2531c41a87cd0f86148418c937b05a60b44186830b040e07743ba91e083bb06fc0ee54e798c226fe1e794e693271b841598c91063a489c058849106160a2c23481f32935213e18e830c8f4f08cc334829d050117261dd85aa877b233c29089932a1a313c1de8c670cb64984115836115390ef646785210dc20acca8689bb137e0dcca63884f0f9a19c4334831d276e0c3418587dd03e60dfc1c0828b0406045406094fd153a0a5c3cc82330f720a0c3d380b11812198c930822d03ea0ef42e485aaa9fb0dcc18e93b70fba0dfc14582b30dc2531c3e6830b03e6233c290950d0cd208ac9b692610e22198c4538c092306124429490330162526e31382829327233c29086e11326542c58b54398a5a3e6a8aac0b1050544bea0e8b1e98a705040104a978c861cbc38640e38dc20dcc15986b1298e20d43e6831d276e4724186830b0fba081c071837f07024ad40609466919f0dcc15986e1298e20d43e687c3119e0c649bd82d305a20c341858207037e2a5c8aa88570efe07763d487a103ea43340ee4a9786e60acc37094c70f9a233c18c830b03e620d49bd87c305a2073c2de85210c8648dc6298367152a4334a0e8a9698a708ac0ec92610cbe507462948cf8dc20dcc15994c7106a1f3429088cf225e0d8c8aa8a99063a4724185859f0b7a07cca248a96a2ab1b841b982b30d6212b4a6388350a4208ac9b692610e22196c32f8663114e317460282f913ce14a427c8f40a25f1b84589831d23920c2c2cf85bd03e64036a248b10919f0d944674c298a5a31045ff943922d9233e806936d0e22229c17c8f9d0fba08ac930865718520914321837305661b84a6388350a42233c5859499092214b4586500d86ca14841b38a4c98531b841b982b30d6212b4290836526da1c4445382f90a5209147d688ce941714b417c49938dc20dcc15994c7106a1f343e1852106324dec16986f5061a03641f2900c919f2beca8b8a4c8a430dcc37082b32a1a148418e93b70d62531c3ee887d095e1f341c0837f13ce0c341858203018213ec01c88cf13be526a48cc029123216548a08a0a919f0dcc9db887d13ce13ec15986e1063a) (ReplayFast.packedGroup 6 0xacc1de86e1213a224c3e688350616472486681f30b7a507463151e1880221128d8cfe3042a16d28b5d16b0fc5464e4f3887f22c73dec7c391630e8d45ae07182b3077a1b84634836d063a18bc7e888930f9a20d4185859f239207cca958c62a2cb1604a564bdd8d9a2f72867c35f219d198637f8660a06f1c1c81b434786ce0d1a7d8c7051f614586325944ca29b1c14a2344e78e0a139a8a3c641294944ee382914c8b5f1b8c2d751038c8a528a84dc70322c12f9e3178be6a0e7151c9534a878c7245aa435c35f029a0d4435d8a8710d540362de85c10b66334a3f1c0e3201a440c3f183bd01c60c7489d8a9f20e6489c9e086690c86426a89dc36722ca54f25ebc5bd0b8216cc66647e3877a038c159831d06da1f8c397864318a244bc58c913b153e4f0483f93970b7a1f4c62d87c317ad44ee07183bd225e2c64321836d063a1c0c1b3911704660a749c5825f04c60ff40e7808d248e1f143df87c30f8e3fe47ce87e1110e1d1c1c089e70bf6154c215512f8c8610da2bec5c10afa43323f1c0e3077a0db418e86e1056641cc63483670ca208cc9bb8c5b0b96485490d87e2a10318e48b581d92101440e1de8c6ea01b0ef40718bcf077a038c637943d201a5344071831d0c9e0ef458c8a9f06da440c9cb8c5aa01b038c18e83bd0dc24032881c3bd01c60acc881500da01a0d9c94593e5039e31a490a8c5aa22718e42e0916b241e4332881ca9f278241fc2de87d3246e1f0c8ff8b18a11304642305073877a038c806cc6928562a7a7bfc63715493d9637494e8886719a414e8432810f021ca0a4c87828e14ec8394c798ca249ea61fc499087e10ec8f6840f262249ba616c66924dd30a624c869c9823122c2314bff88de10fa5ebd4f905a12f4636a8fa0977b0d94a924b3d8c924222552c3a315492cc63e7833c96371704860920f113926fe33589be958b02c40a9485f87fe217a552c47126812a1e309872294ef197423c867694ab01dc8eb4a518b7a42d24f2c42708de15d248fc6e1007600e448f8319061d274629e94929397279444e48dd82262082467c14703410ef61de88ce904303648c943bd877a038c003853b11b90ef61de882106da038ca2d8c9891bb0db446e49938c623dfa46ed25f11b9246609b93b891bb0c743ef887f0702279c0d5952290432084257836d063a1b8415994a70f961f7c186838106fe03047b49430919f079441082b30dc20db418e953b10fa1f24186887f1ef613eca1d9113067a045411791d6904354ec43f84fb063a1b8415989d129e50ef60718007063a0ef41b28605865e3bca1dec71f0daa54f2071c3bd0c0a237429088cf06e61b841598a5110420dcc0719287119e493c59089930c0a478c48c4995826e51b24c9c8dd0c0a0ef429088cf10420dcc37080e31fd2198c94382b314a2304a46ec8cf1042038c17c852906e61b847f486570bfa409415981e52a4e13ec46e8993063a54ec8d8887f10fa12b47bd87c920fe0c34185810b03e626544d9c6e92a31265655280b104660a74141499391ba233c0f29527104218141b980e3250e1ce4927891922ca2c8246ec0e3119e0794a9388210c0a0dcc3708fe90cc6195c8129287077a304c608924f2a76190c3748afd10fe1b54a1e8f7b16362ef483f8c0f23f62a0a467c60506e61b840718fe90cae409417c9287077a233c46e85210a5231744d989af01621ba41e7916d0b76119423683f7043207ec249841900de14347b1491990420dcc0719025250e321c5538d8727812376467882106e61b840718fe90cc6195c81282f905660c7448c8c4b0dd20f3c8b685bb0b7a07cc46e91c892331b842968c410dd20f3c2dd81f318522376a02830a919f0dcc07192870dc23fa43318605119e0ef42908c04919f208407182f906e61b847f4866310c32ffc2968c0090433d9c302d50d104218141b986e101c63fa433186570bfa409494382b3063a218446e899312322944467499386e60acc3808c91199612bc8a3935c92330acc1b980e3250e40943708fe90bfa198c302882111ba2184248831d0cae17cc1de89190c8e1b84119829d04be0e94a5281cf0b7a4724442887f20ca4f342c98c8292330dcc1598701191612bc119829d26ba07cc8aa48dd982e30b463c8c3290c30dcc071928705f2409430288210a52079484f87712a4e54ec0588c8b110a42145e8916d20ca2f5ca3d8c8290435434302924f063a038c17c852906e61b847f486630c02409494383bd056620843098417185a30cc5838861151a41fc9e087d30b7a1f3489d830a90c326544cc829d22052086a2088608c0b54343028820919f038c17c852906e61b847f48657250e2aac83f87d30f9a264a410c3bd13951dc6655852d1921181607182f906e61b847f48663204a4a1c2fac52918c2319c604857f89220f3c9de457da41e53f2189cc4f0a5a31120eed05f1fa1039e14e83a481c722843e6837305661b8418e830b03e6227c7bd907f01c6077441a83bd01ce493c8e485bd251215f435986d514a60c4c2e0906f14a915f60ee83bd01ce228441a953b03ca4a244f384f9113e3dec83f831d01c60dcc37082b326b61c7c397857d0afe15e49d993cd154d15fe0ab8a771196232455c8aa30b3e53645c88ab7150e14a49c4457d83ba039c45088352a7607941de87230c262242073c0e703ba)) (q (ReplayFast.packedGroup 6 0x2e12874d0e918b213ec7b186df0dae48149084fb1970a3ec45345211998254ec43f8f8720423d445f493b1157d481662c9167aa760dc49d650e998b21b5c35d8cbb0dba294463e83bd29ba06d2842c3bd03693f9e3878c589ec71b7c31785c324d1317633185310e49316636b86d51986316462e8375077a2e8a62ec6d70daa330c62c83bd23162e8a629c1b70ae52eb61de8b5497571b7490b94b097530ef45d24ba798aa31942e08c5c973b4b849604b9398ce31ac2e58c58970f170c2df8cc28ea3092421645db8ea2176a5bcd45929612da67658f8f1d2d2d5e81a9239230d29ae191837e928b112472344ef86461bca275c29113250c36204840b241d07de0a391a2836b06d45c98bad17521b7427584ef170e14c40fb8b9d16f2459c5d590db061a1cbc5d349418dba1c92277c1b520962e4a23bc6430e3507de0fb81b517262eac31a8bad09d6405c27741f796f207dc23b84eb1f421c6c5ab8643174e4fac5d44477836a2e4c5d684eb0e5e2e9c5d493eb0dba2d5c18694c9170d07de5bc81b517262eb429f84eb17521b740fb872f0e2e2e9c9f5830d16ae53b45c341f789d606d45c98bad0a7e3d9c5c385311e8506d65d68ba909d606d429786dd0e4a227c0ab847703ee2e1a23bc4771ece2eaa23bcba9175a13ac29781b5128a250436e87251142227c45288351f0e1d245bc84fb240a227437a85552a2a42740618213023e11dc87444eb96d213ac7c28b8694a314b48804947855621ca275cb7916d215240da894709d62eb45c9840d095e1b941b8852d14a23fa45d588a3113e20dc0ab85150bf202c4a7d9033210a29ac2378fe7174d251e5d68b7916ae314c5c981b50dca0dc47f4889f1f0e40845d589470e5e2e9c1868ba8928f2d5c5bc8c5317260dc40da86e51fd2227c7c390211756228c8328b69128e2e9c5d4944521b62e724a3cb570a9206d40db894698a706d45d686e515c314b463a4a518a5a214e8178853113d251e24885730e5e2ea45d585ef8dba3fa47ec9020861b0c341b89286861b19c425788a31142227c45390650f9a20d44a381570e9613e427d94d917262da429e8a5116ae51145ce86490da617bc26d810b063a0dc48e4830d0b7a0aac570922314d52946327921d26be27441cc9211173a05a49444947902220d42658f230de20e645288b9c92871b9492e44efa0962e1a275d3f316d107de7a48b78836b06d45d3865b175906d60da81f7028e2e1a0fbc1b5026e2eb43318b690162152432b85ff1286251c275823b03ee314c1b892cb172612440db8465034e0f1c08784ee98a71b943318b69016217fc1b5826f25962e4c2488a9726aa2eac2de8ba9275a47220fbc4eb047607dc0da8137175a198c5b480b10a92195c2ff8943128e455414482a106d61b949658b93092211a42328613078e01bc920872f17562ea49d793ad293113ae0fb81b5026e2eb43318b690162195c2ff81fd0dca13ac2488b9318a614b4144851906d64422275c1b5175a198c5b480b10a92195c4a1894708d2050481341f7836a04dc5d6866316d202c42a486570bfe250c4a3829f09d612445c98c5322aa0a140fb836b1ec62e1c965c52d0a32055c44f87e49ec702c42a4841702a20f2c0a94c53975a198c5b480b10a92250c4a3823f04764d441e58c52836b2eb43318b690a92195c0da81ff09d611bc24892cb172513ae14f80b108d24d54313821922a906d65d6866316d215240588947128642145ab84eb03423d8c1e39341036a01ba9a0c0b10a9206845d686e506e23e0c5c381b9172614b45c88b789ec715249ab846507ea04c424a806e89d72eb43318b69016215244a18947021e13ac2328495286513ae087810b175a198c5b4854901621b944a389430cae0dc41e384eb00de11a4150862726aa45542de81f317520c748e49405062113be277889b050913ae2708bad0cc62da41e384eb021e02c432b8943128e11bc2488495172601bc0ff829f259606342778285047e3d8a965cbad0dca198c5b480b10a9242145ab85ff0be625144a08f83170e14b41b887291146227c4528ff902ae1d24a2a84271f3614642ac8555017601cc1ee84b702423f0c3a152a78d361a7c3218734a1e343342e090f0a5231f0c41a91c527da4dea93dc4c11631497e1bd8edea46f032c1534add8c8a1a6c34c84990e6913063dc943f15ba13041af8ae8a44f22241d18e248d0312bc26544c195ba50fc19787b9098216f418e835f06ce29cc34091c50f8e221ca9d81e5000e3bca340c1cf03b23f8c5d244c185561c0c3dc91c910fe1f048e281cf06be0d9c4b1895f14e6420c5d286490da6166c2d083f321b6001c39c93650d022eb49d08b8f028e12fc26093f095bb3d2c56e49e589f213244f24f4b800e1cd249bc93720411a8625786a090d73d2c435520f80161e2409e516ba2d61472259c6451ec21b342599036a37f53d4449516b826e432281fc48b0cce40fa88ac23d22292a864158aa08cc319844465163a76a417c84e4dcf87ba0f849a44c29830a0a0a48fc6412842177c6e747e38c8a30a23e5c0d908c11ee63f1916b0ce2038c15986e106da0c748c98ca1241e458c3e587df10fe0c34185837f2392080c1f2891f0702045406082970f321ee400091bea41f328407183bd153e48649078c5aa43308cc14e83612431483e18e836d01c6) (q (ReplayFast.packedGroup 6 0x1ae444f8f7b159e2ed41b794df10a928c661b86630dfa15e4202836f137e228c422863927622b3a4dfc5312059217e18185ab0e63122c2edc40d296916ae36a85ab0bb630dc298852f192a412c65745db8b5614a417686d517f218dc63583a3284e2ed428f83030af21ae405885db192a12bc200852d195e124423286e505660f3c91e8cce8bb71cc42ed45ab8daa2fe4176863718d60e8c28f8a3514620c0c33885790d7216ac64a92570bb51cc624890728bb72fe437e8caf03ee30dc331847110bd16ae20084af0c6e0e8c37e857916ae40d42fb8829104e41947fc88451022222421684270cbe133c10683e3017e04742ed451f8daa147c567822b284e2ed228fc36106061b5414e864718d6147c64a85fb044e0bb412f8263039e02342a1900517f1150e1d18e25230d147e36a851f176a0d5c36a851f176a1aec11390ec8a3f18042fd86d518d60c0c17686b70d6a08ac56794cf27160a745fc86e506e6147c8f281cf22b64834420451f8daa08ac1b08ace89eb1bf41598f9f10750c0e745851f18ca196c18186e505da1b54635863521cd0c0e745851f0606310c1b584f506de2df227ac6bb09e9147e28f85ab1d160c0c1b887fd191d147e2a185290d7243fc28f87311f0a30c2398c2ed137e1b542a587310a86147c29486d718ae2efc25083a308fa3c740a3934a98af1ae47d649bf8a3e150c29486b9266a3eb460d451f8a8614a435c851f1d16150c29786b9082226fc92b8bda937f150c745852f05da16ac35c8f0f24ae32a22d5c54306061b5435c8c950b56495c65745ab85da1b5466a862d060632542948e8b0d72152c2978c37234626fc9708155199e2ed42d588a30cef0dcc81245ab8cb61ae43598851106e16ac33b83bb08de13dc0c584648a873a2c17686d518ae49147fe906926a22fe47928543186d4d467fe933b8d723d1e2a290fe8a871b5439882ed0dae26fc97085430bce3d1a7fece8b18ae196c176862d06061b5464a8715111a3d4c7fe52458daa0c0c99a8c9520d33a2c62b865b05da49a47fe50079f0e42727fecffd1d153c3e31683a31e1e4082792c65b0c5a0e8c99d87f91ea63ff262bcc5706064cd46474c5785da1b5466a86351d161c544468f5318ae49ac6184c5799523a2c36a8cd505da18d438a888d1ea63f343e88303137e323a181ce8b18ae3c941818c6519521b9452843039d16315c79282ed0c6a1bf435c90690a5214b42988c1b189a12bc550909d194a2254371870b10a244d41819006a0d33a2c79282ed213a22347a986e520793c9662b8e8b05da1b546358cd5195e18b432d852d20d22fe47928c37080a11e47a488291056200441b88a508a229dc7e683bb0b7a491466750698c5a0e8c200903508fa41a28b5c6e527093c967458c570daa32bc2968cd50cb60bb463586bb0d6e1ad43b68acf25c24024433886502ae074c8ae91571769315e17686d518ae3354635873322d614f49708f2527e62fe2792c4af05da1b5c35c86b3074640a427c8f4109da179c9428f24a5c316f42df916d199d315e74586d50e6645ac176863525c242744468f530a7a4d444128893102222547fc84af17e60e8c20084cf18ae132a9a8d3f322d54b867458c6525830dc43fe516b8daa0bb4745916b25820dbc9708c37268314c4816889f02ae5362970c2ed1d164b2e31a938ca5830dbc6358c070a6240b4934cfd9213945ae74586d522d631ac6328c0716fa197480c8bcb028a1b94a478371297e2a6a8b5ce8b0dfa0bb42bc86d5095e49a466a8c37176a18b432e8531080a4b04451889f108a055c113916aa5833a2c935c371205949a631a9017213a30c4933c88d24233d4c41252058cb640ba7fdc4af24d53c3e7fd933a9df30acc89e41dd83ba2222745c6d50e6643ac62c8ad085d70bb477c8f0f05d63a2a875c6d519b6509c6508bb698b30d847844c57836e2792184c4af0a5649aa176d0eb0dae0bb462c8cc506e21ff465e8c57111a40841ab8f5117ca0c2455d4c578dca0dc487586d705da315c35d8fcb1ea63fa42ff94dd19024f648abc1371ec143ae1768c590dae2e846628fe78dca542a49bc0070e750bb617686d718b6038ca138b7685db24dc36e82ed240a07927d8c6b921d52eb620b8526820f194c08342eda84e0bb25d4c37522ad0bb649b86dd0dae0bb42948fe7111a3d4c39286630a7a2ea2176c9370dba316436b92671752198c176888d1ea648447f442ed926e1b7462c86d724ce2ea47b582ed0cda1adc8108f51175a0ef47d85267926e1b7462c82ed0dae1ae487e8f4122da2eb427c85bd2447499c8105217a9de07825d4c3bd16cd2a868b6952129ca26ca49bc6d717520dd449b41e195424f4a083c10703c116be01e803b0b5d3f0e7e1876ea20302743298c3ea1d3191481b49378dae462c5d442ed85da43a40f28c590dae2ea465d857b063a1b84003823d003a43241ab8c85026e4da443f91c90b3e16f4660866924de24dc5f442ed85da0dd41b59085204a227c7c38fe697a70c749d7838085db43a40f283712202316436b86b9242e227c7c390211ea2495c0db8bd3154608cc1b0884d05da504a90bc6dd0d7240947f4872918fa198c2948fad184144061de86dd18b2440429886d70d76485c812870b113e18ec9b481371ec22d549f98b66a42f462c0da52118dba3dac35c836f24ae) (ReplayFast.packedGroup 6 0x15e41d183ff28d222248c3842d038212742e9807503b61e74118486181c606d2418c6b903ee0c42404c3a309a23c7c08d84e11042390a3d1c0e316c515ae9bf8f228623077407186d5062215aca138b8c8b930dc46b991c88ad70c44a1381dd0626121429681e50a6212bc29482ed0daa1ae43598b6f27e62d742b581b50b824304814884109f220242e484ec8ad71ae48b68f410b7a13e4814431183ba0c4c36e82ed0d761e8c84e888d1f963d4c1888f61026e4f642ff925c86230774176909d112620d45d585c1036a1acc33681dd05da427444988350f9a1b7424285290d7216f42da8371063a279c0f984f90ad60c423d1c1dd0dba0bb4a13909d1126223441a8f5306e247247f490250b7a198c0da916d16c51d4632d86dd112a224c4468837106a3d4c33c86f306ee4a1a299d05f20411406810888d1ea6224c41a87cd112a3fe436e8371063a279c7f485010bfe198c213842d0a6602fc418457f86e2460227fc885290911560718b74862712142948455062613fc4d289a30afe0dac1b7901516e915fe27f845503ba1b7418986d5189e44cc242852905da1ae400e8b7521ce438c3318137175a300227fc4850a5e0c4c35d94dd09fe17d45b044ff97de0c4e22a84850daa0c4c2bf8893106a11540ee848505da1ae427f852d0a6230047d68fb1189513fe22a81dd090a0bb435c8c3d0a5e21847d68fb1188111561b881dd01c613fc17684550c6a077436e9427275a1c2c3a881b489ff0bb422a863503ba1b741b885f509fe509c5b045f581c6077222ac1dd090a1b5435d8455181214c462294dd01c62dfa22ac6d503ba121436e82ed088a038c1b8831d16fe4e7411e83750bea4dbc0f9845489ff198c8734485890a0772126c251017a0932242d0050f4610840ee86dd05da1b5435c86b31726038c1b8831d226e460c9ce84f92a3613fc28088a124b220d486691c90ba622040da8ccb1916286450b84990a7e12bc2788e311dd63b740cb81811bee532c2424e3185c63eea440c1dd06e2460c4508835239216f43e68b93226e546c27c831d0dba1b5c36a86b90d6614fc27684f1250a042c18881f320de1ccc44082e71c6142f662e889f02ae424a7ffc41102a23ffa5c9c1dd0dba2e4c1b8872897271e8c5c981dd05da1b54453874b217a16f42e08c610cca2b7414590eb86e20c741bf50bd914220d45d5d1c903b92e4e0ee86d70daa2e4c633831d175541ce0718b6ea01f3f2c87a4bf59e92403c62e4bef8d7207da3d1c1dd200a1e8c0ee80e30dba0bb436a86bb0d662dfc1b8831d23064e74450889f18ce1f3441a8157239243342de8c6120de07cc18586af29ba038c5bf8bcd188a100428e813706ae44323d1d0bd20e6077436e82ed0daa1ae43598371063a44dc8c1939d09f2546c4508bf50f9a20d48e490cd0b7a43ac5c887a317dd43ae35c86b319161e8e837853f0f4542f683981dd01c61b7417686d50d721acc85e8b5d06e20c7489b91830c6e0e8ca1490f109f2546c45091b5176206d429d87cd0b7a1e8c83750bd8d765372839c1dd200b40141765069a4ae0792802c6dd0c6a0dc48a74ffd826e0dac9e24bf583ba1b7417686d50d721acc6488c6717ea17dc63a84f90cbe198c29f915309d93ec62e091c89d171ae4550c14d217a43223a8c53d1f61147e36e94b123363c8a181c3710fc9077628f82ed03ba1d4484e888d1f3a3d4ca138e8b060614b47cf43038a3e0bb484e888d284e3a2c7a986b9060607dc0ee87510a961ae42a48aa106de409464443038a3e0bb40ee8751213a22347a98303182a14bc93543038daa147c0ee875105da4274a138e8b060619a444a8ff920ca152c31a86b9028e44442a285270c260ff47fe9005177e0e8c44484270b7a11bc39a8696a00b22347a9852f06de40b27fec51f05da07743a88635180e198c29786e521e53a2e35c82ed0a3e07743a8909d111a3d4c5be86e506e229443f28e8b0a5e2db27d6c54915413e7e1b78f0e9d1707dc74549e59fb240ba3a8c1dd0a961b548758ad10e6a31622bfd09d05d91276304875083bb0bb428f926913ca147c24e81dd05da18d4181857f172e405c5b684910a7a02c423283cf1e4b0dc481281b48aff279424e86b90dca0dc43f2950f204a3fa429485ff0afe306c5508ca48aff147c18182ed0d763d8409b909d111a3f2c9ec8c070afe317a4f2c9e503ba3a2ea138b8a93cb077400e9335172d12760ee9427176d0776176851f0c6a0c0c0ee849d1d1631b40038c97095e3f4444a8893111a3fe44088fcb13ca14a42a08f4d1871279625781b72a0a2fec20083a310be27942654f0fa05e1ca430091aa9d17147c96582ec893b147c17686350939077628f82ed0c6a077424ed38d1961077628f82ed0d7207741b790e3026e12720eec3030cd21b5c35b86b318da001c0ee8bfb0c8a1264208926f0fc6139c21c822304d24a141f98e258b7617b20eecc6d060619a428f82ed0c6a0e8c0ee8fd10b7a22547fc8e250c1208ac2138ad108de039a712c2ed0a3e18d47e8888d1f3a1d1a62bc9b329ca45b251ac4990aed147e36a851f19b528c604e849927721e049d4485f895e0e8c26745ab8d721acc29f84f68a3f147c36a830305da1ae4a138bb50b56217c61b8a31192a4964657852f24d60c0c2d586b70daa0bb428f9427176a217c5188c95299e)))) (q (q (ReplayFast.packedGroup 6 0x21fa06ac065175502a611881dd0daa0ee435d8fe480cb077417685cb046202a40e4806517ee17046668c690b7a45b41cb8c34815308c416382ed03ba07240ba806505c6105413489c50d6619942de85b328be41bc0e183c90152023407291290a56314441885f503f23fb403781bb01a9039616382ed03ba08c40e4817500ca0b8c20a82690d7604dc2b540a982ea019417681dd046207241718415080218d484e88951ff210ac23782c704d2070c7ba8c510d6619942de85b3079203942c789c528be41bc36b86bb106217d41d28fb70ad604dc0fc9129066a01bc226831d015237f20e1c2ed00ca077411881c902ea0b8c20a82c704d216f48b68c0a81cb072417681dd213a224c41a89e705da072431a817500ca077411882e3082a427444a8ff9080210b49a480bf11261f341638269138e270c35986650b7a16cc1dd906f03e6174c2e585d10dde1bac07286af22da302c2388f5d022e0c3a072c635213a22547fc8401085a4d2405f90650b2a22347e586fb0af20e3428a851b226a153403980e503861d143a087a1100e076c124848684d318d437d85d30ba216f42bc84af074640840f08895112622348328ff910223f2c8c38d832692461442f84cb228a40d407280bf00e6047413480ff0ee645b43b0899d012609262258249282d0b8e2e985c10ba20b1c5f88a1f143a318c134c3a3095e18d481081e1112a224c8328ff91022360c9a4918510be132c07280bf023a42c20bac06505da072431a81dd0b8208c435c817517e232346318269194e1c5444a8ff9154a07dc617426985da07742e0823102ea323435c826926ea30ba134c1c905da07742e0823100ca05d45f8839718c505d62de916d02ea09a417181c900ca1054118839718310b8e74581c900ca105411881dd0d720e5c9ba83bd16e109a611881dd0d72311c550852682eb08c436a8175188e1cd40e48065082a08c4810888d1f3a1acc33285bd0b6619942de916d079209a43238a9f003a41fc5c042698d2e1a6406984a282eb1b5c35986650b7a16cc9428065082a0bb40e4863503ba0b1c1d181e52a361c544498811106a4cfc175880880cb0bb40e4863503ba17042de82310daa4cec032817505c6311c646866504d21c5444b87490e6a0b9a171c1750c8a16f417681dd0b8208c41718c630cca0c4424c8880879b189c21c431185da077411885bd039201940ba82e30b82318c33282eb0c8a49bc81f869718a2302c237852b06221562171c1750cd207742de806502ea0724176909d112e1d2417182e685d71b5439a42e78c8a49bc34b81e52a3611bc2ad42e384621b547a54269800e49ba0bac2ed03ba172c1188c69079a0bb40ee85cb046231a499d8c930d7605d461a826922ae50b2134c2ed292e07220bac1dd05da172c11885c11b0e3332032d33b05da07240ee85c10b9616f4118806502ea03d46348c93195a42744468fcb1e9245b461a417580ca4cec17681c90c6a07742e085bd04621b5439a903f05d605d46318ca7061230ba0bac1dd00ca0c742de86d50e6a19140d586b70d6a1acc332906f15ba1a5c13484311de60b8c173817485d7311c2808c7a80cb139c17681dd0b9616f411886d70daa1acc44d8c69126e19b45eb85b5134a0bac9428fb700ca0c7483642eb85da07742e58231113631a436a893709ce16f436b86b317ae16d494289a3134a3edc1e68a1706f60dd41754a179d86163c73f49a585da07742e5823118d21b5449b8c589347085c153826f220a0f3244dc4e7046216f4332926f000e126432288818d3620c611889c50d6616f483782170cca517c2d983c9113617d629f86b90d66143408784f08ad73d84293c7b91701139e99d81c905da07742e08231191a318c257949709ce30bc7a685290a4d139e17681dd0b8208c463185cb199a16f4003903e879b0ef45d941c98daa15ac39a81c887730ef45dc41c983ba08c436a8c6f0ad6546c0f282ed0b9633642e08cd30cca16f40e48c9922da30ec2958f490bee3f2c20a88390c8a1a5c2378fa2839308c436a86b9039207dc61d41c983ba08c436a8c6f0ad6079436b86b305da0ee494285cb19b216f42e08cd320de19941e683c903921a5c32290d917f9072622281dd04621b54637951b05da1b5c35b81c918de1a64323864525ea2b4c7db8bfd252e143c1d18de91d82092c74641c9888a290c52380d30946139c0e48ffe8ad71acc36a82ed03ba08c463785c119a60ee42e58cd9000e16f4837856b0d3e085c5218a470792490444d456b85da08c436a81dd0b96336436b86b307724a1417682310daa31bc24c90b917f90ee62e085cb19b2334c332900c872f0bb41d184210c6a08c40ee86d70daa1ae47a5909d112a3fe4a3c8aa503ca11bc79093fd076e0ee41cb81b70aed149e0ee82ed04621b547a5909d112620d429381e5036e15c427c89e68a4f0bb40ee8501a13a121644988352a7510561188bcf03ba509c189c3bd16bd0c4620a909c846307741888313090a1ae41188311090a14a436a86b90a0215ac293883103ba0c440aa86d520e5149e8d1852708222f022b5c1dd06260c4436e933522ce0792280c1dd06221444189848505da18dc1d1856b204222548328889230e17442e980290dba459c280456b8bea0c4436a86bb106253745b7449d8dba15aa118c52f20d107067fc90650c6a) (ReplayFast.packedGroup 6 0x3342595c5810b064f7c6624b1b8d9a1adc17a85810b0637446af8d8d1a3e0b3c4d94ac981d2022a558d2eb1a8909562c0858704aa2a9610d81ea954307645664a4384560ab41be8379166242a2512c00718d1288e156822b03b242a484c82d0943f356c2c78daa943b187c2c0860f0b0a0fbc50cc43f076d285e2c08cc10b0633342f381f70b82371a4f8c0f125d127be39b8007254126964d282c493672d2459b85c1167d26960f28c5093471b745fa494f8a7e136a4a0c3f51fda143a49fd1b71125249631790169137079416248979cf23ce42a88f42912339e479f85531e7122067658f1906f639e2404c60d26a51c5636e852d2a36403c9384713aa361bd22d5d18f1fa1129635986b90d4911de23b84a48973254c2d5880912761c4c022804109f224cc38a892b112e258c49a84b9112213dc30986b30dd21c6c0da872f129e170c2e447158e2a16ac404893b0e26011401f84f908ca42344408565129e249486d9255127d225e4a9871512c6198c62e8531114231d441a89250dea50f419188ec8b57202449d8713008a00fc4ad85ab110224ac9c18953126624d438a8f6b12c5221679b8e1908923cb2440c48908c916ae4ad892512c616ac404893b007e1c4c022892b08ca159c2b280411f0a24d470d8e491cf24b9c0f089328b5716ac4a789250e26014c02c844508e6129444288811e75221680c8935101224ec389803f008215a44674881808a00fc43bce15089e3ca22d5c963124a00fc0228713101224ec846892b002e010402c84f9203224d42d584b912a624cc1d884f70e2a40843748895112606d4832883521821bc449f85bd0b3120c679d8f3108923872404c54b25bd201e7e681b48ea3199c022803f081a412238ac6dd12c51c4e29f92de8daf198c4a044578cce184c22b86968dab0fac1fa84628d6b18bc3a88fd08d5b1b941b890788d571b7c58d46a58082011427b45e1931a262c01045178a2e14a47e383750a2f2ecc8258b950a5e3e145b542eb808a4c720fbc1f70d562eba0a6c6510e4503ce0fb8baf05d6323c5128a2310d603cc2a5873b03ee2ebc11b82eb191e0534864835b0d4907de0fb82eb1ece323a0fbccd50e1e22347a98cd705f20bac64784b919ae03cc29781f718610bae07985e10a960bac7cb8ac885d70bac5d780f319ae14b428b82f88d173bec71484c91e05145e1758baf01e6335c2f0854b0d16145c5a0468b913e3dec2f8c36f24410bae2f0835f01e6152c82285e106be03cc2a58b410e720baa2f0c0f30bc214b466b45e199aa335c1b88cd70fca0d067ec870e81e7335c16280f319aa1aac7f38bae81e70d0409b86ab175e0dbc2f0889f1ef63194079943d168248845648367277103ce2f0889f02ae228c83286ab175e412c64786ff17e610042f88c3101e6332432f863f15920d9c32893771b1e32f231fc65f045618fc7af45f18a6240d463240f38a7e2fcc355916d18ca03cc2de8889197917860db86ab2096323c81287e5199214a42988c310dd243f433583cf22da16ec10c80f30be2142c246856e81e719ac37483cf0b7645b438186d30c924ddc2f0843701e6085487d85a086831aac5d7836f2096323c1a087d70e2220ac45390250fca33242988c3121fa2fcc9e98c6486830dbc1a0833f0c021abc3548fe90d16227a355ccd706ea415ca138b4106e20c5c399832f1dbd1a965a082eb865e0baa305c08d291912c620691bc88331f0ca63434f855a1c4a162c2c518ee12c47b38cae85db12bc7df42c585da3132079c5830dd20f3c33589b30da216ec07982c485db0bb46588531183614a42588caf0e0627c44f7834f194a1ba485b83cf0cd63eb430986270b7612f40fd9190869f32c4305857b0cbe0d3c5cb82b3095e32c41b78701253102be20c80af08d90bb61a78b9719620dbc62684af05da182e3728cb085db32c42588caf05da20ac1a78b97206a2f6ca1e8b2b055a1ac22d9c579183915ae04c84408ab7182ca8745598d561a9435688768a67160c2c085ec8a4f18eca2a451780ca139e1b2893889630d3c5cb84b10bf617cc9308cb0896332c41a7938d172d10c6115836f09610f261b9882285db0f24657889705da3f4c65443c985da1ce41a78b97079208ac63c8ab0879332c41e487d7069e4dac5cb43c9869e0acc5cb42ed886232bc1e48c4d06ce191c45287d710920d3c5cb8233053a534412f8bdb039e461c64f921919622cac1b782ed055a494a218c8970e1d105631b8fd087932ac43eb834f20fe2e5a1c6c82b114a20b43888f9e85830fc493a421f843e07aa120c2c104820d4a1a7c145047a0dd41a7838d06be1cd21c6c1451ec20aec5958317065e0dd41c68ede872f146428b85ff0d4e1cb21c6c37119610c4638c912b0cf10c3e202936685db1b6c37194e919490bae18b8ed685cf01fc01042e3a2121462134c6710e71092635786a7239908c6208932e83f30194018802f05e90776032805f006200bc02e93c883b7103460841c9877a2ec20e1c0e1257903563298fda81531abc28e4065846202a406a8bcf05da1b54637806503860d8484e889520ca4fbc9da41c3846202a454f81dd0462019405486d518de47248688f5081ab035443f8f8704621b54054902118dd06ee4449065110a13ec44e86a7205105d631a91ad213903962998888815302a417680d5200e)) (q (ReplayFast.packedGroup 6 0x6742b78b30993b34f46dc94351a6531ee34a873a85e31b342c085870d6e0bc43f5806d03d52ce62c192c918f6025c2e58b38991b04448014c7b8b064aec9644c5d8d7e1b2c0c38c5982fe13da61ec3730115050e0a0814297b736ac5ed8bf11b6d1f2e08987ca983316042c186931edd2f6e6a58dab08de2f6c5eec1691b352f6e30f85810c1e161450c4bd78b0216141db4baf8b024a12173c5631b7903c602080f105cd2eb68ec8092975702ec7b44b978d7e1b2c020804509e514ce02b80590a652cc61628b1b8b02160c64e4ab181d2400a552c68f0bcd021601f8084942f04b496e46598eba4b42282c5052a361422173c5870b0a00b4173434b8422479a16fc61f0c1e096421c80c684ab02d498640a3a5da35e204bc5c10b7e07da045c08b06d6185c310927d01160d2c646836b01460b7c30b86210b060db457483171af2095432c8281050a35ac7d5837b012e05fc6a1434b81160dac31086cd1fc1028e051808b06d6185c310858306963eac1408aa5053a1ccc59846598b022e940518bb90c6a160c0da828b053a2ecc2df86591fe90d2e16f86cd0d6e0bd40fc808b06d6185c3108a1700862d041a58284942f0b7c36686b705ea07e4045836b0c2e1884144803f06970414056900284ab29cc2c08ba505be161c0f78c7b15d1028e88b80a31562022c1b582df0c421b342c0858706962e94539825503de327c57442558c2e188436686b717ba0bc4552828081d7362417e8d6881470db4045c0a317562c6c075808b16620a7412a82df0d9a1adc1b482f502c205ac08281f91b52285c9714b1b811603ac051825505be2e5c58d802f12392e5e0758c5d00c22472045c0eb01460a2c5d5808b175a0dfc3ef8f870e660b7c12a8d550b021a4414e8d8918b20d5c3ce8f51172d2eb6051808b062e30f25a0c5830b0e085c0fe491d97ae010c30b862106ea3a645eb408b9682001c075828b175616040458b1918de247462d408b97561ccc05180eb04aa0b7c36686b705ea07e45a0800717561a4414e8a17020a05840b5808b175e41da5a0cbab0e69285e52389631942239a48ec317175903ae5d580a305be185c36586210d9a161c2c28fd701d6247450b8caf17b62d041418191030a02b40cb8d75004203dc7a5810516312d0616f85831f561da45a08c190302025a61ec3570f392f6e07586210c2e3f5c36682df123a2f5e3668ca4942f2eac50b491d83f2247250bc5bd142e2f5c39940eb81d62eac1638a1705be4fa43998d8917af2f5c5ed4a178c2e183c34c8a1681d716f465783751879021601785870b0a02140758020995f185c31082810ed2369261ec2c71756028c1b483170c42185c7eb82df0c1e35f46c492a90ed20984141802d032e025a614cf4b18d92eae0518ab186ca2ac2564c60f0d6e1c6a558d3e905be36123ced27b16911da62c18587043207f2051c2df1af2364c05186b7222e0b7c30b86210d9a4fa41788bdd154a30a455840a385be35e461e80a30ed242445d5476985be1da46bc8c3d123a2eaa3b4c6cd0c420d446bc8c3d03f24d0a051ccaf196234a416f8d79187a06340c081971a722ac46a28d0700ee09bc05b8d6301461da43ce8ac916962ba49678d5719420802564c6cd0b02161c35b81f905e20bcc8cb8ac8996332bc16f8d790c421b3430785830b0e1adc1808d6303fa3eac7da82f114ba2d2c6508ae8995f0b7c18b8d78987b01040218c3c995b349c69985a91a55050e0a19002993f0c5c63dc1d91aa930f669483011ac50ee61dc8c6e85bf0b7c8f887ea97df2fbc1f283e31b692fbe8d28dc093df4ccc84e42df97de27bc16f929493df2fbc65489ef18f630f464f8133198e32ba64fc581193e316c6d58dbf0992346a654c2e1065d327e50f8c9e987b32a46568c3c99532ebc64f4bef993e27bc63d86170c1e32a46588bef0e6a183c35b872297df327c4f78cc90e5e2fba664cca9193e27bc63d86170c1e32c634c93fb025630f45d7c5810b062ebc62d4ca993de31ec30b860f026632c46548cc78266185c3078565197b4fec34d4cb1826632be9908334995b04cc4f78c7b0c2e183c654d3fb0d31329e2b2850e994b4d0c7b04c9f98f6371a64ccb8116571ee463649ef8b0e1604595821d03d6445c63d89ef0e6637424f7c5870b022cac10e81eb222e4a5416f89ef1b412cae64c860f0d6e1c8c3998b2a99332cac3998365065d323e11093d4965731ec2c08dd11b5a357c2c78b2b19812a866608aa116892eae31086cd175532361b6895e8bd716042c183f70bd531ee2c182250b02467a189cbcf06262fea63bca8728ae4882034c3f926c601a42994c6587f23176111853298b316042c18bf3157d2a962c08587154931366758d95084a365a61ecdc31a3d30c60f582df04c530be36f9346983b001c54f40978d961884366860f0b0e1614130816b012e058c8d04c1b87f214ca60cc6cd0d6e0da40b382f4982335c46ad824b19e52f6e307861717b52f5e2de860f0c2e2f5c34c4bf395a217045634bdb8d3216045ed4bf187de1faa5f7c58117ae2f6e7a58c5a97af160c7a58baf98c617046364bada11642725d5d34306a12e5e66381d915a515ae30f860f0ad505462c3858502a12e4e30786b702d21c8a598c5810b06179c50bcb31142d05460a8905a96834a746a64b318b06374459585cb0b7e) (q (ReplayFast.packedGroup 6 0xccc1c7805b140e415c3bf405b88c200b4018805b00c2235c119907d01e60b7c328826106c6196c14592fb1225018602d83330746017c02e8335006200cc03087d9122607647404061805e00c4177405b86660e8c02f805d066a016c030894b048a0a9c18e8ab1805a00c40198e811bc2092c755494b877a50a44a5835d11a1018619983a300be017419a803300c20c74772872f0a1e546c77042ef86ca0bba199c38f08c20174018805f0dca26d44d380e3125e077447d833306320dc49ce89af20fa22ec0ec8e8294770b9c46b4a1d874607647474525937a28cc23086dd0dfa0174017802d0066017c3cf81dd12360ccc2928a3b143a37846ea8ce9098e1324a704a3b80ba0184287951b0e6a3bc250ec9bd14661e7c0ee852500be017419980331dc600bc0198eef084a3ba42b28ef294070d7c4a842bb86320aac16841dd857607724ffc1d922c5262e7b88f890dad22ce4c5907d11652716353903c92bf14bc33190f28f4b1e94220485b8af23efa421d07d1405208631d90c48fb30c7418b89128f5318bc7fd47a5881a12a23cfc3bd12ad1dfe1de893d071e255a1aec35d05bd17ae43e84c70f2d149648d8319146511864e28a3b08c21302235c071016a2eb49864461947607743dc82bb12bd117e11590a888bb15e480d87ad2151116e86886f887ef527454343e787463d3a1c7c6d316790d4e3ec922085cf0d9c16fc2330ca24b4a143c043007e189c30d828884030f9c1c741bf829e0b0c7b0412f8b7a03ae8b681b4816718dc91a408581c62b6203ec6dd275a1bca027c45b050d013602680471a9501365ee804d009e1afc365808509e5013e0268cf3016a02fc0238d471a161afc365818709e1013630f804d009e01f426c903280fb013c67980b5017e013468580471a8e185c30f818708c5013e0268cf3017e02f46b780b51a16011c6a3804f00da4c0c67980bf017a35bc05a8d0b04e2359469683011afd013e13885830b0a0f4435f86170d96188437b84f6809b33cc05e80b501d601f4681804d009d01f667980b501d601f402683f5008a33ec0598d0516820c0468040b38262012c05982211f7233e441082c7065901f65a0812f18ba33ec03e8d00825f088409740eb87ea03ac67980bd016a011c0598cfd1a7e06fc22f84a90d2a353a0dfc04d0d7e1b2c27b40eb99e602d405f804701d606fc35f86cb0ace157467e804d09ed06fe6a385691b7903ae67980bf008e1afc36584f309e214f414382e71a8d02161f492b2809f1afc365818709ed011e0278037017602dc230804719e23374095827119ea339c0268cef071616a40758ce1010a338c07083c308d64ad2042c037009a33bc1c5808519be4c4c42b40eb8176011c2308cf1025633d405b8cdd04e2339c0268cef0b5206fc01f89f101d506fe01b85810b0600c44ff858f19c903ae05d804708c202dc66e827119ce33c40958cf5009a33bc2d486210d9a160c1398ced06a630f40da40478186011c2308037143a0e6416f8d9680fb0c046824047816e011c686404d88ba0a1a023c047007e00b403e81412005011e01f802d00fa400c23082710256161c2c09197008e1b3402680b110b603ac143820101ae00dc30f86cb0b0634846928d271a5632b40df838b23ea06d429283f70f490a1e2c18585050d080603e803f005a3232075c46100fa09cc026803f005a400c06b82710256161c2c09197009634cc6b48d5d1b4a07ac68e8dd10d2a17ac07f87730f3e08040758245191d17ae2c38581232e4a944218d9e87ef00dc01585810b0606fc2c7873f027631f2095c3f71831013603e803f005a400c36586cd021603dc98b846104e605ac01f82710efe1ea46b185870b02465c016804d01660c141808d591afa06fc11085eb025607d40378da507d216a46d14461818235c20ffc1ff0422084c10684611ad52a962c08583154907b62c0858703fe08240f68d5a9433036c97940379b564dc401b47eb8b02161c6b0919720e9118631085810c1e161c6a98c3125290bd6994874e85e3036c23041eb80822ac201bcdab0b0216149888dab17e200da051c121022a34ba01bcbdb006e36ac05187eb00d607ac3078617197a183c19b84370e65028e95581ab0c2e183c2bb82c50d2e2c6c6e840379b5607ac05182f1006d07ae03687ea8147187c2c085870b0a07ac87c83b6806f2f6c50e80a317de4aac6d580371a1e341467f821300524c6c01e8baf1a1100de5ed80370147048408f8d80806f028c5ed8a1d17de4aac6d5861f0b02183c2c282f5006e057c50c42f596722f6a01bc0371a7a34dc69a821300524c6a051cbdb143a2fbc9558dab0c3e1604307858717ae346421f90f90fd6016403681eb1a1a00dc59c8c4b1a760bd43078dab17ae53fc019900301ae187c21f8bdb143a058c05192831a2d312e84781631a252ce67d392f0943b030c97240a38e9e41d4051826f25d50bd601380291a290bc65ed82f105ea371c0d592ab0b02160c59c8c9d143a312662585c11891327650e82c496734aac0d5889b143b06642b742f5807e36ac019860f17ae53fc80186cd0d6e161c2c087eb00da187c87c81eb05ea287436580f702c6423c64e8b391b8d32765ed86170c1e1a6c13980a285e336ac5ed92ab0356185c30f85810c1e161404283b7087e43e40b582f11f82327405182730d36) (ReplayFast.packedGroup 6 0x458401049db86d60d324decf870e1d25de014802712ed26d61b894ca935f0dc481249a7a9361fba268c02b004e546c268498f895e45124bbc8110f86451435782d6828718d484e905f028525c6012802b0c7646120a1c02900561652011c023028507ae01181ea92db008c4f8491d804624720a8c02302a125060118940857f008c15f42eb80460baa4b5c0231461041e01181068967008c259486b804621aa4abc02322a12546011901490e3008c438494b804642b225fc023097d24f601193c6925f008c7f64923804647aa48dc023268908e601182389227008c8c8490d804642aa484c023215d241e0119026878f008c80942858046400a010c023004101be011806e83733ad475984491c01069e962937a801f199c248853f015e40cc0588627050a0a24846829f05420f1c00781b9021e069a12bc579128d071e0e38257232e452c32091988e2b152c38a42ed8dfe0bb2480c63728f111560f28454909f1b8442748fb8c724e3a057c549015d23d6383911491e318dc91345438c6e150a474c63727e90efe1e983be91bf019488742f780ca0bda179c06505e5235e322926291a3191461f48cd8df644d2464c23b27b9230e32089f8917718cc92442bd8dfe0af2459d44f1d7922be36e939a91571b749ce42b586e24eda004c02b25010016961803680071094002875f012a000c00482b491533e1c7bd82ad29c5210e20b87ee90171ba4a2f47d9808a00fc3cf47cb86be4a223cfc40d0fdd1e0602a80450082016435986b929e11dfe1538fd68db3192421b45eb8242047c37a45d9808a00fc7398df9089239ba2ddd035247222222cbcf8d0a0907d601d941b03e90bd601282f48a4b02dc50c44f7816e2ce2263c3db0056030c08f874e898b04b4a5c44bb816219bc1ba90d2815f008c33786e9079e16ec56280af03f6409c25d811109ed125e3c091ed087609842cb83a488c302ec983445d8672316c0ec845d0f7e3e749dd922088bb491c63643f784560fdc840837718ed104e910832323d10e3e155831922bd0d8e1b18e6d06ee39921b1c37d24bd0d76014918886b311f42398b6486ab1f5c388882b1132448428d43338046125c87c42e78172112405342dfa1764f6200cc019082653fc9518440856b00ac21283db21bd07e67bf8fc91e91077631c845c83831b7437a40f38556216a018c3a30061018645188372a61017e1b8829110ba209202ec65b0cf1016e296838d287100ce32d900880633d4482f8f4e805f00e43e5402d9fe22092011c46100b601840168023005e038c49781dd11f63d440ec8319055646fa017c061063a0184011805b08c2427444988350dfa1b7401685790062162438486f3219a1bd42de802f1f7e0aa401981f90db2242489d916d12023dac47a403380ba017c19a402f80ba00bc019805f098a130c19a8e2280633d4418c82ab2965008e230805b00c200b47a888990e96224c41a87cd0c7a1b7401182e7063a0dc48e489e721d61c2c1c083e50242084414785d9056a202c01c8050805b016c23092c1005a118403080310066234407981c1119216742de85df0b9223320e0c05b0c6a15e401682df08c2018436e86fd077a0c7445581dd11520aaca598fd081e700b446882df08c2016c03086fd0c82191407988af2042039444a88930b7a17043e688cd22da512445981f3077a198c35681c0805b0b7c02d80610e120174019805f20fa1ccc173802d0ca619344b680f307460cd418e8ee4805b41f4173846100b61c24399823305be018436e86fd005a00c4130828b066603cc84e88990e9643aa199c05d005e00c4019805f0b3a44942de8337121a0c8c71386f31b163b9474282cd0bd50b9e230805b00c21b7432d862f06e2439a16fc06100b611840188033117641f44d786b50b7a172c9ac89a681e7210c464406188c2016c4da806111ae3d4444c874b11261f0c31e86fd00ba017c19a86e5271a0dc44a894bf03ba17f448987d905560b4c1bf8fbf0516131c558406180b641f40fb862f1fa241f40fb926708c1016e03082df1476016c03082df06aa0ccc02f805d066e118436e838f06460b9c1ae88c906b222bc03088d111760b7c230802d006603cc461910311662fd4779872f11350d66191846105df1b741b8939c85cf0b7c03082ef05ce22aa199c38f08c200b40188907115223c4119907d0ca609841ae890d05160ccc474435585be018423093a306b20d8c07188aa85bf018402d8461005a00c40198a3312ee237c119907d24f2194c1308a2705160b7c48d912506aa28344ab833386de4822030c061146626f43cf80610666077448d433380c20b7e02d8977146626f402e802f0066017c1638323066e0ccc7138ee5098e362c16f43338e6a425c39942df88c21bf4264941e80c3016c16f806100be017419982c7066e076401883231d05018619981d908c226d44b88061140603cc4ed802d006608ac156836f067a4e543eb81f7212e20ac88182c51e92263a199c33312e250f448944f58dca13d2079c64f005a00cc079433386664e8c177905511d10cce230833311e20d64071892286670bbca1e835f11d10bbe071846085bf0e3c02d896b05be50f448342df871e281c23089a70dfa0174017803300be0b1c9278323066e24f41af8d771d9e388426484c7283d03ce208844080c300c4743405b8a4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25b2326c63128ed0c46369831088ef3e8423b44978c9a125a17ac0bb05e912fe38284be89ab189c491439f983e11cc5ef42678842338a0bcc46509aa11a4022891a807705e401d813326c6143c1fa8cde82f300ec338873b06ca0e7a096c445140500ee01d816904d252da036c367018d00ee01d8a1719be099c09693628077335c1338167142e09a467c90db1a06099c096803b0dd24d8c62588771e8900ee50b826919f205e4133836521b631e49f3801b03de294c7e08caf025a019c287936300da0fac5578cdd19c232dc3af803b18ee07f2681ca1704ce04b4a5c843a942f285c1334ced8a92119427081a084cf33b40588d0319da15240bc846502da0fac1334ced9a0609a40bc8d0719da4d8c0d9816c9a0f10ec0b68d0587e2099a681cd0302624b72068c0d10951340e0bc816c99f7067c26e81a482f333ec0bc82690322220267dc16319f534061628455134933ee0ae82691cf237bc67d8eca940737bc7178e1b1c92280c42b4c9f86c6327a26ac46509aa33fe30f861708d133f62a484648003000495a4a2780ee289a67dc29106fa11ac7024cf9a1b60fc46739250907f20fc2c94be18f7229ca43bcbe110ed0a6e7f58ff100b90a6614d829900dd33d606892fe99e3480c33d4c3f8c5a18cc2614877a5b62f921ecc3d91e4d20c661f88771061040e08184c299d333a47524cef8232047c7134ced8ce2128466f43d9889e384a01dc3d9007533a61808e4499cf10ec32790db087e103c1da49098d6e1b34365890899cb1834a944305860a0c0476f4ce39c3647546f74ce199c2312c2304ce19bbe37c433a8dec99bf3ce476586751e89337673e8e5e99af19c439d407f80fe027a658c60f0c3e10e262ec60f0c3e11020a7d27f029e3172102c6cd0d9632c201dc20500761d4a66ad47f11660dec76d4bf189b22fc20e5c217039533367d591e497c3172c2e18be09993194c21f4247848e11aa65cc16d04b205ba5c3cb87281632e2178c11905e1331e32493c2995f32bc6634aef8ce22bbc23c951c996f32dc08a811f1c6a19d471c4caf818232ba663ccaf018a02f46ec4cbd863a0b121e6c615079932de08a811f1c6d32c607b8284807700e401d4aa38296008201dc03d007638ca2e6caa30b99326e64d82c4994b030c65245c78bae173c2e38cb6801b003404f43d999623cf41ec8f2899630f8c1ea8f32995f32bc05d80c31bb932be6eb80bf1cb532b64838152994b02dc70a4c9b8b86326a64fceb11cbe0de475f47a58f4a12aa64eca7b08e62a2a11fc23f21660a0a32ac6550101040e2e585bf158503be08c80ef0205323e3d18c14991b34442358cf698fb183c30f843c888711249808443077d08161028c7d0422080c74f4c7d840a3a6c1038eae840b0814109820f1d3928c60388a3098ef0bac1fc90e498bb44e40104715895e1c52511c4af1445116e191845b1fa1312e79c8def084a3c8261fc831089a111c7084c3d9ba611246f5400387b6000a3e7c22b20fe1f3c45d45fd8bfa452202fc31d00bd30c629683030dca095e12b889e948719b484d46ef87ca084c377932c838703841f081c32a36290a60cc11d0242048c70f4bf18c3e185c233481d824220725f7c065223d2f6e0ec90a920f6461a0e5c1cb03f92e561598ad4957f196ca8845579072155a55ec2ab0dca452255dcf9327a5124e7ca9204891b124c246806e9573184c306803f008a11b22e6c5cd1e75211e8af88471e9d2ade1ac917517290d661ac8b5308f22d32557ce4b1ca619d472b445d96322a7c22e8b80954715442a78f34952b11f45d94a698c2a183493e4a53805600a40128dda929707cc185c6e5061517762c783df0bb924f61558ada91970aac56c454785562ba2261c54714d20dd4261486b8dba13ba2cfc53f0ae1130e2618abd157e252c5298fe714d20aac18b83710dca0cbc76f87350b3e2a8c9d58a948b3f232c49e44c3957e167c2618ab91296294c18b8abf06e2232c4358aa3152a180c1978aaf0e5e3b7a4a5d18b157e167e53480e31575130e55d84c3157e0dc43fe8abc89872afc37283711fd6228441a80e314d247242de89e7063a167c55b87cd113e1bf44658a950dd2252c529832f0d5a0aac6bd81f310e616e426192851db1167e55f8feb114220d42cf45478a8e2aea5ebc35f23ed2546156833c8a8f0ef454a43f78a8e25421e4d33707910d3615683f6829f0b0c0a7834c975f0c6437086f48cff18c423e867e834f172c0d34bad895e10041d1918716ae2d04424854d0ffe109a5a0c3a32002461a59ec71f0e421aec8c644238cb608ac148836f03a628348e8886508452ce603591269637517c50a4ac5855a216a2ccc5df0b312ac61b78fe91efa430a1c9c3930769290e08b850920b24de251dc3711eaa0c0a4c5c52f13150d461a891f70d9a0b0c4ab4a3381861bd437885eb1ead17f62ff85fd28c528c6984842523e5289e070813e9447284429690ee928f2844296911a8e5b14b45088729205e20ac8be46038dca2844415852d0dfa12bc28a85ff0c061cb44a3889e942314b445287e4867f1abc19f4a0d8456196c1488a11279d080610092f924a213b2503c40124da40824e5c4fb1395280e7c593048103020404f49f983b2290c511908706f640443df49f18dfe47821d7c0d3251e0ebc25442438c961c1c3148fef0486) (ReplayFast.packedGroup 6 0x8241018d50934f19bc4d34d3980b2014c2554c49858a07946244d3797c22b4269ac36d176d30ae6158b7e9a6719049e143c187aa0f0487b8486860b3a8c1828e4087a70f4c1ee8dae97f32fe45fe414f9546053a697c6dd24761bd2682cd05171d347e0fb84c118d1009e013802b1c5932f665e93e90a5a14bc67f8f831a3d34b6297852d182934ae5c4853116d534a6297852d0f451e3e64b852b18711e2e18b831d16291dde6958cfe800300e43c5878f0eee00043a943d99a520f62695cd1f0a624fa268fc3171a3d347668e8b229a53111c2268e0e90b7216c5b84d2786e21b947e789428aa7001c58c41c38aa6070a0e4c1c918cd34961f08f5c9a430f842844d1f863a2c12068c3ef01a10fa61f4934c9a1f076431c825099fb198c2988d0e883733f4a6c415582aa106a3cdc6dd06460ab41b793a70f35155e8078556962342145884d1d96160ef456d4c41877a310268cc5292961345610a8f6c907f18b441f4d13864632da687c6dd18e933fe67f831d1645342e1978edf19ff0c8c67f4d09800e302a683c5cb098534161de8c969a07038c6214cff862e2c8a67ec82b114a1b5a67dc40508022d3267cc3bd182933b60718a7a997f190c397871a90db14c443641db8af6076a5ffd2290cf602341fe8bfe970f1cbc512486d880a02a2141c46507da184a11dc23b05050d565c38cbe81530e340548cb8849309241b7835510da3f1411a4ce381c63202670c46f2a0131ae0718b469857038c635491da0e630da42dcc39077a302a19fc0e318550b2641a862d0b960b2442d4235867e08d2259c91d06ea43a414384b2883724740df8375206e090420d441d8b962a1a20dc41d08360a1c0104217842e4f5266fc669053a4efa65cc36f253e40ba63ec71111323f4a311cc7d1cd1186e15a83170f35184e309861b0d2d186630c862308d1115e22b953898fb3b4c1be8eb880d700dc1cc8c7c80c701ac03184a88b9b337c2e68cb899bf173473b45e58bca178c0374cdd87de4fc266bc6430e4133566578736997339ec2a68e74944f289c93991a6927b036495e44a1856624f21d7c411082e1282066c3af09410186030920480ff033403f40998c7a0262141c1fb05052fe65ae80e317f132de36e92070de52b163808ac4931713ec4c54caf8e721c82218c62f0cb610c264dc63d086131de7c38f5097e31a0c5f845dd841a1772600ce791e7e153c7a14bf18d1203340404bc5a656530c3c547678d061d9a5b2c0e3077a31a2438c37510e1223e309861b0d39119e333848b08ce223a577c7b9171d2ade0fb87b91765294e0718b50947753045c1424b859e092c52548b3916633547314a17a55e2f924dac0370732027462e45fd8a5a17f241cc6dd06de0ab4a8f8f5a8f4b48847be91828bfb12bc2fe47678d1218a23aac66708d91cae01b83df07a636ca1dcc3b919b5119e97b84668def1b941b882ab2755195638893388c7f00fc022846486930b0c1a48956898b3bcc1bc8f1887e33cbc8fe8ea8854b100431f42a1853e0a8403742a385460a94037439f871a53621accfdf18010b060a284b2840b1b944da41db8dfa1b8c86a8fcc83533f9c5b0419384920dbc296872d071a227c28a8f87224104b61e581da82571c3c4468fcb1ea6218a088c3171475034e807883881970dc430140998c6a130a01dc0990076445c065403b8132187c307803b006e0e6421c85810b0619c439b8dbd025a459201dc03b013204ac33883f523de034c01b83990c1e1cdc88b93d50f4a15ac02b816302d60a140888204825719c41fa91ef025611bc2c085830d6e0a2c7d0808b0cb606a46e84099813200ec3388367032509b61f8843e84ab4c8c8ec8254819700ec33881928133032c0588098825b326c23e8876813309b40b18161013204b4065426d819602646768169019602646768167025b33f427086710e6e04b212cccb927f1064e2f480670e56143a065c193013200ec33880cb04e61cdc79c8f19019e0dbc55b835b0bd24c8406440cf942e0e7c23c8bc28197064c04c803b0ce21cdc79c8e1b0196033c6f7816302d233ea067c67108d609b41228ab70bd20d5c8268aef062e3bca065c6710e6e372c13a837506b209b46f780cb2332096491b83690caa088c3aa80ce84db11ac12a87670eba4c8c2118a168353294c5c34193813200ec33881a904da09dc138827305821bdc0c98b65087613140b642c181322f143388737013200ec44b8b6508760b040d181451a0106a604c8cd703522f160b48d0508750fc62079442835300ec04c828b07e2417467d816302c205140d484dd075506a644b81a910620d8460f8aff155f196c97d43f181322f1421d8aaf07e20654966816c978b00ec3388b65813a48dc2f49320955f026444b83751a010eae70d8f2f1e72112450141a99062225c60f8a852a0e2d9204cc67100760fd494691ef081a02640d4850e84d709ac13a8628835353ec2f440998ce200ec1fa928d155e02642a480b1075606a2557c67100760fd4946844523de108466b92dd0bd209cc12c876d19ee47546884a538c5e3fcc7e94a1788fa0e7a4b6c2c503ca2f123c6c90725f904363c5878d0eee1d748ee810c9247038495a409982524b72001c0bf0005006604c8018820f0d8408345478566151a211c6310845246e5f88cfe83b7199c0ed473b807e)) (q (ReplayFast.packedGroup 6 0x19a407340f19e96326206bcfe71e49029e93f814e8147000458f88df0369025e0718b588117324c0718b8880db2184669406b8cb627947e9406996ca2dea033cb6d08e62d6a027c6dd127d013622b8464808f18fc3c640058aca001201ec72f2a0900de05a9408805f19b411d402b885e3372011c6ff186100263838350800b0fd423b400386c225aa000c00100b20154023850f00050006000804d1b92011c0018151000a000409880370d7e1b2c033913105d625046d88db7004634ec39a8443172634341ae8c58800b01a46e38001006e0e6430f860f1b9200140b2844119e633d404b84251b6d00166e38b31000204c401b83990b02346c03391310a1e045c17583f51b6232c46db8097000a11f423f806d18fe07dc08d87150115000e00080370732000c5ee8c5c8007000402680031b8e00dc6df83dd0056346c11284c9023a03c401e8cf3084a36dc6e486951ae207fc00480bd005e34c40278ca3136e45fa027c001024e087419a40038002000c026c1671b35000e2de8dbf006e160430785831a36132408e803d19e6372455292d71b6e35c42128003178e07b4104843722c62f32023c1b7000100f65ee80018002352a01ac58f140100060008533008a1cac020804d008600d401b802b1a62359c6d88dc7022a081c1c585a9261e1d0a004c0370732287c13040019a96011c0048001006e0e642c0858300ce44c460d8dc71892013c03782eb07ea36c46db8d23007a0e2c26e8d31022a01b4658806a80db00f401b8dc707be00ac1cc8471084a0efc67987f30e86084410687eb1ae2071c6ad406b806e371c6a580470732183c2c3809700d60e148a5406b806e0f7c0158399143e356c1d3820d21b9013e2c18587026604a46c28d31060207f46b34009806e0e6403684210002160c2c080a718924ab46e4806b0b0e352c6df80470242153c6e2804f1b6200f400484c91a3626d42b5828503d6035c08281ef0145002601b811700121a541088d7080db00042c18581014e3124956806b006e1afc365860f1a9636fc2a78dc5009e04340929117043e132468d806d09e5087e01b80010b06160462492ad1a9636fc2a78dc5009e36c41c5803d0242011c6e483df00560e6408b86951ae2084402887f10752287c1e9929a824b00042c18581014e31246a58dbf0a9e00dc092951b0746330c89181511901049601b80010b0616040538c49255a352c6df854f1b8a013c6d8838b007a04840238dc907be00ac08b86951ae2084402887ed0fe20ea48bf85c10785043600085830b0231249568d4b1b7e153c6e2804f1b6200f40908047006e00ac35f86cb01e221dc264951b09e6346c2ee8fc11ab60ba46cd40a79b8e01ae0358aa51b9101ae9568d3f0002352c6df8121008e165a000c001172e000435f86cb024a1a92000c6b700022b2465f806b0ac2159435f86cb0c1e0894278806d886e3f02035c00100d62b242af8037073232c42c185810d6e32fc2f3860f0e4636dc6e28dc7012e1094679806d1a1a246c22680050b02160c6108c250b86308a035c0010d6e32fc3078723006e0e6465885830b02179c6db8dc7044a025c212816b19e5000603580010aca372204bc5830b0221dc5f1809717d50006035854b0b0616146a58db7008e04346e38125014e0fac27083d11a62111408a81b1022a00dc1ed80470b02160c3c880010fea171c24340a79b8a187c6e380371b6e0f6c2a586170c1e36c4231838b088e087c338869b090e0f0440185a90eca359c13880a71a19087e6db84471b8e00dc1cc8cb109f2152c2c0858306aa087c43b8b9d074630947b18c20843f00dc1c5858103ee0f042e08c22824b157c6e4410d8b02160c63283f91ae20b6c1be8d8481e316042c192be80d73724125806b0ac21244351406b9a9636fc09080370496152c1cc86170c1e32c46db856f00d603c41f6869b024a04342748d30821b011c01b8f691a76057c6798425021a06c2092c0371a361324011825881e3160c2c2853d07a101ae6a580371b92092c2a583990c2e183c03580f1024a087c34d83fb0541087e2c0858325ae35c41be8d85043e366a078c0471a623da40118d3a80d700dc6d8838b1b6e0e646588dbf07ba372412586710a96185c3078d1b099201ac34d826304b21cec0788d0d146233ca12ccd1b1a9634ec12c85251a1901ae6df80371a3613246d8803d1b6e352c09083dd005616042c192d71ae2098c178873b01e201ac68687691a8634f443c42f19a36352c023816f1a76350c17882091ab5098e6df803709920f7449e8d3084971ccc6e442258b0616042f380371b7e371c68d84c9022d087e11291a880d7188430782630d9a16042c3806b05e607bc125406b8c42183c1318617043e1a6c1e9806a843f1b342c08587043e0bdc95c41178b02160c5ce86c480d701ac01b83990b02160c62681171b3e21dc5f146c58b02160c5d34265848a11aa125c6cd05e609940358037073235b468b8d5719d631341258d7886bb1afc362835c84c318842c0860f04c23044261435d830e060c4844117806e355c2c78d9e8147045c051804d1b7e356c6e38d3106ba1df49bc43d3806e0e643078587043a452a08bc3d3006d028e05181169a8716042c392a906c2087a69fc03707b60f746da4d239b8a36dc2a88d4a870b185c3078384822f352408b8d229a7b) (ReplayFast.packedGroup 6 0x1b741488633247e26242dc93d70b7a0dac14d41b98e5e014c02b84a522320a9c01f804500aa010402c86630a624f5c0d0904b06d605144ee89d9118e24d4943849d052208ac45189cf062206e213cc007139108363318c9a83f71974a9a40ab8a563d32037c3d9110900be0378c5722da4d8c25e90230dd219aca2f802f08c607ec483402f897a1b1c8b690230dd219aca2f80ab0d0e1a4c1068755005e241a106c279041902ae363916d204619aca128b39081a192c236827903d901be8b683f920460864374866b28be143424680ab00dd10f670184491d8d102618e831700790e9e1b2803c873f50f456c433b86da4892199c22b18fa0cf2160c1b708ed056e7fc88011eea11ac85140899cd6056c6f3403d85822c8c044803d058a023c1608b23080a2c145a4852d0a923d0a160c2c11ece2d1a044c03d058a2c542578b490a5a21ec01e82c501122b941b78a10807b14fc0db82c1168e023c2b9846f0ae213e40448ae518f2296411590db166a18e42bc8c8716462c5438082c315ea00f485f81f7160a1974202884506750b0e257840121c10b065a480891fce2b9215ec88d1ea60c0a047cb4905860af457a808f15ca0ccc59182c1168e406458281450e6a06dca3842c1811e0d7c57242bd857a07dc0478ae5122e0b0215ec2bd0587023c82a8ae4857b19c404793e115c9077e3ea88a31e1d023e1d38b4706662c8c0ef82c5011e0b0c57a41e5857a20a2047c3a7168e077c1628b490e5e07dc2118a590842023c0f283670e464a2458a86b3166a0e361008f7283bf0ccc59181df15ea2d241b789471629082629688291146271428a41df86662c8c0ef852d1691077e2a5839f14b208ac1998b23122224545a48739071a0dbc39688a3113e41943d98f7b10aa0cf409c813b0d5e0adc28a8f4d0bf20ff42048b050e8a4144333848b0f420234128824f04120a2c46b81de873f2c541998b23087a07dc7d98b49073e2c1221ec54b04d10f2e3848734874f3f9c5a443338666412c16243338a963d9c39a42c3874e2964047872f03ee2d241d68ae506be023c52c83ad15ca196c9ad9289162a1acc35c86bb095e0b0c1998b0504b3103412c42c3966a023c52c83ad15ca196c3198291122e4d7c58284050a620b0c41b925b0cf62cec23788c909aa10fa1d6c65b0c660a4411581d3141a21945ff43a7875a0d9c1d3814c875b2d1c9c38b05162a04ac00343a7a70e2c142028917019a2b9438b8b15169212bc1b78531205a227c0ab89190a390cce3818b350dfa02340478917013a29645068ae5219e2c8c25784050a620b0c41b85b324b6089c59d88c90cda13540f642c39052228c28e9205026e276a141c1710ac61c820eec65d03b9083e10782130cf1029e058854906ea06fc93f80a7079632b2130c8291146218a10dc65b06de11c480441eb83d6381c02a8057066907ae021804109c9052e16e81ea81d304841f2854f2635020e07484e309ae020a0a4c48f05050336066835b028a47da066c0cd0586052486540cd86b6135481886530e0e03341308610819b02741ad8237238e086c26a90310ca61c1c0a580212376089413083ad218e10f435d80cc84370d6c26a8fdd046e2134818821b013a0ccc0de8ce502e20eb41d345578aae0c0c44f855f0a223dec83f8a7b11421f34372836f0a9615ac57a895122f6430c0888581845e06b48eb456b86c2478c39a85451e15157e5ea916b1795155e296852f17aa3e145df45338c7a3fea292c669125e0a8434e44f38922539a274c0c328f913966ff83011be913862f5832b07010fd61fa8ca689a7010485242bd88020af4113940c88ff042c8bd447791360d66628847f161a11dc5ba823d06ea1c9c9e88a93189e1b941b894bf08ce198c145835888ff11dca138b7488ef0ce46804471884611c2193c0c5064e34920f2c53f03ca0b1222acfc912010776380822b05220772188c63305221ecc41b831083cb14fc0f28c510672115210ac5df20de085499342f1816e030c22940c99d76032491b8e0904aa37920e3c29105e2415c148867114fa3f4c4468f53038d11c632d863304562834148885511760dfc33d838304160f8c08f82f488d31b74a694467862e4bec1bf85f308b3441c3ef4457895e1136296855688871b748c1919b113910be33285df236110968c78f5088371ee457143fb8cba406a1f6cb3310722e7a1f5c3231a5d0c4645d81cf06210f7e1fc86130da90f76333846887a732541de8b8c87a3311c6828c97078705148ac84c0878352fc53a43bf828a51c2023c4bd03f6011a1d4c5350fb61d8a1d3c14915450e463709178871740d441588a524090e161ad8a7e86bb340c5b943558922418a075c5bd0b8603aa1a8c205177d0d265a782f78f722f2a178cced14bd0bae03481f685b71ee45d240018002119a142c0010ecd09ae0008bf084c700041a44261800209aa11fc001047d02060008080848700041214259800223d2125c00112ad08ee0009036844b00043b6421f8002453210ec00127150836000845881070004041420780021a12076c00101d907fe00084e483fb000426941ed800218a20f5c0010da1071e4128a7882a318f431d8a7e829f14c420d41338a6242f2045c08b03ed04c643e8a32824f196c32f8cca824b0e4424341179fce2e2a086cf5301ad04165778c9681cf))) (q (q (ReplayFast.packedGroup 6 0x46035800d006a0f2c008804d00de02e404f89790ca225e41b38286809b00440c4806b001a00d41e5862f037202e431f866f009a14a41b5917108d902e605c89648373062400680350796249404f89688313003401a8045007e0f2c0c481b90a8a20c20dcc045007e06e44218964837344741e6418980d6003401a83cb008a00fc2108011013e210c05cc6310cb60114021898708fa3a9c79480b9051600b433d40b98cb6010c01f8faf04fe26241b590250b5247e204fc00d006a0f2c0168993001a00d4022803f106214a41e5847303860f642108011048a18c40f5804305160a5413f836b0312481473888a308d6045441b82e71e02503c12d85c51d2500460068035079600fc0f58053008a010c0088057054e027c7658291134e22dc23582e680d7003401a83cb00a60114021803f00ae02e40dc806b054e10ec7658291038e269c45b90190716231a035c00d006a02e40dc806b054a011401f83f9133e14ec418406b801a00d405c83cb037206dc53385770ae612e4294836f00d50e2e29d843e854b011401f897f139227ac891852908ca20c44cf41b9854a0f2c01f81eb008a010c0dc8c7912f218c41c5828b1f5e269c13f8a1b13320dac812847311463ca441b8463281d0e2e32d838b1332264c4328f5312850e2e31f83f9009a14a44f1836b07162702152c3cb00a6004400b805700b20a9c04f843b1d960a440e388e121b60ecc62540b9801a00d41e58053002e015c02c80b908e20a9c7658291054a52a44704471801a02e4210803f03d631e49c3809d0893266412ac25505cd06e621d8c79148d02e60068035079600fc022870901721e7c4cf88310a5210ec88e81b88877014c02b82a711ce0a4476543cd80a6011401f8057054e3b2c148879f116d0b9e022803f187a37b2152c05300ae10ec1e69403013a1dfa05cd383008a003401a83cb007e07ac2a5842101721f644c2800d054902e679c8f2f124a0f5405c848310061d9417343f98a7218fa1e5c3cb1452014c0228043002a00fc02b81eb177a31e486d890f054e234c0f48a0503b23a447498449134e26321e5ca2f008a004c0088015002e00fc03785e1106204ac2a289d8854b011401f853f10610a1e3c0871c809b011401f82870fdd00d60268035054a011401f84d7133e0a1c534823b06de24aa152c04d001a3c6201ac00d079600d415243d9807e07ac022804107b10f2e026800d07950f664a28e44879700fc02288310a7e00fc0f58045079620c42a2866919be0a1c53484d50476202c11383d913fa0dbc49d43d987b227ac4738a210c7a19847a843d987b20dbc49a43d9a02e18f40c988ac87973c542248f12809b0034026852918a614a41ec430187f2261a152c2a5146d070e01f81eb008a010c75284491d4d0136022800d007e0134037899f106207ac0208189032a39c4652853f038611247238e530eea248a0e1c055008a010402c8e451e5239440e1850f1e550a9601f81eb00aa011402b8335063a0a92037c5490c7d0136006806f06d618fc3a8803f008a01342de9539082e0c041e5446d93ba25d47bb8fcd0e521b6c58d43cb879628dc4dc89dd224625d21e5d1830dba228444f883502ae1bc41e5846d12ce3ddc4d0446d8a7a546a1e5c97913c640d44e04301807e0114026804300ae016486d90230bd901be006806f0c86514c01a8991130623e466b835f249e24aa01ac00d0c86514c86d803f03d6011401a84491e5d00d6238801700b20ed48208f1d1d260114794803f03d6010c02b80590bda3cf4231803480df003401f81eb0086010403783cb08da112472383011d4d11b60228043008233a2231c4490b523a9a1e5c03f03d601540228057066a0a9677684491dcd01be1b589911332460c44f8f871ea2337c45b400d88c60f2c231846d0e6a118c03784bd001a0a9226bc2872a710a9615284d5808600fc3348288854b01643c084e30a52010c00a8017007e015c30e880b0a8a135c1b2836703d209fc348931f079a139426a82a489cb4eec1b884c089c70d7c26bc781127100360378463097a14a41b5800d06be44bc02c80450086005c26a89c911fa1e2c36e8729114220d427787810b7a4d6c2db83b1135642d486689a889ab130436e8729114220d4269c31d0e25003625e912f00190a964e48967135624cc45f82a51341003625e806f08c600340098055021206240ca816e801b0154029801300ae01641b28367021206240ca816d001a1d44294854506d6340433486e109a613548c187b912c5135645088a7106a1d2c27785bd254e0a2c53544d3924223f447c89a3120911b623684bd88c61ce2236ca3708da2854238c665101511b651f8463058a1b8c236899113722fd47b389dc88db28fc32f86e308c60b14022803f0ea254e44ba841713ba2b844dc44638a7e01ba21ec1d310ca00ca0dcca4713d61ea44e4406f837210f4022803f00dd10fe01f8041036e233a21ec03f008a11944cc843d130e10fc8258984887f00fc0228465133e00fc02084d30ad2068409b8145049224aa21ec54b07b10fe62968f67130906e60dc83d9808a010402a80590a1e136a0dcc03f008a119402980570e5e14dc27c8569094a4464153827907b2198c0dc85d907f20dec1be843d052234bc46d443d9a5e07da1fcc045007e10f476243d9808a010c4c8898d116e) (ReplayFast.packedGroup 6 0x2ac4121c137003702749458367238e05c40b9801b037a0422054c703044a301c521952f07fa056429880a9036e02741b3952c84734eec0f5c3231156070c0718b7727264a2c53141e98f9607a40f582318c9e2fbc5578b0f06be4d6c90486bb292107ae3278bef011e03349c98a9a83d31f2c14881e900ae2a6a0f4c2910c9e2fbc02b84c3149a172c19181c786e222ba0e1cbcf038e2f24371865f06e20d2411e837514ce4f440e141c7979e0bdc5a78bcb0dba0dc411e806b06ea2eec9e887270cc6070e1e08bcc8373196c21e41958dba0dbc15683230f3620e49cb93a702a604843ee887d03ae0dfc27780c10ba21e620c4c0e315350566623835d20aa0d7c622835716160d6c5488c4305560c5c7a886e1084a224c3e691db22f60dc46234153855a0dbc20c908680af015c06641138a7a00be1e7802e814f11bc7a98d190ad9001600280a6819b00140664107800a149206cc0050bc9034e00288708173001413140af800a0a82052c0050545027e0028298811300141fb4071800a1232004c005001101be0028242801f0014007406b800a02ba02cc005057d000e002800280af00140834055800a092a029c005097d0116002892e8087001411c4041800a244a01fc005120d008600283c6802f00140104015a3b60e42009d48b1ea1004632d8cf0801b034c2aa4005802214fc01f800d00220014022804109b6159c0d040118022010c002806b0026038c00b801511b5005e0088045007e41fca7580a50e22195c331828b114e3f5c17c86270a52054c180401380a6004c1ba89328027014c021806f00260dd4476401380ae0154021806f065a004c084801700b20c5c03887cb076a45a2038c31700a60014021806b00ae0154037832d00260424008800d002e016449d84b90c063bbc49a83b1086a08c40b64053800a010c035805700aa01bc1968ef700a623b418b8eda80a70044021800500ae0154037832d01c6014c1b38ecd0079014e00880e311b6004483f8711114e0be429492768087010c0088371146e0224071837512b5010e0088fe700850136071803c808700441b8805700aa013419b80110e6a01140218053007a1b7420487fd275a3a8477386f3121e16f42d485b71215014e008803f0e6a07ac02b8055009a0cdc00280410e1e223444c8f530e96014c4a983750111014e19191831c9e38ec8e18380809b0134038800d00a6010c01f805906d60a2426a809e80e301c4334800d00a6016404fc66f095101c60268005002200347eb828b18f6027c03880a51fce2382052c6e5007e010483f906b0e2206ac45394870341027e01f81eb001a014c02c8245053a11ac25584a9013a33dc112407180e2256c008800d00a601140218057115a0a9c63b8693113e16dc06b404d84660132044c0550086010402b8735066a0c12026c07100220224026895a8113022411380710022035c44f8f7b18ee20ec45640898c3a202a038c00522b101be037800c802b003400a8057223231e41b3865125de335434a868323ca426a037cbbd287a10dc3448d38809b038c51b4005800a14fc0a28147000a14a409b801100de01c402689351ef2278a026c529009a256c41e8302809b0dbc508882b0a920132038c9cd127609244fb406f800a06540be800d00aa014c02c85490f0201bc25183f51f4101be006805500a60114020805700b24d5c3c084a9094650f47d0832d0d2a22ca002c00503560564035817b008a00fc02080891c563c5c71f8f111c1601c405a80d90226113c8e080a480d70dc40084005808a01040a280050972136a002c147026e4f5c1b5801100d61c44453800500de06244e689e3204a3de40dc89d280df001438888990fae20ac008800d008a00fc037908d093201344f1902112d10136187804c80df152c0028711113201bc399809e80df278c7e989d8800b0034022804100de13f4002857080df1c444538011001a02e44e6902513a606e49028f4300de27620dcc0430a5e408c4c240b98e22229c3eb882b00860c3c05c852d130e408c81289ec81731c4445387d710560e5a035d3d706d602e403580110dca038c15983450c120b8c29682c483130dac12489f71446270205cc0112186215448288c723c63f9c4f1406b8a9601ac04fc011007e01040f58e791e86392405b8531022a2f12026c24913310016029804d0e362ae4002406b801a011402084fc8023004413c8011001a01ac510873900df0114021868f0b6d01ae51f89fd00220034021803f0e6a1ce434a86830d1e54244e48015002e015c02c88e700d6283c7f190b503d250f41d8406b8dbe17040dd921312fe50f4490404d8aba1292008c9c900222ef42608a3e8023004429f8a47009a2724008800d008a00fc02081eb087e06844f5813703c225fc244899f1e5e113c7a1404d836e004201ac637058500460088055006a4d8c79f403593fa272427d8a3e8023011402185b907e22882006c00d006a0044037899f00d627f41e584791e710046035800d006a0f2c022803f031200443cf804d013e02e44c289870326299c49540b98022003401a83cb0312013404f809d007e108412a81ea813f18bc0298057054e0f347658291202e231a026c01100d6003401a83cb00a6015c026809d054e3b2c14888e10f023e82026c03f008a00443cf8421001a07ac02c8ce70891)) (q (ReplayFast.packedGroup 6 0x92400f81ef0f3a0d7c0f88bb727022eca0f8c1d9036e27e472c41dd84560ab41d183e717b6211c42083772021007e86d83652096092400f8c93164e32149c08c96803f436c1248fa10d761acc1b28009003e07c40db8571217e13e412a81dd080a30e458493811869077686d824906ca0d7c0db90bf156e216c0ee879c84ab3314660923f119232ea125c4af04560ab41a187d71056146a0f8d0db06ca0d7c0048a7315d22e945db832327022ecc0f88249aa0a05a446841f197022e945748a7316be0edc1d18a1d03e23b8a030c40100c1005600a910a848700245544201a4ca3d420f4c643152e1cbc838822321b613cc08992b083cb1b9437e85fd05f61c520e3cfd50995002632884370011048629e84ec8013299c0e3800880373d2496c81fa8013006c004867106ce11dc63c9377000e154c62d8c6d0b960c8c9cc40618c62196c296847d128e28442499195024201820a6c87b1421048641587ff02420f9428381af0a325154045c659103501768ae830d0a29006e045805d06ce006c5c58b7d038e11dc9bb8ba1029a1acc0f285290a622db49c3838d16b5079602e801b0ca2022c5c5937717422df4004836703d22d6c0f2903483d3017400d808b1716071c23b800926ee2e845be84af270e2db420288250012196c37e88a3113e16cc0ab8227048614720e3c0090ce23e6200dc01b001219c47cb401b80ba00f4156808b0012196c1b3854b06de006c0db832f19fe4bec1e48d2728ba398200dd377001219c41b3801b0a62071c603806b173a179c197878b1da9071e01e82ad06de12bc0a0c6e50d61006e1b7803d06ce4ddc2a582ad0012196c32892051972077c450889f114e04dc41b88110f863dec3a58951044e17ec00d814101f227a20a0c2d305ae0c7c19081cf0052097c14586790cf60e0c1f180c3263628244b9885f136d023e5aa924f15e1017602e808ba2321ae4004867124ae3e5a02ec0090cb60d9c328808b02b205042bc862d0b96023c0e388a320ca20dc4f8859328c201720e3d3bb250d0506045937701c62dda045c00906ce19449bb814104020c8c0e383710402493c00485c3036a16f43288367011605340f486b90d6612bc9bb86dd0cb63fa41f5889f09f2055c8b68b670a62101463a851d16aa04dc04e817305063f0427842018ca20d9c00481e926ee038c56f41e984660dc48b741418dba196c0a0862d0b96038c56d83230466485490d924c82832e149278b1c81171b7432d867108ee1ce4a8d871515c214b47fb8fa50a3e285a004c00900560d9c0f481f723c64ddc63c8b8722ee056c0a686b924ae092c045800904920504015836703d2478c9bb8c79170e45dc0a681f702b612bc29486b924ae1bf4359832f0836493c1918b9f1a5615e49c385f50402507c08493da81170024015836703d207dc8f1937718f22e1c8bb815b029a1ae492b86dd0dfa022c20d84af249e2e7c1b882570fc9092e590924f17110926004802b06ce07a48f18c79170e45dc0a681b702de3f0412481b70a7e32d4197862284931ae492b81f7036e14a40d080b116ca34aa0f4c00908ed056e4d689b1162631540ca8b7a80570d9c290847680133e641b38f67001200ac0ad879d287a126c0828313193212bc0f491fb198907a62a5951b05b60e8c8dc415b858e4fa4197942280570d9c328870302b600ac219879d03d208e62608c9680571b4c332859921360a74015914683d30b1c25786ff09823344373857b053a44b4119920082b7299c64c40099f323d9c00481e906de056c1b38651049208e401e860319fe08cc14e86e504be073c0a9423986ce1c0ca1e8557128e10cc11c424986de460c4528749088616f42a5951b0aaa11bc334829d254d08e68fd8c8083d3056c296852f19f20d9c333823321360a740358ccd22a900267b38f9906ce19440f4852d0a5e08e45c58009182908e61b8815b0a96546c5338c8f063a34bc32f823180d606d20f4cf991ece056c2a581e914ce2e2ca8d913683d71b748c1919b0e2507a67cc8f6702b60d9c32884af03d21c9c1a3800906d6251c1a8831d0e2907a67cc8f6702b60d9c0f48371128e28445ad882b1f6653645b641e9895e1bf42a586dd2a36053c38a900f08ae00342fe83150646203443e837905521344266894701f228cc17988ea82b70d9c0ac81eb046207a411c849b0a5a0d9c12287030cd2426c14e843323ca2ddc0e78637063a15f40ad81b500d62d8211cc52d06ce19a4533909b053a47940e78ad911960c8c9dd918311421f0c3e682d523b6213a118c1eb14ce2df20f5c15929a21ee417b91e306de284441594390d4e0d9c01e866921360a748f281cf0f16054a0f4d1bb038500260a282370011056e331815b04c103b639c8ff6815303b4084408f8386023c05486710e72193ca1e94af21b607a41d68ad927022dda0f4c671011e1ce40e18c79295e50f40548a63149a0dbc0f540a98ce21ce40548c79153502a632794af075a2df2047c1c3011e2f440f4803d295e02a20f4c1c3011e436c5e8864f03d20a441d6823101522b620f4c1c3011e52bc0e1808f015231e411c408f838607a4054808f049208e48f18ad906de08cc327928b06ce52ea124c64f075a0e7a11cd43d1499023e327808f16fa478c1d68a9a8153070c32d864f04722df41d68a9b058e08cc0548c5f0dc6) (q (ReplayFast.packedGroup 6 0x20643f4853508ea28f49964095801200c2045c0090af22f3c257858f0b1a2ff47e888931022132c15686ff095e1e5c028c6eb17f5002e12482ad006200ac2bc86ff00a217ec04a800b179e12bc3cb800917fa3f4444987c303f1002e04a8fcb00a208b411786090bf609241568031048a00ac2c4808b138e270c0249021112a224c83287c30b2a0b5c168839b0236002c059c0df01b6146a005c00b25a9022e2bc86ff095e0e8c5d688e9230e150c3cb81c710921bac3ff8815084e096c05f808b1a4101462c48051095e070c092888d0165049602884af038618dc4e189c7096e12d412482ad0b123e74024834f1fa20d0c449813b0f86421c16b811b02021dbc39e82fd0ead014612482ad0af21bfc04a80510f2d025601885891082223404a9187016740840244095a07202460048bfc80a3092415680311f3a01440048bfd0c6a0cf47e8889305fe1f0c84340518db600ac2c485790dfe100431b901b0b4a014402483a3175a461c2a18b57168221241f287ff084e02fc339844b024901260248c6e80a318dc37f85790802406c32b82491f960ab401585bd2042146c0a18895112604e409d90650f86461c2ca82d705a2271c631839b023604042da876f03e6071439e4031805609242c485790dfe02cc22e84af006225f44bd8a7f16be18e40ec82ad0456024411490a9049a094410880fb00a2025407e875f05ae4adc3e287bf027241947ce87970b2a48841ce8741060e1d5a114c2ad03b212bc3d887c3158a07e616886ed17f503ee11582ad03b218e425787530ebe03ec12887b10f5a1f0c5628f9d05a207be17f922081f7014404a40918ba22fea028c0730816092a018c58901661174257802b049215e437f84010c6e0e8c0f7854b03f2076401883e70a862d5c5a0884110920094048852909f21ffc40a842704b611bc11480fb00a211bc4b08263045619cc80d40fb8b9e098a028c3e71092205442f80fb04b618dc20083a30ffe109c25781d916820f942a1809111d201cc012884116ae15e43de80510f061fdc12a84870cea09845ed42299772291415686ef108d07e60598a730b1211741de8ad083df16f40f78ab503f22a3c8b68bf283df18dc0ec8bad03ba2e6a059c0b317f613045e740b3849202cc54f905718de078e0ec8f5102e7224c3e191c4816700ac12480b302e615e49e988e91576209c40881e310bd05ce05982490056238c47280e515a60d7c2c4813723ee07bc74383a3095e18dc200857902e610b43fd881110be132c0f1c2cd05da1bac5684173826e238c47280e515a60d7c1d18637080202340f184270ff6204442f80f902e5078e03981d706720f8c05f80930ebe1d6c3a98783064203f412d88170f8e0b4c158813c81cb0e8c31b84011fa2078444a889320ca3fe44089187085a4d2412d81d700e60f8c05f900a816709240ec93ff07cd00ae059802b0c5a09240728841111a2a1c53f817580123f445fe40e5816609245e784af045102ce01580e511e216ec20080b3017e11f444488411f964f4c239817507524b420bac0e5049200ac9c084af0b7640a420080b308fa0f844448849102a096c239850903c62062072c02b0492162402480e518c631bc6178c6c818b14f406240e58b120124637862d1fa2225441b940f00d6302a062c1131e8100ae124802b038618dc0728c6f13fe3f4444a9065276a16440e781d503ae0e6c0e18fd1111a3e747e588930f8622547fc8c69153e191c4e189c7053a05d45c08233280e097c04681690a4e4eec1568951046a08bc09c800b0e7e1dcc3db82791cba031414b4279a6c2131c169417586b64e7a072c02b0b12012682b800908b900ae0728049049200ac5fe863502ea2fec7e88323112616ac41a86a909dd05d61248bfd0c6a09e4264817484f3116c5fd402b8a962fdc3218b87005652ac53f834d16bd039602484af049203940048a7f150e2104114cbfb0af21bfc91640e581ca2ff4257909d22c6224c4088835099a0b3c37c8bfa81cb546c5fd4049895e09242bc86ff08020e8c31b88f10b76222481480b3108221241f0854d1f9620549e9885f04b601cc07d804913f608a440f8504809309244448849102a217c07d88f110823f2c9e98073074612bc12d882f112616ec81484010166153423783e109f214a405f80250c6e15e437f804901ca3d441318a45045241843c4825484c72e1c2b640e59112212440a88f110823f2c9e984af04b616ec8148401016615341f080bf004a4b443af8753145a239401580e51489012612488891092205442f80fb11e221047e593d300e60e8c25785bb20521004059854d07c202fc01286370af21bfc02482290f12098c968875f0ec61fdc243844b088e04f480d8795045a1d02131c6ff0af212bc20083a30c6e23c42dd824901662224420884920520f842a688151f964f4c039885f01f601241148789017e09542a683e102490986115813c84ab3f2c9e984010dfe0952114c0bf004a1fd43b084870126112c223901b0f2a08a40054255889604f4115901a84932be412a86370491096e25783a310be04742654257970e190c34b42559632095457c8b2f03f22c242578589205216f48b689b284ab2c64a8d803c84932c641d184010aa606dc0f88529206a17dc41484f91ff24f8c2bb41f18ae215cc27c846f0069007e1b290db0012) (ReplayFast.packedGroup 6 0x162424c86450872500c00c888f0c26088c05780c9146a059434540c98c8a50042868106815f0da40b184b28033103c3228019093219c4397922b1fee095c44786b90d7605a40b58163044648c42bb9401256202bc0e6812901ee005a048c58900ea007c005802b012a02fc04d8399250a3ef4048872f0c8a52ac046879d0c8a34dc3818f4f10961ed468782270cd207b2048c499000e02445a58b0914ba14cc79c84471e5d024600384af0122132c27c81b7146902fe0058075003e00ac2c4800711a10256005801f0b1201d401580091e964402048c813102241944498f4f213a2b4a03ac00b003e1cc4015800b084201d44d28091017e1e740ec84af0dfe03340558829104e03243d98977064628f45db809508bd03364ce899b187200dc5b840c983b215e4414882720ca1f0c7a782d905a2421c26486a905962eda05fc35f27d23642048c00909822b4203ac02b003e002c03a8091213a30ea048c00b0056007c03a909d0056007c257800b0dfe2d2c65980ab104e20b43e18711012203cc0188b4b05562b4c5dc81ef22bd024605f8b4a80eb12bc4468fcb0122224c3e1807501922a3c04e80cd039e039614e8233280d03360668b71062e421a064c4af111a3f2c04888930f863d2455a80bf813a0a741199473280d024659780ab161101d6449888d1f3a3f2c3e184af01223d24a168b2f026e0764259807517350246449888d1f3a1f0c2578b0903b200c45b88075958a488417f9086806f076431c80bf2795007e01b801f0016193c015835f295e001c657401f806e1e7400f8bb3001229cc9c08bb6806f1e7400f802b001601d45d9862d012203245dc809d05be101401b40c9977218b453989ff05be16f42df8405036a45b45b8409197722ecc316809114e627fc2e58bb6812304dc5dc8bb30ca602747e98893111a20447e58091006f2dc49c38737006d02461848b9b000e06dca46809080eb002c066879d005601d40f18acd01922b4203ac79d19b200ac25785790dfe01d2064c4af0af21bfc0d34075834e336a028c6ff080a0fea00fc0510056002c0648075003d022e0358ac680eb0a44072401f801600ac028808b00ea2d2c0648a5d056618b401584af0dfe007c597907f0faa1f4c41b913d03f62cfc0358b08803f00ac00580071fee14fc00f407580a201d4072c3391a6d01d6156800b0056014406484af0b12076447d87b1105e20443e18f4f05ae132403a800716d101d6210858901ca01d4076873681cb00ec7648f8f1d2903262c48421168a2b345508a2d145618e405f93cb03ed02fe15680950167457c60687be812b0a3c146863906ee0c8491080fb0faa0e84998408b86721c241b4808b000e3c22045c3390e120da439b8f0880eb162476580c91f1e088c1108e891e1a3b5c2e5858f099e0b3c01e4051801600ac045863500ea014418489a480a3002c045802b0c6a01d40048737013a00dc32982331fa2224c3e188990e96014458440759fa222347ce8fcb1126204404e8653036e4e1c003809101f205b409b8075285a0ab45844091895e133426784f9073215c4220852907fa3d62045c00906720ee201bc245088a00da03ad44b05bd00de11280b119ee00dc688402b80563262028c36d062e5202015cb1920ae31bc01581e3153d00c60a284b280570334005c0290386002c5c0803100560924155905718de18dc20089c7062e16ac20a88951126223444c8ff90f863f2c3a582d1252602cc0e781d7085a109c1f180bf00a231a433a9089070d014604682370c8e419a014c249005212bc1d1802b0062014403a84cb099e0d6c11b800908021bfc04885cb0dd6022c832940d230e191c16688cd19b10246018800919b60924014802b0062014403a898f048a28f4072408b8af20aac3d5407586b608dc00483a30c6e100425785bd0af21bfc409880d102241947fc940d1f96224c8c391850c1a4f4c0e7808d026e0974865861105521b0c3cb826f0b6a1b9c8108cd280a300a412480310012002c5dc802b12ba09144b080e4805300c401582490052163c2c5800917fa05cc7e84029806200ac12480291022224c0ba8635012100a60048bfd0c6a27bc0048bfd0c6a12bc26784cb0af20b347e8889300a20bb2005c0310056002c2c6808b111a05d4045888d101a1fe4015800b0b1e09240eb858d00520ab401882450b1210048108049095e461412d84cb084e02fc1f280950e9e1d74968809300ea129a04ac0091489022e015800b0b1e09240ea858d005200c412285891f96022c2008095138e03f4024902110423e6c44a8139027612d408d40fd812a271c124802b0062002c0458f9d0b1e07542c68029055a09142c485790dfe03f43cb84b5096e144c0248401055a40841a18895045e046e7fc8741084e10b43af80bf012503f64e384011f961a9c02490210a36225409c813b1ff2109c21683e3017e046c9684095812a092401580310016022c7e593d3027604e415685790dfe12bc3cb90350802163c0ea858d0052091407e803509960f8c40988111ff2224c8c29021017e4b44522811b8ebe1f9c3a08759088e169c1e240fd849200ac156800b0b1a163c018808b1f9640d42bc86ff095e1e5c04a84010dd603f42138ff9112a408466d40fd80560f94124800b03ae00a4156811b01fa096c09188170f8e0b4a08dc54d0a12))))) (q (q (q (ReplayFast.packedGroup 6 0x2b7c0488b0082b7001c0d681c48273056c0fb407b800e321c03d813900a6001c5de80090472117203dc07b0273001c1af8145167901ee0038c8700d201ec331865b00a606e409c81f5164231fc4eb89d5032906e60038159036e544c60a8b63249e2bf203dc007177a01ea079c1f708462f5203dc1ed06de014c03d81f50dba3fa4450889f106a3dec0798009041e2c745908a4f0b9606e2107c6dd09de17c412d41f580a6001c643836f001200f40fb8c81272a2aa203dc1ed00a6001c03d80f302b20024554803d19020d340ee85bd185a2f5203dc007190e0dbc36e8fe9113e3dec029800702b2493c0048b1d149e240c47f81b7045618e442a9513067a474457e82b7057201ec9be41ed80a6001c03480f315b62e140048a650272190c65f8b8b0d661b741919213222616f40da86690d3216d413783711a1504e6079813915b62e145c493810012299209ccb8b01e7001c6434069800e2ef2029d0db000f415c02980071931019e275833110cd014e397806903ee014c0338365272600f2019c2910cb6228c45388370e96535ca35803280a7014c033800900d20d7c53740539ece1cbc0348009041e07dc149828b00ce014c079836f0e321c5c32d87031552087c53d8631080248a4113822f045a1b947f588a311423fe440088370f9a1b6401e8ab1027207b42d181f51a2a45520faca7b0802196c5458c9d0a62114c123864c83db2354561866d03da1ab40f981f5047e45541c4841e843f01a439781f700ce002402980f306de435c9f98a8b137e228436c803d055a1b941768a9a841f1cbc03481f700ce014c07980090cb6498446c88d506de196c2a585fb056a1f74432810387060dfc33c867b023e083c27440f386de1c6432d822b03a6108c1d6831123a61eb443289730faa086a029c72f00d207dc32d94eb050e03cc004872f00d207dc61f836f00ce1c6432d8aa90dca498415a81650536089c43281370206087c33d866d193a10440294287801201a4079872f03ee0a440a1d04b155103ce1b7806721ae1cbc03481f70a9603cc14a88250dca0acc15a816511421efc09c8365007a102430d82ed25e60b4a079c0690e5e07dc033865b25f60e9a033c72f00d207dc07990550cb64e4c01e8437287a2094451889f106e3deca6b907f08de019c2a080b1101103ce004872f2512130c2bc806903ee1bf441286e51142227c079803d153610dc30a8ba914de0acc7df93cd095a495c55440f38e5e01a40fb882511421b94004928909861bf407984ad24ae2aa42578a9a80d30024143872f028601a43dc928909861b7418e8371233a2b0414c8a57053e16f4277887d1ea61f247f486ad0cc607cc8118a88853f0dc418e919d15821b7414f88a11fd2198c8b68a88853f0dc418e919d15821f3443a86ac85333eec53642878012050c944806909860c74177414386ca050a13fc5c90369050e3dc80690e5e050c1af809682870d7c38c871700d2050c41288a106e20c8c455929104c5050e0048a48812f0024536406980d20d7c82a8069863a0a1c6c882870f721cbc02f831d06e209fc8ce81b500ca4d6c034806b028501a604b83710dba412c5c48b9100d10a1e3dc872f00be09fc38c843705070dc418e894d12922b8c841838f0ba61efc3e187c71ea61f84443830321d60e045d7828f01d109fe3dc872f00be0dc45cf86490da609fc571929111420c0c8128231028509fe3dc872f00be1b645cf427986de0d4a138c6dd0cb6172c20e8b79105e4194294886909fd09b67f588ab2412487c24e9459064a0c9a131c0090985098642e872884b72a9c6838aa884af10044ca81e084ab08ac20286fd24420cc4388889f0ab5094e20084af05be3f4409b889511263fe4408842b0c161332128c371063a34ba126c66310d9092e00381c2829701940a54249aa36076211bc0e316c108d60fd834b14ed076636e852d00de12bc38a82a9201e0c54179880d2831029e2e5865b083a076442080a7107d08a626180011559088e0008cc4844316bc509402980523312092c1d9024907e65298bd483df0b14696878e82631b74296854b095e2fd4a8d8715201e115c0068379026107a639c8f088263251c09841e38b7a198c2988cb683af02949df40638ce2018a0eacc93000233020e6c65304d9071e61583b8835b190ca558ad521b606b457841c58012292c5798f0906be50ac56a41ad8e5e32fc5de86b906de06b492b8aec835b1cbc5de8009149607a431c822b15d61014921408f811e2f92005c00b17d1069e29f8574805f0f3c0179356831306dc2cf417986d23c220bac18914c505ce372857e82cb0dcc1e441438a2e34aa05cc6c90171020630a808082770dc42334129836e0efa092c6371759048e0328178823720bc164406f8dfe17f2010c02100dd01b60368cce820f0dc41dc40fd8d7a1b1c27840fb8ce22ce2040c61d04a6020207bc65b0cba30ea015c02b18b503b622a94d8819b1c6c86d8651098503261ff865d0c623fe44008837108a10ac851824703f502fe19081ad070102be7b48d26812b0dbc19188ae81230dbc115905280eb13bc8689020803f2cdc86d8b4a8033331486d8cda80031624005802b003e191403a8019243a4a1400384990c8a1034a9c86670e1a40fc0008271053e0fcc35e8e24803302540058075003e00ac05f8091000e) (ReplayFast.packedGroup 6 0x3d9401a864900ca3d9c082837118821b940e99025101a21f444f89cb1ef61abc19e40359ece2e2c64b8c890cbe53aa011cf67006a08ac01186a70d5e04141b88ce303f20244a63833d19f220bc3888889114e16f4812916d1882322201acb8b16a22e145c7898b0d5606ec0978b6280470d947b3822b1b3213d4082401f8002001c44d9427000b3d9c00f8aed164e00f47b3898b15fa001468e401f803e3d9c00a800b02a63d9c00a80231eca322413c8c968047001c39c401f9ece00540058fa506be2e2c00f80f3192d007e7b3801520fe1c44453800b1eca322433b8c9680030004032800709cd000600f80010196007c0008023007a07944a340018f3a008c00f8125095e1bfc0008643002a002466286d3006a33442bd91430dce1f4c896907f039e03b406f823a8003005400081f6800b0d7c0024001819a0a4400081b900a6415c5d240cd803e008c066819520ae2ba2066c0150f9606545db4023a0ae008c098800712da0d941898249019904c6003896d007a23bc4798ad52a362be4257852d06de1b740988715001a115c5118a0d06520cac24082f48047001c44d81d5095e008c003835f03d1008e00a81dd17da07140118bfa83bb00545fd865f0a5a2af20eac1d5002a03320edc52d03b50756003889a838b0054163800900522f920dcc001166d06b654a8b5e832b08ac14887470f9e1f540e788371fc616f433f415b9ece2e3a0a9d0571715050623c845308a208d4992410181b63f0c080413986f63b2a08dcb7d002a2b62076cae9002a2eda033c7010cba08ac03340df8b3616842f193f0806b1b4c3248034819b2d6c059c55717f5029e11587010cba11e414894d70c66219c4378f7b0f5e0cc43a58855067a4f3c1ff8403080e0e0c15c82b72906118204bc32f1de632f47a1409582ce3c22047c36b1cf222041bc93fb1de501ee733837d1da101a633881e880a70c5c19d404986e64db47be87e4806b10bc2d894a080531ba4217401580521b740048323002a0ab4927879b10720dbc0a993a70d62073c3df87dd10fa0b4c1bf84ef01be030410885bd26c24bcc7f187730a9e1eec3d282971156130a00ad05700523d9c003803500920c8c1558371060607ac45087c30f9a0052024cd29147500d60148323000e0aac1b8806b036a197c81282511a4e2284a8d91db0f86442a014c323000e00a401586e10e2500ae59580348053415c01587b910fe1f040148399101e3d9c0038b8f170200dea8d8680805300a419191ff23bd00ae19180070d520ab401a8713055a00ac01ad057170100ae43f880f0d5e00a43698009058e001ca8d84cb0732331c2a3814517ad00a67b382c70016009e260802a803f001c23b4019800e1b4c86d82150e71002e005905717162e145c7800717060c8c36e800914ca0dc4250915f0f7e1f0c3e38f530fc2221c18183810a9e3d6a005c00b00320ab467f80b28033002c0038c71190200642098c851072153c3d2401986de3212005c2630486002455688c5118206542e58094800f002c0038011836e14fc2b9400ba0ae0024034800b093201ec02987090022000402482db005100460058491093211bc03d80530022006400f8b7716aa33f45b3401f80a601ec237801f00161264248801100321b7467d8069293e1acc37f80070af2009c0e181ad0d42297a013c02721722d82013c5310cc603b436b8ad914c6228c1918d131002444c2de8451036a0eec872401996b62e845b680ed16f900460058491093211bc034807b00a60dbc008803d0032009c53d8bbf0c72198c12a4027804e2a6c0768a8a804f07740488c0680332f94261809118490046034800b0922126433880530022130c00c81c30122300a00cd24f0372023a008c053293e01a40038011249e42e40ad401186de070c008939701222bea008c8bd11720654526400b80d201ec02980070a96002c3278011005604e40fa836f075a00d445e84c31172293454d86a704d90046034800700a601ec00584890a2200440ea81f7004e2e7c1418096802301ec2578069000e014c005848908de1c2461f8019006a00dc36e80a709862d9c14885310021029e36e84af0dfe172ca98886910ce046c0ab94d915ad00de01e939314dd00d6029864f00d211bc1b783ad0986487c01e82ad0281006600082db0031009e1b7924f157e2c0c5998a57080a18e411591d08017527c00580271e41002e23781ed0016023c01b8c3f006a089c2b38b5b15aa029c52f403783ee2d649278af2804f11bc0f68511074600dc0ea81f7004e2cca01bc4c305223b2c82784091de5007e03480070a961c7c00f8fc102c2059c0b58e791bde39245d58e54806b002c0478227043d009e9278b9e803f001c38f835f00a601ec2888069197e001c38d86511f4211bc38481ed004e00040ea82290052007c14883231d96413c779402780a601ec034846f000e3e8465f871b0ca207b4a4f8027038a159c2ae84f9006a07dc1f681f114f225bc5ac803715e500d6029807b00d211bc0038fa1197e1c6c32881ed038a159c2ae84f9041e089c01a84230199089e1b7808f243e00f49ca8a7a841f001c38d86510c563e84034807b00a6083c0f8821f95aa297c1388b5a841f196c1288ba083db070c015813903da07d656c8b7d16ee4e0453141ed86de108c261921f1535071600381888373)) (q (ReplayFast.packedGroup 6 0x16f42b881ab054a12645e9838102a21162152c69f05160e1c7d4870e853322644538f8084ff0a8454f4257836e548a10ec5290c7612bc12b409f8a1a142c04f417788d637ba0a5c63129110486101946682130a640ac40eb82da05c40a5810881bf20dc3d982910c1217fc202840b279e535c402900880bf2d7c06f92c100be2d540bb8b5f16b22d6c18e8371233a06d40148b5b00be2d5406f8b530a02070a02fcb5b01be048452f863d01d601945af81770dca0dc47a8805f0e1652fc44a8b59036a180432b87b30bbe3ab448f8491047d048607580df16be45042de86b50b922d642ef81b481d72d7c06f86e501d62d64317865b21ce0dc45af40eb81d6297c10e8b5315aa037c0bb8b5f0cce124409d828b074a451c2de827e81d708745a98ad501be05dc7a888930f8620d415d937b175e073c2de84f901d62d6432093270b3a1acc35c930b024103ae0758176843b2b5418c8b5f01be1b942a5821d14be3d4444988350e26070a10ec21d16b2037c9608b5e843b070c5af80df02ee1b945288b510e0a105c10e417796be1b945a682a5036a05dc5a9852f1f9a228441a81c309a62d6a0bbc1c3169a2d7c37280df1ed605da152cb4d054a2d6406f8b5f0cc61b941538b530a5e257c39285f90c6a18f44518b5514be20042ef94f719c2039a153c0df16be1b948258b511ed6070a152cb5f0cc61b9406f862f21e6257c2988b5302ef412c5a8411d8556519204bc23f1e110256724808f812a3cfc0478f19030206340cb859f1cf2395470d82c5016e546c50c8e2f012e0f841f283d71e723d1479788831d960df47798ca91e11025e40e8e78811f025408782c1011d02562a58f3f054e060c0bb818102fe395478c8e1b00ee0254717811d055e13ec15882a5058e025a158c33906de34d2157c36d02010a9e0878c010336023c78c42a581b63f0ca1742a3856604920e4c6fb2285000600081c8838f00040e3406d800201b207bc00101ed0a860008936853f000448e429980020f4a093c001024d0a4e0008c28850f00045fc40f1800203c2141c00118d509e600083b884e30004594426d80022b72131c0010ee1096e0008be684b30004a08425580024282124c001213d091e00090a6848700044cb423f80021cd211cc0010e6508d60008736845f0004522422d80022782114c00113bd089e0008a40844700045b7422180022c1a10fc001198508660008ace8427000461b420f80022ed20fcc001195507d600089f483e300044f941ed80022b9a0f5c00112b107a6000895483cb000464a41dd80022e320edc001191507560008b42838b000463741bb80022cb20dcc001196506560008b9882f3000466d417580022ee20adc0011865054e0008c3a829f00045fe413180023362097c00115a504960008bb08237000460b411980023242089c00106d1041e0008b4a820b000459240ff8002296a079c001178103b60008af681bf00045ae40dd800229f2066c0011555032e0008a8c818b000455940b3800229c2048c001159502160008c8280e300045d1406f8002319a02ec00118c1016e0008b1680a7000454e404d80022dfa023c001181100de00089ba806b123c1ee402b807a00ac01e8085000200f40268ae70dba00d444d904b0a7e06dc68e8f6b15ae00bc0da803727e62b5201bc63b03c23ff4385403580020134573803d0dba29447c88d1c805f00bc089902322da043c2b7821900e100ae57483bd163100a62488023818a408c1e7853d008d007e0008106802b046427b400b800205e2004c001210a333a003c0011a6e216c64c83b90a660412002c2ad239900060038477002a0ce40028001001205d400f8005002a0dbc508882b0a5a00040048007095e251c3968515113e18247bd8951004600f4525864f0015008e003943d06ca09240594015803e00140008009000e415c537801514920d941248a62803f001400080091ece2aa400a8a4f06ca007c82a8a64803f00247b380e3155100660fd8295028100361909436800b00040048ad1002a29741b2905517c10006000802b000200147b381590a5a0064024800c80330004a1e81c31ece000482b800502b200645be93bb0dba006449689310a5a2844396882b1142229c7cd87cd106a1d2c35784b709c243ac89b884f051a0a3c2819314803308ac1b7805b0e5a1abc8e5400da0ae046a002c001000e0d62000c001287a003401e8005095e1bfc0038019003e088c3e58bb7055a44f45db87d31a6a488200fc5a3113612bc29681db04f23f3415882af1146228444f885112ee055c110805c80330014000943d001a00f4003889b0032032c1114019807a002400387cb21b61ce400c802919a206d4156806e8033002436d80190dca3342006c001287a0014003889b0c9e00540058015287a1e72005d51b095e1c540a786dd0a5a01bc226900f001a047c406887d08de030c01b9145099a22741cc83db01ba03fc109901d0ee623dc8214005800e00043278f67287a001400a951b164e002c56d82510cc6096457e400b9ece005419c8d1c800b00247b38007007a325c00587cb21b62e2c39c827900523222000c00711360004002801f06ca001c0118fa50e723d9401a951b00a6056c0da865f04a1014e01183651f4a001c39c8f65006a014c7b381050cbe3102029c22b00460d947d280070e72) (q (ReplayFast.packedGroup 6 0x20d7d22f000106a64618000834741440004045808a00020b7c2070001056e42c800082ab19c411c41498d2600020a1c68f000104ee33480008263199c00041278c8e0002092c6450001048e33885e882430a7400041198d2a0002088c4990001043624a8000820f122c00040f589220002075c49f0001034e019882281a313ec0ec4035829200d2040c625010102e60d4804681471864091409986e2186a037c2391e11015e1b88bd2800300040378c05017204a404c400180ae034405c806f153200040378f0906b62dec0c481f709f2464a02bc0eb017203440378c690002028c2989019000205140db80d300ae1c9c1ad849b06d605bc579829901f21f1c08e40eb817203440378b7b144a028c075836f137d03ae05180010cc614c4037889f01a60dbc7bc88a9026e050ca478b1281a701bc54c40d180de31a433180a30a62000431e860703ed02e6051806f00020d64634852d025626f4602889f1f9a0342051c06f02b2034c04cc06f05d5024625781c880df01bc0488339156d02467f3800080df024409b80010e1e22347e5809901463d4c037854b0172456468f852d0a5e304c4d780d180d603d205ccf5322b20c0c68f40a380de00045c48bb3095e02ac0f3806b16d5024604880998a2e0004387888d1ea6034c1818bb28123000403780910e1e22347a98c93013214bc609806b135e1f4204cc3031925024600081e1095e01bc04887070e1e22347e5915d01564f64294852d07fa2fdc61a8fdf206612ec112821681230004037870f111a3f2c8ae852d176501be23b904b00de06dc0488ab7000204ac7f3870f16d622342a0802f021902460a2800100de3d84a1382a91a3e0dc437293aa80df00046498fe7171201bc5338aa680df00047f38b8902e604a460940498ca6332406884408003000409882351e1201bc1b580a3024a00040fc80991f2204641518a0b0dca0124a63889f01221f347bd836124661d1c0ea860102221ab48bd92fb035e0484491406f83ee00040fc80991f22046411c80b91e3604c42a486dd00de056a05cc0a3024a0dbc09840a3800207e47c8811901461524098815b0dca01be5fa806e8147000439c8099205604c2000c2390a7e04c40fb8001205602667c881190132056c2988130813314a47c8813104c608e40fb81b7005e15c409384f904a1021e14b934f03610156083828303d901060898170807f540c0b6403186ea00fc0a28f610d86299c38386cf006206fc0db853f0346069406380ea807f00fca138259065e08fc779403f828a0dd412080b9007e009c069905514ce509c01881451ec20dd41208087055208f4020805501462bf40b98a4e80ab026458e40418082015404cc303062e09b202acaf120322c02020d269060500fe013905514ce509c01881451ec20dd41208087055208f42948041007e015404c80a386e20c5c09d909d0516224c81d87cd1295026629886f7180501560a28375048214a401f802701a64154533942700623d840438055098605cc607405586ea0104013823d00aa40ec0f986ad212a427202ac28b027500fe11e81bf0e0e00fc02a40418a52009c5339055284e00c40a28f6106ea0904043809901a61b3c361823d037e1c1c19c8155149e0dc4385817301462bf4020803f9fbe00fc346903282ab009c069905514ce509c01881451ec20dd412080870a6202e45808f6105520dd412080b90dca0dc4466832f0eee144c726402794ce05147b080d307a20dd41209427006241540438027015902e611e81bf0e0e01547ef80b10a921a34404407980e601e412740878d861aec1ba8669047a34cc10a8641203e055411d80b9010e0a22136c3711142229c3e6874b06160dfc0f9828b207503ce23e847901e50746333848f07be17320d1c10f034502b6056823f1e120d5c19793e91de502b6a138016804331b40bc904b192e1c3c4468fcb095e224c0108c3921260a4c7848ca115a20d843bb8604804305e437d806b1df2334200bc32f27d2005c6a08ad0802f09141498f0906ae06fc1ba81790266152c51e8a39067200f47a88145036e224c44c8f6104820cbc9f487c30e961aec15491c5023a327c1b18e4f070e457c0e880f901b633bc66284f71be602b413b801700420e24063920f00e6378a12bc5310dad079e29689bd0326227c40341e3935e250c644866300d630520a8c2391de5050e81788531eee070a099c07d04fe01f4566862f11c623940db854b1a6e509c1ba812914ba2a3c18b8fd30cba225444988370f8620d408e80f915a20cbc37089e709de0d8c7328c190bae1754a37867a80fb01f460e815080fb01f4372813302863f9c0948a6e82872a2c7b58a9a8267050c03ec371275e43ac14587b9063a412c152866900fa00c49f9826d03c6298203ec07d0252095c810805e80fb0dc45e993af21d6030418e86dd054e04cc03e93ad116222d410881e713cd0a9e540901903850a96387888d1ea6095c54186631285095e2a0849111321d2c4498835063a279c1b8838109f206ac2b741518a7e054456882571fce29ba12bc15115a20dc4419837515523c6c298800f151505463348151054a4fdc15341518dc20c741b88d3702a2224c41a82570de905467e8803102a10a9e370831d054a0dfc43f887d05163e1c7a987e31fa246cc0a842a58dc20c7437a86f309f2) (ReplayFast.packedGroup 6 0x196ca6b953303f611bc00e85db044500de2a582690032005401d83751fca299c01b86cf00f204bc1b88603019a3d1c04480ec80b712bc296814c8037006c114822d014e0332029c5ff0c120ab41b7865506790146304840512a20412026c63103ba0654296847d04123fe42a4945508d63872023c24501624fcc13480aa806f07b4533807901fd006600a805100ba016c0238019009a0714533939300a500660e282ad0cba00dc1b7806106b214bca8b81df1972227c4538801106e3dec3a58951017e17ec304801880c30dbc2a5904b02b21014298824d137e22843e6836f03be2004372809922f60bc47b4405d802a014402d81c50cb601840db8541005e0174371939300a6299c02682ad06de2ac4a6381370f9a02c423f81a080c3018c122826906b200540e2865b00a2016c533804d055a0dbc05880ab003a0c5c93087b90132059403085811a4d018e1348051002a01e40294051802a00ec0e340159fa622347a9882500c6005432e8f910c5e0f44034825906123fec784852906c2014499e846f18a6226a034c06300763262031d2c127d20cbc0a8405182662ad200acf91002a4b041e84015802a4b04031806900de014203ecdcf103901469f9801d025206dc05d921700a101a63ce806b0c5e3f44449812900d22e0404881b480d31ee40104063a582018c00a8d091e1201e4099835b10b5018e9608fd3111a3e7400a94271a122dc4784836120fe04ca01dc49b00c500563178fd1111a3d4c0348269002a299c1ab8fe500f220945478fdf038612ea00ac62f1fa222347a9882504d201f4005806900f218bc23b8fd1112a3fe400a8b71016202ac00e81ad0a4e11ac01d85491c2e025470e854f1bf501f600a806906c24b045b8862f1fa2224c0358103036a16b45db401580d209a403e808b00f202a405880cf02c605a40b58e1b1caa39e400a8e2e819f05dc70d40a9815201f2055c09d191a0892054c26900d200ec2a480b1180202560b4826700bd022e03e80690c5e0d8423b81931fa2224c04a8a9f095e1bec159913d011502563178c731fa101f6034807d06c2025460f843115090256034807d06c218bc0c98fd118e62a3a03ec07d15fe064c584407d9fa622347ce82ad04d20ce4005823306da430c18b8fd311321d2c44987c3112a3fe416982d106fe0e040e7828b0356035400e807d0a4e1ff406740638176462a024d11d274a0fbc04e84110e0a051c8258f471f0a1ae436083930092018c02180a880bf007423e854b012a3ce4085931926ae15241208c00804f0ffc200811a803b03740a780ab20960374079805f004e007413480d2803b03cc02f801d0155034e079805f01ba3c2403c8384815702ac06e811d01a603cc02f80dd06ae0d6c57c8a7f28ea00c208ec0f300be03741b5918b0e4e29fc013824b00f102ae06e80f300be02ac1b5918b0e4e29fc013826900f102ae06e8bdf0e1e22643a5888d1f96224c3e687c317b2072c57c8317023a0dfc0e98bc301563d2435391db22f5074e14580f31fbe017a0e5c0f300be0d5c04b40f381ba1ee45fd40dd81e600c41b887fd01b903ce02f8fe701b903b698c80f31e2903761438031050e299c06e9393284e03b2079c0f30469070e03581ca82471abc2508a0700be0ab45ca4041818e0102080c1212a1103de089890c81a7092c78440ad880210a203cc0d3048a0a447658123209a002c19c8409028a393c1b880ad0982071426086e108120a443198f51112a224c44c87b30f8620d43a583870bd601e4080811d0f39034e12282911d96048c826800b06ea102476f406782ea02cc0f481eb0cb60dc4019894280a3152c0288a6312622e0449693bb01a50146028843104c62a6a028d3bb153e02ec78c829118ee1f7c1c181ab045618bc03381590ab23f444468f9d00a22154a778d08817703dc05d836b06ea1ff4081ca7328a20c745db40a3816219bc23284df014503de05d815506ea03dc059836b0c660a44372829b0b7a3b2c13a826f227e06d42e1820e81ef0dd40ba40bb86d6070c05d826901ee3b2c091827326e6040c23781d3025e089c0dc80a708fa41ac0a9814f03561e7c963889083a7541c23780c508f211f406580dd0a9212c2081c14b020609aa0a5c33904f1040e32d86330cf6074c43240f783860a4413540bb84da0a44136822b0c66152c0e1836b04e208bc113907f0f9e41ac3ea8f9d1ff21ecc41b87dd049e0dfc05d831b041603dc0a7931b08f6071433d85ff029503de2a5938327e60f44113822f01ee054c11586330e02101419887df10ce040a138d50704db070c135c7b90431070e19c826b04da34da033c147270614ec7c285230386302c1fe806684db0dac159833284d70dac3fe426386de11a2054c0a902d901be1b0806e80fb03e409b808d02d901be338806e809319c4024400180fa00020a8c67102a107460e88000805300a40004027804e0002018c0310001039e0738000835b19c40d641d783ae000212cc671054103960728000806b00d4000425186aa0002120c67107d108f6a6a800081b30364000423b8ce20eba11cc285000108d63388270842f09ac000412d825a0002052c0a50001003e0078000842b125c00042078cfa00020fcd03f0001000e001800083ef28d400041e1aa2600020ecd21900010756a0e800083931e9c00041bfaa0a)))) (q (q (ReplayFast.packedGroup 6 0x3c640bd8181030a39547248e1b14aa012c513404f9f0a004a024c00d0012000c7a8888d1f3a3d4c018804904ae013c9b68ad6809f003400480030dba06dc07a8541081215bc27c820080930034018800900063d444468f9d26da2b6a004c00d0086000c2a58409002a042400f805500921b9418188a1113e1f347bd917b0d5a0024107907f0132098408a80c10406021a004c00d0086007c02a830311421f3435681f3106a0aac9bd85bd038e473c0ea80088093003415580430dca14c414f801f005201b40e3857b298a4092001c003009204240a291590211012600680030062017400f800d0062000c01cc043038e4d0414f4023801a068a001c03907a2005400184f9292a045a001c00d00721c3c4468f53002a0f441b88023036e056400180510092460c029852901ea15ba001c00d027606dc0938003024207641198eb7035e097c03d82e50d1500e601c942701e100e600681b70046013c0008003003a00e4006812b0006007438788951ff2015c0db854b001a00741638d9d1dfe399c06180ef1c5201f4781805b090e1fdc3c981b1023e045476880831c79016e1ed83d51df64c2c77e4057801a25c40db846f01ea050c08c85610aca149c7838eb700723c147338f03017a08444c080e8809f0034018800d036e14fc02b87b900c203d402740579ea222347a9805b00ba095c49380570605016e31e806300c1008e1ab80f1001a017c1b0800100460d5c02d806080c70dc4385823080c3411c0958b6c80bf00341b0800100460d5c7a88893111a20447a9825700ba0c0c11b898f0f72015e7a888990e96224c41a892921d6015c4f391c9051e0a34074405d801a016e0db80f50a82013e051856e804700341b080511ea222347a983d106ae013c07a80231e4a0d84028904707a1013e1b0805106ae013c029c3d100a605cc5b14053841a1e8a028c00d0001013e1e88b8b1552083460a404d809e4082024cb8b208e2aa201dc03b208e2db2023c00d0062079a021c1c504f20f0c0bc403b955240645454039a04222347e58893102222547fc821d206900860108bb68067049c1198fb5006500de0db80b1002708fc00c80131e85009619780248027004c23b8f9103de0f4429581531816121438740139f2200dc27c847703de0954297852d1a52299c009403788ee00dc11f80391e7e153c02b403988ee00dc297800d00623f9c5b640378a5e0034018829e805f392446e8e2e804b102477a4019803200bc11f8e2f11ba0b1c00d40198032009411f8e78804b00940b58096804b08fc01d801902e232a40128e1b033a1312012c23f004a509c00d4025847e00bc01d8def003205c405b823f006e009408a803900ca0ba417082dd1b96395474b8ef303fa07fc070820b1e7e3cbc1eb93148077058404b403784ca002a017c037007608fc0cc80191bf6066c017810f06f60de476593fb1c0d00ee11f8e48806f08fc01b818f1c9100de0508019047e00dc0cf808f09ba067a01bc23f0336392200cc187047e00dc70d823f0306392411f817d1caa01dc070809702d200ec79f93790ef21d743c2813d067238bc6f788dd016a024c16380188077060c0c381b309b24b741d5403782ce025a019c13b020100be11f8e0c8027004c541402d801a08f2013c1b703c1006e204860480330914005401580620036006801500360554765809f03110036006889b00310056013801b14ce005413c4027805e412c123801b14ce08cc013828b0032005401681dd03da209437282ab095e228444f8873227a1f340da86ad0cda07cca84828122aa067411181550a623732016c027002a0a0c04c82b3052a00341be865b005900be00d8a67004e0a540068015037206540dd865b05660c5c04c802d815e0592013c015007609e401388a11049009e417801b06c200ec1458019002a536c0138071077a087a013c01b06c20a2c925801d001a00641d18889230e482c33a81cf04ba023401381b71135009e01d801500360d84925827929b6096c00e800d0032226c82580270a8220944518ff9015a00bc0ed4027804e10a490887f88037055400d802d104a0dbc0068015006e07c40fa8033018900de45180bb06de369c32d800d0032005482580370086108c06f94cc80870ef410c403786de003400a8229045a00cc066402d802a003400c806700760dd47f282a900f2031482588250dca0dc4a5e80cc80370054097801b02ea00ec03c401b802a052a006c015005a0ce413c802d0a96006400a836f1f22011c1249205113e055c7bd801b00923d2400685fb0c6218b44a8801d010a010c082400d803200b41b7854b1f2200540238249240a227c0ab82691146006c0248f491ef622843e188371002196c38081fb051600349258036801b07ec14a822906c2014408282ad001a050486140498a9609241b7811b00b6014c110836101a2084a00dc36f0a96092490288a70e96227c7bd8157114620dc3d98049052218cc10d801b048501260658f490199011e016836f0a9609a402380bb1e31011e023854b04d2007423e8f3901f64b7402f403788f2152c00e93191b760322016c54b04d200b401b80491116007411d847d1e7100de00a803702ea00640ee84af009a0814111404d806e00540ee802d048a05d42a58269008e02c400e8401009900b600a803702ea02cc01686330522) (ReplayFast.packedGroup 5 0x56a013c013001a081c0198565004b04d40224023858e10241978ef3002600348258009003604dc1638111028a048c00e863b01d610247e888930f860b4c16880f9039e039407b401b8042006c01182c7002614fc01f401b80260034011802101d604441638005003614fc0d08fc1002a081c07b401b8036004c00681110e0e299c10b401b8026003400d8023004215840d0810b0222007482580090c760dac7e8889301e21f34372917a8047004c006801b022200140ce81970046031c13d820704fa15944a780fd03aa0e5411c4023805a008400d8197058e102419780231c9e399471d8bab1bc5008e009800d004205b407c904b0222007416384090012005431d8fd10082224c07287c322e500860db80128037004c0db800d0042006c1638119065e22ca00dc013001a06940888005058e081c00d40218a7e004a00dc0c702e200c4089401796ce309c0718c24800b004c1638023000a005c01040058dca004c011904b0036009400a800516da2e2c7b58b7c804b004c011904b00360b1c00481e5042614c4009853f0049008e00d85bd0046010c435887d1ea6005400f80430dba3fa4331829e80471b842de84ef137a21fa00dc01b001a004c7c28009004d006e009800d003600740928023243a026c29e812d036e2744988850d01b1006e009800d0c7616f401780291fa222347a9801501ae0a4c00d402f8dc201d2016c54b0025006619f81b4802708fc0098f85005e0054016801908ee004c08b806b008d00be00c8015005a006e7848bb71a6a0acc3a68d3706c2006a016c00d006200340098097088a1524016816702d200dc01a8a0300b244c4047402d8026152400d800d003200b404b836117c218f423b804f07a2004c7a18e79112e15442a78107003a094c64c402d8026111423b809700a614b4016816702d205747178def1caa01cc06d813f0f0e1e243bd876b10ae4c14724817f1c3500b6006801908ee004c01681f9003a408444a8ff90c76014c29480970dba39e444b8dcb0aa204340178def085602041fe85ff02de04e4873402f801a006423b8013005a07e400e9021112620d40298e790a9e07042948c010dba07449668e79011a05b47ad8379005e063478c402d88ee014c29486dd002600642de802d003a488c27c8c01001a006423b80530a52004c016801d0dba16f4911854d1e720524765804d0a5a11141bb804a80a71b7400c80530be60d04392405380323f444468f5306e2460a00cc01900a6013c23b8043004a14b402bc015021101560068031003d014e0099427009e11dc2a4801f001a509c02181090a5a2844415823d003a014681a81c68097)) (q (ReplayFast.packedGroup 4 0x15401c400180020f440018005000e0034009853f036e06fc00e863b08de003c27c8252801f06240094007802600040018010800b000400a8c988007004c00280030aa500060028013001a14fc0db801b000e007408881bf0ade000c285803d0092000404e80a5042a0732003c00d000a00c40158013001a00c431d8fd1111a3d4c007801f02560dc48128893106a204444a9065084206dc03280031e12001c05c801906c213e425786e9035200ec0e091af002d003e009800d00420dac00740218026003400280290c763f444468f53204a008401e803116210086006801301ea14fc0db80030146094200fc00d002618ec7e8888d1ea60dc400f8029002a035a00fc1e3001a17bc0188663191d006e009904b001a004c0108043037a006c0118003284e15c40d381f7003e042429480f5003a0a7c816889f02ae0142010c0130046006c0de80078026008400980070ae214a415e870e800f00340098f910006509c2b881a71e1214a407a8361000d008e0028015005500868258002803714340094005801a00c4006801b058e1024197800501ce044c768401b8026003400d8111000a0b1c1978021004601fc093815f02c6009c0c8818b040e072411985651f6a0092013c00d00260b1c197801b000a00840118163022201fc0af8027031a) (q (ReplayFast.packedGroup 1 0xc07a8043002a0dc401c4003801a004c0db80010012005400181a70a16006c09881d70016004c0db8009034e14fc05140038002015c00680010062) (ReplayFast.packedGroup 0 0x4c8258001002a042400680130002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33134 : (runProg 6 (evenMask 217) (s33134,get4 s33134 0) p33134).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [2] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h27 h30 h32 h46 h58 h64 h78 h79 h87 h91 h96 h106 h107 h110 h124 h127
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u43 := (R u107 Z2189 107)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33134 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z973 4),Z4676,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1879 53),(R Z5710 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2729 53),(R Z6972 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3860,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u87 Z1177 87),(R Z5138 u106 106),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2047,(R Z5825 u124 124),Z2047,Z2047⟩,⟨Z2890,Z7514,Z2890,Z2890⟩⟩,⟨⟨(R Z462 u14 14),Z4282,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u27 Z1349 27),Z5367,(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2258,Z6050,Z2258,Z2258⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7758 u30 30) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4515 u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R Z5550 u106 106) u127 127),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6514,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3730,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R Z4708 u127 127),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1924,Z5738,Z1924,Z1924⟩,⟨(R u117 Z2748 117),(R Z7118 u30 30),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z281,Z3883,Z281,Z281⟩,⟨(R u87 Z1218 87),Z5165,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2077,(R Z5842 u127 127),Z2077,Z2077⟩,⟨Z2911,(R Z7587 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u4 Z564 4),(R Z4312 u127 127),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1406 32),Z5393,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2344 u110 110),Z6170,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3208 u110 110),(R (R (R Z7814 u46 46) u64 64) u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4560 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1726,(R Z5574 u124 124),Z1726,Z1726⟩,⟨Z2611,(R (R Z6566 u30 30) u64 64),Z2611,Z2611⟩,Z3495⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3775,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1067 117),(R Z4729 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1975 u110 110),(R Z5763 u106 106),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2780 117),(R Z7264 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4157,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1279 121),Z5183,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2128 121),(R Z5859 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2937 121),Z7662,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4401,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R Z1471 u30 30),(R Z5412 u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u79 Z2436 79),Z6305,(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3321,(R Z7847 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z817 1),(R Z4584 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z5661,Z1788,Z1788⟩,⟨Z2668,Z6682,Z2668,Z2668⟩,Z3564⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3809,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1125,Z5104,Z1125,Z1125⟩,⟨Z2013,(R Z5781 u106 106),Z2013,Z2013⟩,⟨(R u53 Z2818 53),(R Z7434 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4184,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1326,Z5335,Z1326,Z1326⟩,⟨(R u107 Z2224 107),Z5962,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7707,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4419 u127 127),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u78 Z1543 78),(R Z5532 u106 106),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2488,Z6402,Z2488,Z2488⟩,Z3376⟩,⟨⟨Z895,Z4643,Z895,Z895⟩,⟨(R u4 Z1836 4),Z5693,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2695,Z6831,Z2695,Z2695⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3692,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z982 4),(R Z4683 u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1888 53),(R Z5715 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2735 53),(R (R Z7000 u30 30) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3866,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1181 87),Z5144,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2058,(R Z5829 u124 124),Z2058,Z2058⟩,⟨Z2899,(R (R Z7530 u30 30) u64 64),Z2899,Z2899⟩⟩,⟨⟨(R Z490 u106 106),Z4294,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u27 Z1362 27),(R Z5372 u127 127),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R Z2267 u43 43),Z6074,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3158,(R (R (R (R Z7765 u30 30) u46 46) u64 64) u110 110),Z3158,Z3158⟩⟩,⟨⟨(R u79 Z741 79),Z4536,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1659,Z5562,Z1659,Z1659⟩,⟨Z2560,Z6526,Z2560,Z2560⟩,Z3446⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3738,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1030 53),Z4716,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1947,Z5743,Z1947,Z1947⟩,⟨(R u117 Z2752 117),(R (R (R Z7133 u30 30) u46 46) u110 110),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z4126,(R u87 (R u79 Z315 79) 87),(R u87 (R u79 Z315 79) 87)⟩,⟨Z1235,(R Z5169 u124 124),Z1235,Z1235⟩,⟨Z2081,(R Z5847 u124 124),Z2081,Z2081⟩,⟨(R u57 Z2922 57),(R (R (R Z7629 u46 46) u64 64) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4379,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1412 32),Z5399,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2401,(R Z6194 u30 30),Z2401,Z2401⟩,⟨(R Z3234 u64 64),(R Z7822 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4568 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1736,(R Z5578 u124 124),Z1736,Z1736⟩,⟨Z2623,(R Z6598 u64 64),Z2623,Z2623⟩,Z3505⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3782,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1082,Z5074,Z1082,Z1082⟩,⟨Z1984,(R Z5768 u106 106),Z1984,Z1984⟩,⟨(R u117 Z2784 117),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4166,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1290,(R Z5187 u124 124),Z1290,Z1290⟩,⟨Z2151,(R Z5863 u124 124),Z2151,Z2151⟩,⟨(R u121 Z2941 121),(R (R Z7678 u46 46) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4405,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1478,(R (R Z5416 u124 124) u127 127),Z1478,Z1478⟩,⟨(R u107 (R u79 Z2445 79) 107),Z6330,(R u107 (R u79 Z2445 79) 107),(R u107 (R u79 Z2445 79) 107)⟩,Z3337⟩,⟨⟨(R u65 Z849 65),(R (R Z4588 u106 106) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1799 107),(R Z5667 u106 106),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2674,(R (R (R Z6698 u46 46) u64 64) u110 110),Z2674,Z2674⟩,Z3572⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3828,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1156 87),Z5109,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2027,(R (R Z5785 u106 106) u127 127),Z2027,Z2027⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7450 u30 30),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u65 Z415 65),Z4258,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1331,(R Z5339 u127 127),Z1331,Z1331⟩,⟨(R u107 Z2233 107),Z5985,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 (R u107 Z3039 107) 121),(R (R Z7719 u46 46) u110 110),(R u121 (R u107 Z3039 107) 121),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4484,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1548 u96 96),Z5537,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2499,Z6442,Z2499,Z2499⟩,Z3385⟩,⟨⟨Z911,(R Z4647 u127 127),Z911,Z911⟩,⟨(R u68 Z1851 68),(R Z5697 u127 127),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2714 u124 124),Z6858,(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3621⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z989 4),Z4696,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1905 117),Z5727,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2739 117),(R Z7021 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z244,Z3875,Z244,Z244⟩,⟨(R u32 Z1197 32),(R Z5149 u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2064,Z5833,Z2064,Z2064⟩,⟨Z2903,(R Z7551 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u107 (R u79 Z532 79) 107),(R Z4301 u124 124),(R u107 (R u79 Z532 79) 107),(R u107 (R u79 Z532 79) 107)⟩,⟨(R u27 Z1366 27),(R Z5377 u106 106),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2295,(R Z6100 u64 64),Z2295,Z2295⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7778 u46 46) u110 110),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4544 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u65 Z1692 65),Z5566,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2581 u58 58),(R Z6532 u64 64),(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3472⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3753,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1044 u23 23),(R Z4721 u124 124),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z1954,(R Z5747 u124 124),Z1954,Z1954⟩,⟨(R u53 Z2756 53),(R Z7171 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z4145,(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u57 Z1245 57),(R Z5175 u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2091 57),(R (R Z5851 u124 124) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u57 Z2929 57) u58 58),(R Z7642 u64 64),(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4383 u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5403,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2415,(R (R Z6218 u46 46) u110 110),Z2415,Z2415⟩,⟨(R (R Z3311 u124 124) u127 127),(R Z7831 u64 64),(R (R Z3311 u124 124) u127 127),(R (R Z3311 u124 124) u127 127)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4575 u106 106),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1760 u106 106),Z5582,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2648,(R (R Z6638 u46 46) u110 110),Z2648,Z2648⟩,Z3530⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3789,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1101 u30 30),Z5081,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1998,(R (R Z5773 u106 106) u127 127),Z1998,Z1998⟩,⟨(R u117 Z2788 117),(R Z7382 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4174,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5191 u124 124) u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5867 u124 124) u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2945 121),(R (R (R Z7693 u30 30) u46 46) u110 110),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4410 u124 124),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1498,Z5524,Z1498,Z1498⟩,⟨Z2463,Z6350,Z2463,Z2463⟩,Z3352⟩,⟨⟨Z869,Z4628,Z869,Z869⟩,⟨Z1814,Z5680,Z1814,Z1814⟩,⟨Z2680,(R Z6710 u64 64),Z2680,Z2680⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3833,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1161 87),Z5113,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2032,Z5817,Z2032,Z2032⟩,⟨Z2859,(R Z7473 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z424 65),Z4266,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1336,Z5357,Z1336,Z1336⟩,⟨(R u107 Z2238 107),Z6006,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3073 u58 58) u64 64),(R Z7726 u64 64),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4502 u124 124),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 (R u27 Z1560 27) 32),(R Z5541 u127 127),(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R Z2503 u110 110),(R (R Z6478 u46 46) u110 110),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3413⟩,⟨⟨Z916,(R Z4664 u124 124),Z916,Z916⟩,⟨(R u68 Z1859 68),(R Z5701 u127 127),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2718 u124 124),(R Z6883 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3725,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),Z4703,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1913 117),(R Z5731 u127 127),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2743 117),(R (R Z7031 u46 46) u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z263 78),Z3879,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u87 Z1209 87),(R Z5153 u106 106),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2070,(R Z5837 u127 127),Z2070,Z2070⟩,⟨Z2907,(R Z7565 u64 64),Z2907,Z2907⟩⟩,⟨⟨(R u4 Z557 4),Z4305,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u27 Z1398 27),(R (R Z5381 u106 106) u127 127),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2319 u46 46),Z6150,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3199,(R (R (R Z7793 u46 46) u64 64) u110 110),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z749 79),Z4548,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1712,Z5570,Z1712,Z1712⟩,⟨Z2607,(R (R (R Z6553 u30 30) u46 46) u110 110),Z2607,Z2607⟩,Z3488⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3758,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1059 117),(R (R Z4725 u124 124) u127 127),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1971 u110 110),(R (R Z5751 u124 124) u127 127),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2760 53),Z7246,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4149 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1254 57),Z5179,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5855,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z2933 121),(R Z7649 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z618,Z4395,Z618,Z618⟩,⟨Z1447,Z5408,Z1447,Z1447⟩,⟨Z2429,(R Z6254 u30 30),Z2429,Z2429⟩,⟨(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R (R Z7839 u46 46) u64 64) u110 110),(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R (R Z3315 u96 96) u124 124) u127 127)⟩⟩,⟨⟨(R u79 Z791 79),(R (R Z4580 u106 106) u124 124),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z1764 u106 106),(R Z5586 u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2663,Z6666,Z2663,Z2663⟩,Z3547⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3801,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1116,(R Z5085 u124 124),Z1116,Z1116⟩,⟨Z2007,(R Z5777 u106 106),Z2007,Z2007⟩,⟨(R u53 Z2807 53),(R (R Z7407 u46 46) u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4179 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5330 u106 106),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R u107 Z2220 107),(R Z5871 u127 127),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7697,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u78 Z679 78),Z4415,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1533,Z5528,Z1533,Z1533⟩,⟨(R (R Z2478 u46 46) u64 64),Z6366,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3359⟩,⟨⟨Z882,Z4636,Z882,Z882⟩,⟨(R u4 Z1828 4),(R Z5686 u127 127),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2689,Z6787,Z2689,Z2689⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z192 1),Z3841,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨(R u87 Z1167 87),Z5134,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2038,Z5821,Z2038,Z2038⟩,⟨(R Z2881 u64 64),(R (R (R Z7485 u46 46) u64 64) u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z440,Z4272,Z440,Z440⟩,⟨Z1340,(R Z5362 u127 127),Z1340,Z1340⟩,⟨Z2242,Z6030,Z2242,Z2242⟩,⟨(R (R Z3078 u58 58) u64 64),(R (R Z7740 u30 30) u64 64),(R (R Z3078 u58 58) u64 64),(R (R Z3078 u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z733 79),Z4508,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u32 Z1612 32),(R Z5546 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6494 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3424⟩,⟨⟨(R u87 Z950 87),(R Z4669 u127 127),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u68 Z1864 68),(R Z5705 u124 124),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2724 53),Z6943,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3689,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),Z4678,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1883 53),(R Z5711 u106 106),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2731 53),Z6979,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3861,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u87 Z1178 87),Z5140,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2052,Z5826,Z2052,Z2052⟩,⟨Z2893,(R (R Z7518 u46 46) u110 110),Z2893,Z2893⟩⟩,⟨⟨(R Z466 u14 14),Z4283,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u27 Z1352 27),Z5369,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z2259,Z6054,Z2259,Z2259⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7759 u30 30) u46 46) u110 110),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z738 79),(R Z4516 u106 106),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5559,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6517 u46 46) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3441⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨(R u68 Z1015 68),(R Z4710 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1928,Z5739,Z1928,Z1928⟩,⟨(R u117 Z2749 117),Z7120,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3884,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1221,Z5166,Z1221,Z1221⟩,⟨Z2078,Z5843,Z2078,Z2078⟩,⟨(R u57 Z2919 57),(R Z7604 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4374,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1407 32),(R Z5394 u124 124),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2345 u110 110),Z6174,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3209 u110 110),(R Z7816 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4562 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1729,Z5575,Z1729,Z1729⟩,⟨Z2613,Z6574,Z2613,Z2613⟩,Z3498⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3776,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1069 117),(R Z4730 u127 127),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1976 u110 110),(R (R Z5765 u106 106) u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2781 117),(R Z7271 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4158,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1280 121),(R Z5184 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2138,(R Z5860 u124 124),Z2138,Z2138⟩,⟨(R u121 Z2938 121),(R Z7666 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4402,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R Z1472 u30 30),Z5413,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2438 107),Z6306,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3323,(R (R (R Z7850 u46 46) u64 64) u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4585 u106 106) u127 127),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1789 u43 43),(R Z5662 u127 127),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2671,(R Z6686 u64 64),Z2671,Z2671⟩,Z3566⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3823,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1126,(R Z5105 u106 106),Z1126,Z1126⟩,⟨Z2024,(R (R Z5782 u106 106) u127 127),Z2024,Z2024⟩,⟨(R u53 Z2820 53),(R (R Z7440 u46 46) u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4185 u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1327,Z5336,Z1327,Z1327⟩,⟨(R u107 Z2225 107),Z5966,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u57 Z3010 57),(R (R Z7708 u46 46) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4420 u127 127),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1544,Z5534,Z1544,Z1544⟩,⟨Z2490,(R Z6410 u30 30),Z2490,Z2490⟩,Z3380⟩,⟨⟨Z897,Z4644,Z897,Z897⟩,⟨(R u4 Z1837 4),Z5694,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2704,(R Z6838 u64 64),Z2704,Z2704⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3696,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z984 4),Z4685,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1891 53),(R (R Z5716 u106 106) u127 127),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2736 53),(R (R Z7005 u46 46) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z225,Z3868,Z225,Z225⟩,⟨Z1182,(R Z5145 u124 124),Z1182,Z1182⟩,⟨Z2059,Z5830,Z2059,Z2059⟩,⟨Z2900,(R Z7538 u64 64),Z2900,Z2900⟩⟩,⟨⟨Z493,Z4296,Z493,Z493⟩,⟨(R u27 Z1363 27),(R Z5374 u106 106),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u107 Z2273 107),Z6078,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R Z7767 u30 30) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z742 79),Z4538,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u1 Z1663 1),(R Z5563 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2572,(R Z6529 u64 64),Z2572,Z2572⟩,Z3469⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3739,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4717 u127 127),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1948 u46 46),(R Z5744 u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2753,(R (R Z7141 u46 46) u110 110),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z316 79),Z4134,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5170,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2082,Z5848,Z2082,Z2082⟩,⟨(R u57 Z2926 57),Z7635,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4380,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1413 32),(R Z5400 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2403,Z6206,Z2403,Z2403⟩,⟨(R Z3235 u64 64),(R Z7826 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z758,(R Z4572 u106 106),Z758,Z758⟩,⟨Z1741,Z5579,Z1741,Z1741⟩,⟨Z2634,(R (R Z6614 u46 46) u110 110),Z2634,Z2634⟩,Z3521⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3783,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,Z5076,Z1088,Z1088⟩,⟨Z1985,(R Z5769 u106 106),Z1985,Z1985⟩,⟨(R u117 Z2785 117),(R Z7342 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4168,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1291,Z5188,Z1291,Z1291⟩,⟨(R (R Z2157 u46 46) u58 58),Z5864,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2942 121),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4406,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1495,(R Z5417 u127 127),Z1495,Z1495⟩,⟨Z2454,(R (R Z6334 u46 46) u110 110),Z2454,Z2454⟩,Z3339⟩,⟨⟨(R u65 Z851 65),Z4622,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1802 107),(R (R Z5669 u106 106) u124 124),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2677,(R (R (R Z6700 u46 46) u64 64) u110 110),Z2677,Z2677⟩,Z3574⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3829,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1157 87),Z5110,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2028,(R (R Z5786 u106 106) u124 124),Z2028,Z2028⟩,⟨(R u117 Z2844 117),(R (R Z7457 u46 46) u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4259,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1332,Z5352,Z1332,Z1332⟩,⟨(R u107 Z2235 107),(R Z5990 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3060,Z7720,Z3060,Z3060⟩⟩,⟨⟨(R u78 Z695 78),Z4490,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1553,Z5538,Z1553,Z1553⟩,⟨Z2500,Z6450,Z2500,Z2500⟩,Z3386⟩,⟨⟨Z913,(R Z4648 u127 127),Z913,Z913⟩,⟨(R u68 Z1853 68),Z5698,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2715,(R Z6868 u64 64),Z2715,Z2715⟩,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z990 4),(R Z4699 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1907 117),Z5728,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2740 117),(R (R Z7023 u46 46) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3876,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1200 32),(R Z5150 u106 106),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2065,(R Z5834 u127 127),Z2065,Z2065⟩,⟨Z2904,(R Z7556 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z548 4),(R Z4302 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u27 Z1367 27),(R Z5378 u106 106),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2308,Z6106,Z2308,Z2308⟩,⟨(R (R (R Z3183 u30 30) u46 46) u58 58),(R Z7781 u64 64),(R (R (R Z3183 u30 30) u46 46) u58 58),(R (R (R Z3183 u30 30) u46 46) u58 58)⟩⟩,⟨⟨(R u79 Z746 79),Z4545,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u65 Z1694 65),Z5567,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2582 u58 58),(R Z6534 u30 30),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3475⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3754,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R Z4722 u124 124),(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1957,Z5748,Z1957,Z1957⟩,⟨(R u53 Z2757 53),Z7220,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z334,Z4146,Z334,Z334⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5176,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u57 Z2093 57),(R Z5852 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2930 121),(R Z7645 u30 30),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4384 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5404,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2423 u15 15) u43 43),Z6226,(R (R Z2423 u15 15) u43 43),(R (R Z2423 u15 15) u43 43)⟩,⟨(R (R (R Z3312 u96 96) u124 124) u127 127),(R Z7832 u64 64),(R (R (R Z3312 u96 96) u124 124) u127 127),(R (R (R Z3312 u96 96) u124 124) u127 127)⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z4576 u106 106),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨Z1761,(R Z5583 u127 127),Z1761,Z1761⟩,⟨Z2660,Z6646,Z2660,Z2660⟩,Z3531⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3795,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1110,Z5082,Z1110,Z1110⟩,⟨Z2001,(R Z5774 u106 106),Z2001,Z2001⟩,⟨(R u117 Z2789 117),(R Z7387 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4176,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5192 u127 127),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R u107 Z2216 107),(R Z5868 u127 127),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u121 Z2977 121),(R Z7694 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4412 u124 124),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1499,Z5525,Z1499,Z1499⟩,⟨Z2472,Z6354,Z2472,Z2472⟩,Z3353⟩,⟨⟨Z871,Z4632,Z871,Z871⟩,⟨(R u4 Z1822 4),Z5681,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2681,(R Z6730 u64 64),Z2681,Z2681⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3835,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1163 87),(R Z5114 u127 127),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2033,Z5818,Z2033,Z2033⟩,⟨Z2865,Z7476,Z2865,Z2865⟩⟩,⟨⟨(R u65 Z427 65),Z4267,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1337,Z5359,Z1337,Z1337⟩,⟨(R u107 Z2239 107),(R (R Z6014 u46 46) u110 110),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R (R Z7729 u46 46) u64 64) u110 110),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4503 u124 124),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u27 Z1566 27),(R Z5543 u106 106),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2504 u110 110),Z6486,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3417⟩,⟨⟨Z917,Z4665,Z917,Z917⟩,⟨(R u68 Z1860 68),(R Z5702 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2721 53),(R Z6900 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3726,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),Z4704,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1914 117),(R Z5735 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3880,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u87 Z1211 87),(R (R Z5154 u106 106) u124 124),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2071,Z5838,Z2071,Z2071⟩,⟨Z2908,Z7567,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z560 4),Z4306,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u27 Z1400 27) 32),Z5390,(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩,⟨(R Z2320 u46 46),(R (R Z6154 u46 46) u110 110),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R Z3205 u110 110),(R Z7795 u64 64),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4549 u127 127),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1718,(R Z5571 u127 127),Z1718,Z1718⟩,⟨Z2608,(R (R (R Z6554 u30 30) u46 46) u110 110),Z2608,Z2608⟩,Z3489⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3759,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z4726 u124 124) u127 127),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z1972 u110 110),(R Z5752 u127 127),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2761 53),(R Z7247 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4150 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),(R Z5180 u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5856 u127 127),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z2934 121),(R (R Z7651 u30 30) u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z619,Z4396,Z619,Z619⟩,⟨Z1464,(R Z5409 u124 124),Z1464,Z1464⟩,⟨(R u79 Z2431 79),(R (R Z6278 u46 46) u110 110),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨(R (R Z3316 u96 96) u124 124),(R Z7841 u64 64),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4581 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1765,(R Z5653 u106 106),Z1765,Z1765⟩,⟨Z2665,(R Z6669 u64 64),Z2665,Z2665⟩,Z3548⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3803,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1119,Z5086,Z1119,Z1119⟩,⟨Z2008,(R (R Z5778 u106 106) u127 127),Z2008,Z2008⟩,⟨(R u53 Z2808 53),Z7428,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4180 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1317,Z5332,Z1317,Z1317⟩,⟨(R u107 Z2221 107),(R (R Z5872 u124 124) u127 127),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z2999,(R (R Z7701 u46 46) u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z680 78),Z4416,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u78 Z1534 78),(R Z5529 u124 124),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z6386 u46 46) u110 110),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3372⟩,⟨⟨Z885,(R Z4638 u124 124),Z885,Z885⟩,⟨(R u4 Z1831 4),(R Z5690 u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2691,Z6798,Z2691,Z2691⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z193 1),Z3854,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u87 Z1169 87),(R Z5135 u124 124),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2042,(R Z5822 u127 127),Z2042,Z2042⟩,⟨(R Z2883 u64 64),(R Z7487 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z450,(R Z4274 u106 106),Z450,Z450⟩,⟨(R u27 Z1342 27),(R Z5363 u106 106),(R u27 Z1342 27),(R u27 Z1342 27)⟩,⟨Z2254,Z6034,Z2254,Z2254⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R (R Z7744 u30 30) u46 46) u110 110),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4509 u127 127),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u32 Z1614 32),(R Z5547 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6497,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3425⟩,⟨⟨(R u87 Z956 87),(R Z4671 u127 127),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1865,(R (R Z5706 u124 124) u127 127),Z1865,Z1865⟩,⟨(R u53 Z2725 53),(R Z6945 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3690,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z978 4),Z4680,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1885 53),(R Z5713 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2732 53),(R (R Z6988 u46 46) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3862,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1179 87),Z5141,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2053,(R Z5827 u127 127),Z2053,Z2053⟩,⟨Z2895,(R Z7521 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z472 78),Z4284,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u27 Z1358 27),(R Z5370 u124 124),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2264 u43 43),Z6058,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R (R Z7763 u30 30) u46 46) u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z739 79),Z4524,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5560,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6518 u46 46) u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3443⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3735,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4712 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,(R Z5740 u124 124),Z1937,Z1937⟩,⟨(R u117 Z2750 117),(R (R Z7124 u46 46) u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3885,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1224,Z5167,Z1224,Z1224⟩,⟨Z2079,(R Z5844 u124 124),Z2079,Z2079⟩,⟨(R u57 Z2920 57),(R Z7617 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4376,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1409,Z5395,Z1409,Z1409⟩,⟨(R Z2346 u110 110),Z6178,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3232 u64 64),(R Z7817 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4564 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1734,(R Z5576 u127 127),Z1734,Z1734⟩,⟨Z2618,Z6594,Z2618,Z2618⟩,Z3500⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3778,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,(R Z4731 u127 127),Z1076,Z1076⟩,⟨Z1977,(R Z5766 u106 106),Z1977,Z1977⟩,⟨(R u117 Z2782 117),(R Z7277 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4159,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1282 u91 91),Z5185,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2140,(R (R Z5861 u124 124) u127 127),Z2140,Z2140⟩,⟨(R u121 Z2939 121),Z7670,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4403,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1473,(R Z5414 u127 127),Z1473,Z1473⟩,⟨(R u107 (R u79 Z2440 79) 107),(R Z6310 u30 30),(R u107 (R u79 Z2440 79) 107),(R u107 (R u79 Z2440 79) 107)⟩,⟨Z3325,(R (R (R Z7851 u46 46) u64 64) u110 110),Z3325,Z3325⟩⟩,⟨⟨Z833,(R (R Z4586 u106 106) u127 127),Z833,Z833⟩,⟨(R Z1790 u43 43),(R Z5665 u106 106),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2672,(R (R Z6690 u46 46) u110 110),Z2672,Z2672⟩,Z3568⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3826,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1127,Z5107,Z1127,Z1127⟩,⟨Z2025,(R (R Z5783 u106 106) u124 124),Z2025,Z2025⟩,⟨(R u117 Z2833 117),(R Z7443 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4187 u127 127),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1328,(R Z5337 u124 124),Z1328,Z1328⟩,⟨(R u107 Z2226 107),Z5974,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7711 u64 64),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4472,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1545 78),Z5535,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2497,Z6426,Z2497,Z2497⟩,Z3382⟩,⟨⟨Z901,(R Z4645 u127 127),Z901,Z901⟩,⟨(R u4 Z1838 4),(R Z5695 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2705,(R (R Z6847 u30 30) u64 64),Z2705,Z2705⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z986 4),Z4686,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1900 117),Z5725,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2737 117),(R Z7008 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z228,Z3873,Z228,Z228⟩,⟨(R u32 Z1193 32),Z5146,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2061,(R Z5831 u127 127),Z2061,Z2061⟩,⟨Z2901,Z7541,Z2901,Z2901⟩⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z4298,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,⟨(R u27 Z1364 27),(R Z5375 u106 106),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u107 Z2275 107),(R (R Z6086 u46 46) u110 110),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R Z7768 u30 30) u64 64),(R (R (R Z3180 u30 30) u58 58) u64 64),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z743 79),Z4540,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1680,Z5564,Z1680,Z1680⟩,⟨Z2573,(R Z6530 u64 64),Z2573,Z2573⟩,Z3470⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3741,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1041 53),(R Z4719 u127 127),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1949 u46 46),Z5745,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2754 53),(R Z7151 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z4136,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u57 Z1242 57),(R Z5171 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,(R Z5849 u127 127),Z2083,Z2083⟩,⟨(R u57 Z2927 57),(R (R Z7639 u46 46) u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4381 u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5401,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2404,Z6210,Z2404,Z2404⟩,⟨Z3237,(R (R Z7827 u46 46) u110 110),Z3237,Z3237⟩⟩,⟨⟨(R u32 Z777 32),(R Z4573 u106 106),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1744,(R Z5580 u127 127),Z1744,Z1744⟩,⟨Z2635,(R Z6626 u64 64),Z2635,Z2635⟩,Z3527⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3784,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1098 u30 30),(R Z5078 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1986,(R (R Z5771 u106 106) u124 124),Z1986,Z1986⟩,⟨(R u117 Z2786 117),Z7344,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4170,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1296,(R Z5189 u127 127),Z1296,Z1296⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5865 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2943 121),(R Z7688 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4407,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1496,Z5521,Z1496,Z1496⟩,⟨Z2459,Z6342,Z2459,Z2459⟩,Z3341⟩,⟨⟨Z859,Z4624,Z859,Z859⟩,⟨(R u107 Z1805 107),(R Z5670 u106 106),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2678,(R Z6705 u64 64),Z2678,Z2678⟩,Z3575⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3830,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1158 87),Z5111,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2029,(R (R (R Z5787 u106 106) u124 124) u127 127),Z2029,Z2029⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7460 u64 64),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4260,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1334,Z5355,Z1334,Z1334⟩,⟨(R u107 Z2236 107),Z5994,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3061,(R Z7722 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4498,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z5539 u124 124),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R Z2501 u110 110),(R Z6454 u30 30),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3390⟩,⟨⟨Z914,Z4656,Z914,Z914⟩,⟨(R u68 Z1854 68),(R Z5699 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2716 u124 124),(R Z6873 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3629⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R Z4700 u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1909 117),(R Z5729 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2741 117),(R Z7026 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3877,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u32 Z1202 32),(R Z5151 u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2066,(R Z5835 u124 124),Z2066,Z2066⟩,⟨Z2905,(R (R Z7557 u46 46) u110 110),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z551 4),(R Z4303 u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1394,(R (R Z5379 u106 106) u124 124),Z1394,Z1394⟩,⟨(R Z2316 u46 46),Z6114,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),(R Z7786 u64 64),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64),(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z747 79),Z4546,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u65 Z1698 65),Z5568,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u58 58),(R Z6538 u30 30),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3477⟩⟩,⟨⟨⟨Z88,Z3756,Z88,Z88⟩,⟨(R u117 Z1056 117),(R Z4723 u124 124),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1963,(R Z5749 u127 127),Z1963,Z1963⟩,⟨(R u53 Z2758 53),Z7227,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4147,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5177 u127 127),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u57 Z2100 57),Z5853,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2931 121),(R Z7646 u30 30),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z595,Z4392,Z595,Z595⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5405 u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2426 u15 15) u43 43),Z6238,(R (R Z2426 u15 15) u43 43),(R (R Z2426 u15 15) u43 43)⟩,⟨(R (R (R Z3313 u96 96) u124 124) u127 127),(R Z7836 u64 64),(R (R (R Z3313 u96 96) u124 124) u127 127),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R (R Z4578 u106 106) u124 124),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R Z1762 u106 106),(R Z5584 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2661,Z6654,Z2661,Z2661⟩,Z3534⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3799,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1113,Z5083,Z1113,Z1113⟩,⟨Z2004,(R Z5775 u106 106),Z2004,Z2004⟩,⟨Z2805,(R (R (R Z7394 u46 46) u64 64) u110 110),Z2805,Z2805⟩⟩,⟨⟨Z384,(R Z4177 u124 124),Z384,Z384⟩,⟨(R Z1312 u58 58),Z5328,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R u107 Z2217 107),(R Z5869 u124 124),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u121 Z2979 121),(R Z7695 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4413,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1531,Z5526,Z1531,Z1531⟩,⟨(R (R Z2475 u46 46) u64 64),Z6358,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3355⟩,⟨⟨Z873,Z4633,Z873,Z873⟩,⟨(R u4 Z1825 4),(R Z5684 u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2683,Z6737,Z2683,Z2683⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3837,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u87 Z1164 87),(R Z5128 u106 106),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2034,Z5819,Z2034,Z2034⟩,⟨Z2878,(R Z7478 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z428 65),Z4270,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,(R Z5360 u124 124),Z1338,Z1338⟩,⟨(R u107 Z2240 107),Z6022,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3075 u58 58) u64 64),(R Z7731 u64 64),(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4504 u124 124),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z5544 u106 106),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2505,(R Z6490 u64 64),Z2505,Z2505⟩,Z3418⟩,⟨⟨(R Z940 u23 23),Z4667,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u68 Z1862 68),Z5703,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2722 53),(R Z6916 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3727,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R Z4705 u127 127),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1917 117),Z5736,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),(R Z7035 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z274 78),Z3881,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1212 87),(R Z5155 u106 106),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2073,Z5839,Z2073,Z2073⟩,⟨Z2909,Z7576,Z2909,Z2909⟩⟩,⟨⟨(R u4 Z561 4),(R Z4310 u127 127),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u27 Z1401 27) 32),Z5391,(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩,⟨Z2321,Z6162,Z2321,Z2321⟩,⟨Z3206,(R Z7807 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u79 Z751 79),(R Z4551 u127 127),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1720,Z5572,Z1720,Z1720⟩,⟨Z2609,(R (R (R Z6556 u30 30) u46 46) u110 110),Z2609,Z2609⟩,Z3491⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3762,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z4727 u124 124) u127 127),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1973,(R Z5761 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2762 53),(R (R (R Z7253 u30 30) u46 46) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4151 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),Z5181,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5857 u124 124),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2935 121),(R (R Z7656 u46 46) u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4398,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1469 u30 30),Z5410,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2432 107),Z6286,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3317,(R Z7842 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z797 78),(R Z4582 u106 106),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1771,Z5655,Z1771,Z1771⟩,⟨Z2666,(R Z6670 u64 64),Z2666,Z2666⟩,Z3550⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3806,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1123,(R Z5087 u127 127),Z1123,Z1123⟩,⟨Z2010,(R Z5779 u106 106),Z2010,Z2010⟩,⟨(R u53 Z2809 53),(R (R Z7430 u46 46) u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4181,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1320,Z5333,Z1320,Z1320⟩,⟨(R u107 Z2222 107),Z5954,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u57 Z3000 57),Z7702,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4417 u127 127),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1535,Z5530,Z1535,Z1535⟩,⟨Z2485,Z6394,Z2485,Z2485⟩,Z3373⟩,⟨⟨Z887,(R Z4640 u124 124),Z887,Z887⟩,⟨(R u4 Z1833 4),Z5691,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2692,Z6823,Z2692,Z2692⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3858,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1172 87),Z5136,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2044,Z5823,Z2044,Z2044⟩,⟨(R Z2884 u64 64),(R Z7488 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z456,(R Z4276 u106 106),Z456,Z456⟩,⟨(R u27 Z1346 27),Z5365,(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2255,Z6042,Z2255,Z2255⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7750 u30 30) u46 46) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4511 u127 127),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u32 Z1623 32),(R (R Z5548 u106 106) u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6498,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3427⟩,⟨⟨(R Z967 u91 91),(R Z4672 u127 127),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1871,(R Z5707 u127 127),Z1871,Z1871⟩,⟨(R u53 Z2726 53),Z6948,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3691,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),(R Z4682 u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1887 53),(R (R Z5714 u106 106) u124 124),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2734 53),(R Z6991 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3864,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1180 87),Z5142,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2055,Z5828,Z2055,Z2055⟩,⟨Z2897,(R (R (R Z7527 u30 30) u46 46) u110 110),Z2897,Z2897⟩⟩,⟨⟨(R u78 Z478 78),Z4290,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u27 Z1359 27),Z5371,(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨(R Z2266 u43 43),(R Z6062 u30 30),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7764 u30 30) u46 46) u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z740 79),Z4528,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5561,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6519 u46 46) u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3445⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3737,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,Z4714,Z1023,Z1023⟩,⟨(R Z1945 u46 46),(R Z5742 u127 127),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2751 117),(R Z7127 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z3886,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R Z1234 u96 96),Z5168,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2080,(R Z5846 u127 127),Z2080,Z2080⟩,⟨(R u57 Z2921 57),(R Z7622 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4377,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1410,(R Z5396 u127 127),Z1410,Z1410⟩,⟨Z2347,Z6182,Z2347,Z2347⟩,⟨(R Z3233 u64 64),(R (R Z7819 u46 46) u110 110),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u79 Z756 79),(R Z4566 u106 106),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1735,Z5577,Z1735,Z1735⟩,⟨Z2621,(R Z6597 u64 64),Z2621,Z2621⟩,Z3501⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3780,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1079,(R Z4732 u127 127),Z1079,Z1079⟩,⟨Z1982,(R (R Z5767 u106 106) u127 127),Z1982,Z1982⟩,⟨(R u117 Z2783 117),(R Z7282 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4160,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1288,(R Z5186 u127 127),Z1288,Z1288⟩,⟨Z2145,(R Z5862 u127 127),Z2145,Z2145⟩,⟨(R u121 Z2940 121),Z7675,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4404,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1475,(R Z5415 u124 124),Z1475,Z1475⟩,⟨(R u79 Z2442 79),Z6326,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3331,(R Z7852 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4587 u106 106) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1796 107),(R Z5666 u106 106),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2673,(R (R Z6694 u46 46) u110 110),Z2673,Z2673⟩,Z3570⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3827,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1128,Z5108,Z1128,Z1128⟩,⟨Z2026,(R Z5784 u106 106),Z2026,Z2026⟩,⟨(R u117 Z2835 117),(R (R (R Z7449 u30 30) u46 46) u110 110),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4188 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1330,Z5338,Z1330,Z1330⟩,⟨(R u107 Z2232 107),Z5978,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7717 u64 64),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4476 u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u78 Z1546 78),Z5536,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2498,(R (R Z6434 u46 46) u110 110),Z2498,Z2498⟩,Z3384⟩,⟨⟨Z908,(R Z4646 u127 127),Z908,Z908⟩,⟨(R u68 Z1848 68),Z5696,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R Z2713 u124 124),(R (R Z6852 u46 46) u110 110),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R Z4692 u127 127),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),Z5726,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),(R (R Z7018 u46 46) u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z238,Z3874,Z238,Z238⟩,⟨(R u32 Z1196 32),(R Z5147 u127 127),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2062,(R Z5832 u124 124),Z2062,Z2062⟩,⟨Z2902,(R (R Z7542 u46 46) u110 110),Z2902,Z2902⟩⟩,⟨⟨(R u107 (R u79 Z526 79) 107),Z4300,(R u107 (R u79 Z526 79) 107),(R u107 (R u79 Z526 79) 107)⟩,⟨(R u27 Z1365 27),(R Z5376 u106 106),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6094,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),(R Z7775 u64 64),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64),(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4542 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u65 Z1689 65),(R Z5565 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R Z6531 u64 64),Z2576,Z2576⟩,Z3471⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3750,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1043 53),(R Z4720 u127 127),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1951,(R Z5746 u127 127),Z1951,Z1951⟩,⟨(R u53 Z2755 53),(R (R (R Z7169 u46 46) u64 64) u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u79 Z322 79),Z4142,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u57 Z1244 57),Z5172,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2089 57),(R Z5850 u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2928 57),Z7641,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4382 u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5402 u127 127),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2409,Z6214,Z2409,Z2409⟩,⟨Z3304,(R (R (R Z7829 u46 46) u64 64) u110 110),Z3304,Z3304⟩⟩,⟨⟨(R u32 Z778 32),(R Z4574 u106 106),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1750,(R Z5581 u124 124),Z1750,Z1750⟩,⟨Z2639,Z6634,Z2639,Z2639⟩,Z3528⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3787,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1100 u30 30),Z5080,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1995,(R Z5772 u106 106),Z1995,Z1995⟩,⟨(R u117 Z2787 117),(R Z7352 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4173,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1302,(R Z5190 u124 124),Z1302,Z1302⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5866 u124 124),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2944 121),(R Z7689 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u79 Z637 79),Z4408,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1497,(R Z5522 u106 106),Z1497,Z1497⟩,⟨Z2461,(R Z6346 u64 64),Z2461,Z2461⟩,Z3351⟩,⟨⟨Z864,Z4626,Z864,Z864⟩,⟨(R u107 Z1808 107),(R (R Z5671 u106 106) u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2679,(R Z6708 u64 64),Z2679,Z2679⟩,Z3589⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3832,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1160 87),(R Z5112 u124 124),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2030,(R (R Z5788 u106 106) u127 127),Z2030,Z2030⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7471,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4265,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1335,Z5356,Z1335,Z1335⟩,⟨(R u107 Z2237 107),Z6002,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3072,(R (R Z7723 u46 46) u110 110),Z3072,Z3072⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4499,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u32 Z1557 32),Z5540,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2502 u110 110),Z6470,(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3412⟩,⟨⟨Z915,(R Z4662 u124 124),Z915,Z915⟩,⟨(R u68 Z1857 68),Z5700,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2717 u124 124),(R (R (R Z6880 u46 46) u64 64) u110 110),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3715,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),Z4701,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1911 117),Z5730,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2742 117),(R Z7030 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3878,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1205 u23 23),(R Z5152 u106 106),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2067,(R (R Z5836 u124 124) u127 127),Z2067,Z2067⟩,⟨Z2906,(R (R (R Z7563 u46 46) u64 64) u110 110),Z2906,Z2906⟩⟩,⟨⟨(R u4 Z555 4),(R Z4304 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R Z5380 u106 106),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩,⟨(R Z2318 u46 46),(R Z6130 u30 30),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3197,(R (R Z7791 u46 46) u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z748 79),Z4547,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1706,(R Z5569 u124 124),Z1706,Z1706⟩,⟨Z2602,(R Z6546 u30 30),Z2602,Z2602⟩,Z3483⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3757,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1058 117),(R Z4724 u124 124),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1966,(R Z5750 u124 124),Z1966,Z1966⟩,⟨(R u53 Z2759 53),Z7242,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4148,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1253 57),Z5178,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2102 57),(R Z5854 u124 124),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2932 121),(R (R (R Z7648 u30 30) u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z599,Z4393,Z599,Z599⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5407 u127 127),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u107 Z2428 107),Z6250,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨(R (R Z3314 u96 96) u127 127),(R (R Z7837 u46 46) u110 110),(R (R Z3314 u96 96) u127 127),(R (R Z3314 u96 96) u127 127)⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R Z4579 u106 106) u124 124),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R Z1763 u106 106),(R (R Z5585 u124 124) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2662,(R (R Z6658 u46 46) u110 110),Z2662,Z2662⟩,Z3546⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3800,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1114,Z5084,Z1114,Z1114⟩,⟨Z2005,(R (R Z5776 u106 106) u124 124),Z2005,Z2005⟩,⟨Z2806,(R Z7397 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z387,(R Z4178 u124 124),Z387,Z387⟩,⟨(R (R Z1313 u30 30) u58 58),Z5329,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u107 Z2219 107),(R (R Z5870 u124 124) u127 127),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u121 Z2981 121),(R (R Z7696 u30 30) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z644,Z4414,Z644,Z644⟩,⟨(R u78 Z1532 78),Z5527,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6362 u30 30),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3357⟩,⟨⟨Z879,Z4635,Z879,Z879⟩,⟨(R u4 Z1827 4),Z5685,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2684,Z6781,Z2684,Z2684⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3839,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1165 87),Z5132,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2035,(R Z5820 u124 124),Z2035,Z2035⟩,⟨(R Z2880 u64 64),(R Z7482 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z436,Z4271,Z436,Z436⟩,⟨Z1339,Z5361,Z1339,Z1339⟩,⟨(R u107 Z2241 107),(R Z6028 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3077 u64 64),(R (R (R Z7737 u30 30) u46 46) u110 110),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u79 Z732 79),Z4506,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u32 Z1611 32),(R Z5545 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2506 u110 110),(R Z6493 u30 30),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3422⟩,⟨⟨(R u87 Z944 87),Z4668,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u68 Z1863 68),(R Z5704 u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2723 53),Z6935,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3729,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R Z4707 u127 127),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1919,(R Z5737 u127 127),Z1919,Z1919⟩,⟨(R u117 Z2747 117),Z7071,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z277,Z3882,Z277,Z277⟩,⟨(R u87 Z1215 87),(R (R Z5156 u106 106) u127 127),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2076,(R Z5840 u124 124),Z2076,Z2076⟩,⟨Z2910,Z7586,Z2910,Z2910⟩⟩,⟨⟨(R u4 Z563 4),(R Z4311 u127 127),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 Z1405 32),Z5392,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2342 u110 110),(R Z6166 u64 64),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3207 u110 110),(R Z7811 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4552 u127 127),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1723,Z5573,Z1723,Z1723⟩,⟨Z2610,(R Z6562 u30 30),Z2610,Z2610⟩,Z3493⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3763,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z4728 u124 124) u127 127),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z1974 u110 110),(R Z5762 u106 106),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2763 53),(R (R Z7261 u46 46) u110 110),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4152 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),(R Z5182 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2126 121),Z5858,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2936 121),(R Z7659 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4400,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1470 u30 30),(R Z5411 u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 (R u79 Z2434 79) 107),Z6302,(R u107 (R u79 Z2434 79) 107),(R u107 (R u79 Z2434 79) 107)⟩,⟨Z3319,(R (R (R Z7845 u46 46) u64 64) u110 110),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z814 1),(R Z4583 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1787 u43 43),(R Z5660 u124 124),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2667,(R (R Z6674 u46 46) u110 110),Z2667,Z2667⟩,Z3563⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3808,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1124,Z5103,Z1124,Z1124⟩,⟨Z2012,(R (R Z5780 u106 106) u124 124),Z2012,Z2012⟩,⟨(R u53 Z2817 53),(R Z7433 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z396 1),Z4182,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1325,Z5334,Z1325,Z1325⟩,⟨(R u107 Z2223 107),Z5958,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u57 Z3001 57),(R Z7704 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4418 u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1536 78),(R Z5531 u127 127),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2486,(R Z6398 u64 64),Z2486,Z2486⟩,Z3375⟩,⟨⟨Z888,Z4641,Z888,Z888⟩,⟨(R u4 Z1834 4),(R Z5692 u127 127),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2693,(R Z6828 u64 64),Z2693,Z2693⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3859,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1176 87),(R Z5137 u127 127),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2045,Z5824,Z2045,Z2045⟩,⟨(R Z2885 u64 64),(R Z7511 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z461 u14 14),Z4281,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u27 Z1348 27),Z5366,(R u27 Z1348 27),(R u27 Z1348 27)⟩,⟨Z2256,Z6046,Z2256,Z2256⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R (R Z7755 u30 30) u46 46) u110 110),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4512 u127 127),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5549 u106 106),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6510,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3428⟩,⟨⟨Z970,Z4674,Z970,Z970⟩,⟨(R u53 Z1874 53),(R Z5709 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2728 53),(R Z6970 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33134 ok33134)
