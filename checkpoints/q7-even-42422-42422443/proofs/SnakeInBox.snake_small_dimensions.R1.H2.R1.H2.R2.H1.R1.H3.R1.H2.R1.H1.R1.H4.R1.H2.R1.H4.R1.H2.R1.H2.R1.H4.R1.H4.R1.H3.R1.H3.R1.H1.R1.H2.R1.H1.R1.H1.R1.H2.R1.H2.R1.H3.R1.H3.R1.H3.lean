import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s17610 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963883575726948410) (lf 90117) (lf 90117)) (node (lf 90673421238059478307602444) (lf 990876589812301836) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 811043) (lf 3424599)) (node (node (lf 10403045515) (lf 1117015861346893920) (lf 10403045515) (lf 10403045515)) (node (lf 14161584323) (lf 96766955749396) (lf 14161584323) (lf 14161584323)) (lf 1941731) (lf 9060057116)) (node (node (lf 118207768879251) (lf 1022431474689376278) (lf 118207768879251) (lf 118207768879251)) (node (lf 130306960629901) (lf 7969822190140798730272) (lf 130306960629901) (lf 130306960629901)) (lf 2007251) (lf 1080990363466727526)) (node (node (lf 1297089471455625232) (lf 1022424879901212728) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 119311441649815) (lf 14765457464) (lf 119311441649815) (lf 119311441649815)) (lf 3211529) (lf 136347898544156))) (node (node (node (lf 7158066364012550996100) (lf 123153758814266) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825508373) (lf 108861046964236) (lf 3825508373) (lf 3825508373)) (lf 9003074083391570215076) (lf 3424613)) (node (node (lf 9961448974183116652550) (lf 1022399588180606988) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 127008023060679) (lf 6789095455934860443670) (lf 127008023060679) (lf 127008023060679)) (lf 7315693645) (lf 9060728860)) (node (node (lf 10805780631) (lf 1044959918455324698) (lf 10805780631) (lf 10805780631)) (node (lf 8781587041621250719886) (lf 8560081973902582349860) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 8121147479) (lf 138546786959388)) (node (node (lf 1026913085091496068) (lf 1022431477776384068) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 103972048137830297584074776) (lf 8560226107782356140102) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3277079) (lf 1035940071326973996))) (node (node (node (lf 1368199) (lf 1026932873683042380) (lf 1368199) (lf 1368199)) (node (lf 136351858360472) (lf 7674638246268285353998) (lf 136351858360472) (lf 136351858360472)) (lf 57731273498665) (lf 3457393)) (node (node (lf 5436219409) (lf 1022399588314824718) (lf 5436219409) (lf 5436219409)) (node (lf 7047094345) (lf 87971265249306) (lf 7047094345) (lf 7047094345)) (lf 8523735143) (lf 112159112134714)) (node (node (lf 15944730714125) (lf 1022408385884373028) (lf 15944730714125) (lf 15944730714125)) (node (lf 132505178595529) (lf 8560081975002093977638) (lf 132505178595529) (lf 132505178595529)) (lf 1693419988264353848) (lf 1117004865827602460)) (node (node (lf 3825541159) (lf 16846028880) (lf 3825541159) (lf 3825541159)) (lf 23220273178) (lf 3375413) (lf 131949851967532))) (node (node (node (lf 1646725) (lf 1117005965742243918) (lf 1646725) (lf 1646725)) (node (lf 68723570745373) (lf 6936669407425293664276) (lf 68723570745373) (lf 68723570745373)) (lf 8855486620552901755048) (lf 3391869)) (node (node (lf 14161191059) (lf 1022420479438716948) (lf 14161191059) (lf 14161191059)) (node (lf 13893214411) (lf 114359544709146) (lf 13893214411) (lf 13893214411)) (lf 132507192074449) (lf 1035945571099918422)) (node (node (lf 1826977) (lf 1022431475763118118) (lf 1826977) (lf 1826977)) (node (lf 14430134467) (lf 107763951239216) (lf 14430134467) (lf 14430134467)) (lf 139104664395965) (lf 1035951066443415580)) (node (node (lf 15637815465) (lf 6493893502061884063756) (lf 15637815465) (lf 15637815465)) (lf 193520556769360) (lf 3342661) (lf 117656200593454)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135020364117164090) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450033) (lf 87970325725196) (lf 1450033) (lf 1450033)) (lf 1859747) (lf 3359067)) (node (node (lf 13624369291) (lf 9298276031209849946212) (lf 13624369291) (lf 13624369291)) (node (lf 97926681079912863791333380) (lf 999906879348441108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1958091) (lf 117656804573212)) (node (node (lf 1253401) (lf 138003608682518) (lf 1253401) (lf 1253401)) (node (lf 8707854107422429315212) (lf 107762877497376) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056419) (lf 1135043454465704056)) (node (node (lf 1319057) (lf 138003608961080) (lf 1319057) (lf 1319057)) (node (lf 122609976533143) (lf 107764756545596) (lf 122609976533143) (lf 122609976533143)) (lf 3326217) (lf 126450682675244))) (node (node (node (lf 303109) (lf 126452293746746) (lf 303109) (lf 303109)) (node (lf 169328817504276) (lf 14765096972) (lf 169328817504276) (lf 169328817504276)) (lf 108203214782563297027211302) (lf 3359079)) (node (node (lf 13892706443) (lf 1022408384273760268) (lf 13892706443) (lf 13892706443)) (node (lf 8486466154191170060422) (lf 87970996813846) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7315497005) (lf 113258623778860)) (node (node (lf 12416393365) (lf 1022413883174158368) (lf 12416393365) (lf 12416393365)) (node (lf 53331750412365) (lf 8560118002699601379364) (lf 53331750412365) (lf 53331750412365)) (lf 1040503) (lf 138546786975772)) (node (node (lf 1368103) (lf 16845930564) (lf 1368103) (lf 1368103)) (node (lf 136903762043033) (lf 14899871824) (lf 136903762043033) (lf 136903762043033)) (lf 3244321) (lf 113258154016812))) (node (node (node (lf 335879) (lf 1135019264740130892) (lf 335879) (lf 335879)) (node (lf 1414163272302936090) (lf 107761669537806) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 108807751488355205353373736) (lf 3424627)) (node (node (lf 10805715085) (lf 1022420479036063758) (lf 10805715085) (lf 10805715085)) (node (lf 14564270279) (lf 990883187821690906) (lf 14564270279) (lf 14564270279)) (lf 8523735087) (lf 138547391594554)) (node (node (lf 33537319477269) (lf 1130506871569350692) (lf 33537319477269) (lf 33537319477269)) (node (lf 123709085556937) (lf 101166210285606) (lf 123709085556937) (lf 123709085556937)) (lf 1121531563521933496) (lf 1026933971449659420)) (node (node (lf 7046766629) (lf 1044959922616074328) (lf 7046766629) (lf 7046766629)) (lf 15034196172) (lf 3506485) (lf 117653516009518))) (node (node (node (lf 1384601) (lf 1026938371241181270) (lf 1384601) (lf 1384601)) (node (lf 1548449) (lf 6051252713483388846100) (lf 1548449) (lf 1548449)) (lf 909421) (lf 3506557)) (node (node (lf 12013756563) (lf 1022435872601735188) (lf 12013756563) (lf 12013756563)) (node (lf 42336231399437) (lf 127553684439066) (lf 42336231399437) (lf 42336231399437)) (lf 132506789224625) (lf 1117015860944044039)) (node (node (lf 1826971) (lf 1044959919260631078) (lf 1826971) (lf 1826971)) (node (lf 22817734676) (lf 114361021104176) (lf 22817734676) (lf 22817734676)) (lf 1139548160517701820) (lf 123153758814236)) (node (node (lf 3959808043) (lf 6051198665889813790732) (lf 3959808043) (lf 3959808043)) (lf 123710025212065) (lf 3440973) (lf 131949851967534)))) (node (node (node (node (lf 1204359) (lf 1080981565829988410) (lf 1204359) (lf 1204359)) (node (lf 11216124826914795094032) (lf 990883186882166796) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 13134568226422340206628) (lf 3490139)) (node (node (lf 81000833945388945089052676) (lf 1117019159881777254) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1026930679425286276) (lf 114359142055956) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2056363) (lf 136348368306204)) (node (node (lf 5972893719) (lf 1022405086678351898) (lf 5972893719) (lf 5972893719)) (node (lf 114912858300615) (lf 14765260832) (lf 114912858300615) (lf 114912858300615)) (lf 1859763) (lf 3892674588)) (node (node (lf 11476967587) (lf 1022425979681292348) (lf 11476967587) (lf 11476967587)) (node (lf 9076798002144061571222) (lf 14765490236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211535) (lf 117653516009516))) (node (node (node (lf 1351813) (lf 1135043453861691450) (lf 1351813) (lf 1351813)) (node (lf 170432221462550) (lf 6124994650483552600078) (lf 170432221462550) (lf 170432221462550)) (lf 135805189808295) (lf 3309929)) (node (node (lf 2214731791) (lf 1022435872064864268) (lf 2214731791) (lf 2214731791)) (node (lf 4899528773) (lf 990895282181341206) (lf 4899528773) (lf 4899528773)) (lf 16980484325) (lf 136348368306220)) (node (node (lf 14564139161) (lf 1022425977802244128) (lf 14564139161) (lf 14564139161)) (node (lf 101553310987325458780586000) (lf 8560136017098110894116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16712130791) (lf 123151745237020)) (node (node (lf 92370185240710) (lf 1044959921408114758) (lf 92370185240710) (lf 92370185240710)) (node (lf 1008925627905540248) (lf 15571058792) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3457325) (lf 117656200593452))) (node (node (node (lf 79791760605869320014184452) (lf 9150548944137946316878) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 4094124061) (lf 14765113358) (lf 4094124061) (lf 4094124061)) (lf 132506789404841) (lf 3375481)) (node (node (lf 14027071633) (lf 124809334865934) (lf 14027071633) (lf 14027071633)) (node (lf 15638012101) (lf 96767358402586) (lf 15638012101) (lf 15638012101)) (lf 16040911055) (lf 1035940073407561804)) (node (node (lf 10805797007) (lf 124809335046180) (lf 10805797007) (lf 10805797007)) (node (lf 132505178579089) (lf 14765309990) (lf 132505178579089) (lf 132505178579089)) (lf 1121530463204868280) (lf 1135020364117164060)) (node (node (lf 11342766245) (lf 127558584336488) (lf 11342766245) (lf 11342766245)) (lf 138553499295948) (lf 3359035) (lf 138546787074094))) (node (node (node (lf 1006739467) (lf 9298239994716249522262) (lf 1006739467) (lf 1006739467)) (node (lf 12685090993) (lf 999887088138846228) (lf 12685090993) (lf 12685090993)) (lf 909411) (lf 3408255)) (node (node (lf 1946361877) (lf 15234924564) (lf 1946361877) (lf 1946361877)) (node (lf 12249124496039062568972) (lf 90170691190816) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1085498367919390896) (lf 1080989263820882020)) (node (node (lf 1826959) (lf 1022420481317765168) (lf 1826959) (lf 1826959)) (node (lf 65426780905495) (lf 990895284463042616) (lf 65426780905495) (lf 65426780905495)) (lf 210015244697710) (lf 125352782102556)) (node (node (lf 26941055082509) (lf 7674512144379207122956) (lf 26941055082509) (lf 26941055082509)) (lf 123709890896033) (lf 3178833) (lf 927853678659469370)))) (node (node (node (node (lf 1597579) (lf 1026943867054456890) (lf 1597579) (lf 1597579)) (node (lf 131953274978448) (lf 999900281741705228) (lf 131953274978448) (lf 131953274978448)) (lf 9003074085041039229124) (lf 3440993)) (node (node (lf 918813498284261508) (lf 1135043453995942008) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 56630687948871) (lf 1044957169273602068) (lf 56630687948871) (lf 56630687948871)) (lf 8389533805) (lf 138547525812252)) (node (node (lf 3825475609) (lf 1022425977399590938) (lf 3825475609) (lf 3825475609)) (node (lf 122609573945487) (lf 91270471270436) (lf 122609573945487) (lf 122609573945487)) (lf 16980549861) (lf 123151745122332)) (node (node (lf 8338730055520019054755) (lf 1044959920737026108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1777753) (lf 8560181070686570725444) (lf 1777753) (lf 1777753)) (lf 3326223) (lf 136347495383084))) (node (node (node (lf 319495) (lf 8486466156383682871372) (lf 319495) (lf 319495)) (node (lf 991289) (lf 87970459942926) (lf 991289) (lf 991289)) (lf 9076870067985174806694) (lf 3539307)) (node (node (lf 3288473613) (lf 9396051980) (lf 3288473613) (lf 3288473613)) (node (lf 5436416069) (lf 14765178902) (lf 5436416069) (lf 5436416069)) (lf 7584211047) (lf 117656804573230)) (node (node (lf 10403070090) (lf 1044959918857977888) (lf 10403070090) (lf 10403070090)) (node (lf 123709085573325) (lf 999907979933827108) (lf 123709085573325) (lf 123709085573325)) (lf 66528440164409) (lf 8456192028)) (node (node (lf 126455045701766) (lf 124809335406672) (lf 126455045701766) (lf 126455045701766)) (lf 1117015867454455960) (lf 3457327) (lf 1135032458745249836))) (node (node (node (lf 1646727) (lf 9298185947122674466894) (lf 1646727) (lf 1646727)) (node (lf 68723570860061) (lf 6789077440436839301140) (lf 68723570860061) (lf 68723570860061)) (lf 136905372803273) (lf 3473785)) (node (node (lf 1812127763) (lf 1022401787740766228) (lf 1812127763) (lf 1812127763)) (node (lf 1663051) (lf 999900282681229338) (lf 1663051) (lf 1663051)) (lf 62129454063665) (lf 1135020364721520718)) (node (node (lf 1319063) (lf 1022418281623388198) (lf 1319063) (lf 1319063)) (node (lf 8265082710607389065360) (lf 8560118009296671146032) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 208915598770236) (lf 1117010363385823260)) (node (node (lf 11879653541) (lf 1859806) (lf 11879653541) (lf 11879653541)) (lf 14967038159) (lf 3506491) (lf 1117005965339246638))) (node (node (node (lf 9597722763) (lf 1135024762298269782) (lf 9597722763) (lf 9597722763)) (node (lf 103366442483872) (lf 990883187419037716) (lf 103366442483872) (lf 103366442483872)) (lf 811051) (lf 3539327)) (node (node (lf 10000416900) (lf 1022407285433204758) (lf 10000416900) (lf 10000416900)) (node (lf 130306155323589) (lf 91270202834976) (lf 130306155323589) (lf 130306155323589)) (lf 24831246434) (lf 1135032459349426276)) (node (node (lf 1297054836503805968) (lf 124809469362224) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 122610110881991) (lf 999913478834225208) (lf 122610110881991) (lf 122610110881991)) (lf 3449251) (lf 1117024657037197340)) (node (node (lf 90671650296583557193433100) (lf 5903633720499123699724) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 1013431976446263456) (lf 3391829) (lf 1080976068271767610))))) (node (node (node (node (node (lf 90119) (lf 1026933971449659450) (lf 90119) (lf 90119)) (node (lf 26941189316623) (lf 84671790792716) (lf 26941189316623) (lf 26941189316623)) (lf 1876195) (lf 3178841)) (node (node (lf 11476787339) (lf 1135030259856408672) (lf 11476787339) (lf 11476787339)) (node (lf 13624729795) (lf 999900282278576148) (lf 13624729795) (lf 13624729795)) (lf 2056429) (lf 8925855772)) (node (node (lf 14429659287) (lf 1022435872735952918) (lf 14429659287) (lf 14429659287)) (node (lf 8707854109071898132676) (lf 999900283083882528) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056439) (lf 1135033558861054054)) (node (node (lf 10625756950164750401552) (lf 1022425979412856888) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 135804250415255) (lf 1044957171689521208) (lf 135804250415255) (lf 135804250415255)) (lf 3227913) (lf 138546921832476))) (node (node (node (lf 1089541) (lf 1080989262411497530) (lf 1089541) (lf 1089541)) (node (lf 4093943829) (lf 999913475881435148) (lf 4093943829) (lf 4093943829)) (lf 1892455) (lf 3457381)) (node (node (lf 9961593089371192508422) (lf 1022401787203895308) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 127008023109831) (lf 84672461881366) (lf 127008023109831) (lf 127008023109831)) (lf 7315693613) (lf 8925855788)) (node (node (lf 12416393367) (lf 15234973722) (lf 12416393367) (lf 12416393367)) (node (lf 8781650092566125297806) (lf 96768029491236) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 991351) (lf 8456077340)) (node (node (lf 1026913085091496068) (lf 124809335308356) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 123709622509769) (lf 14899789894) (lf 123709622509769) (lf 123709622509769)) (lf 3326231) (lf 1080976068271767596))) (node (node (node (lf 1630343) (lf 1035940072937799756) (lf 1630343) (lf 1630343)) (node (lf 172627352576042) (lf 96766553096206) (lf 172627352576042) (lf 172627352576042)) (lf 66528037642343) (lf 3482023)) (node (node (lf 9731956877) (lf 1022408384407977998) (lf 9731956877) (lf 9731956877)) (node (lf 7047159881) (lf 999889287564787738) (lf 7047159881) (lf 7047159881)) (lf 7449927759) (lf 112155286781959)) (node (node (lf 33537051025429) (lf 1022413883442593828) (lf 33537051025429) (lf 33537051025429)) (node (lf 132506252353743) (lf 96768163708966) (lf 132506252353743) (lf 132506252353743)) (lf 136905641107641) (lf 112158642372636)) (node (node (lf 7046766631) (lf 120960775381080) (lf 7046766631) (lf 7046766631)) (lf 23220273178) (lf 3391797) (lf 136347898544172))) (node (node (node (lf 1253521) (lf 1135020364251758670) (lf 1253521) (lf 1253521)) (node (lf 2064573) (lf 990876590349172756) (lf 2064573) (lf 2064573)) (lf 9150634525732254580904) (lf 3416479)) (node (node (lf 10403111059) (lf 1130511268542185492) (lf 10403111059) (lf 10403111059)) (node (lf 13758980235) (lf 118757591285786) (lf 13758980235) (lf 13758980235)) (lf 132507192074417) (lf 1080981567373705302)) (node (node (lf 1269911) (lf 1022435873809694758) (lf 1269911) (lf 1269911)) (node (lf 14430134419) (lf 999907980739133488) (lf 14430134419) (lf 14430134419)) (lf 1139548161054703836) (lf 1080987063388209180)) (node (node (lf 15637881001) (lf 990869992742436876) (lf 15637881001) (lf 15637881001)) (lf 193520556769312) (lf 3162439) (lf 123153758814254)))) (node (node (node (node (lf 1138821) (lf 113258154016826) (lf 1138821) (lf 1138821)) (node (lf 26941189365777) (lf 7231862344203410636812) (lf 26941189365777) (lf 26941189365777)) (lf 1876069) (lf 3391835)) (node (node (lf 7453250302387237781643) (lf 1135032458879664228) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 125907840344261) (lf 107762072190996) (lf 125907840344261) (lf 125907840344261)) (lf 1859787) (lf 125353251864604)) (node (node (lf 1677910037) (lf 1044959918186889238) (lf 1677910037) (lf 1677910037)) (node (lf 1695823) (lf 7674737335355692335136) (lf 1695823) (lf 1695823)) (lf 2056403) (lf 136348368355448)) (node (node (lf 15100813457) (lf 1044959920468590648) (lf 15100813457) (lf 15100813457)) (node (lf 135804116066455) (lf 108864268189756) (lf 135804116066455) (lf 135804116066455)) (lf 3195149) (lf 8456093740))) (node (node (node (lf 565253) (lf 1117024657037197370) (lf 565253) (lf 565253)) (node (lf 3825524759) (lf 14899314700) (lf 3825524759) (lf 3825524759)) (lf 131407277777095) (lf 3408231)) (node (node (lf 927820697673220230) (lf 1022418279878557708) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 8486466157489772093574) (lf 999889287296352278) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 16175177957) (lf 125353251864620)) (node (node (lf 14563877013) (lf 1022418281220735008) (lf 14563877013) (lf 14563877013)) (node (lf 62127843434573) (lf 101166076067876) (lf 62127843434573) (lf 62127843434573)) (lf 7986798679) (lf 8456093724)) (node (node (lf 3154436131) (lf 1022431477910601798) (lf 3154436131) (lf 3154436131)) (node (lf 136904298930377) (lf 14899937368) (lf 136904298930377) (lf 136904298930377)) (lf 3277089) (lf 1080981565829988396))) (node (node (node (lf 598023) (lf 8412679181188222074958) (lf 598023) (lf 598023)) (node (lf 172627285327898) (lf 108861181181966) (lf 172627285327898) (lf 172627285327898)) (lf 132506789404901) (lf 3473779)) (node (node (lf 11879456909) (lf 1022425976594284558) (lf 11879456909) (lf 11879456909)) (node (lf 15638012103) (lf 91269800181786) (lf 15638012103) (lf 15638012103)) (lf 7449731119) (lf 8456192005)) (node (node (lf 33537319477261) (lf 1130511269615927332) (lf 33537319477261) (lf 33537319477261)) (node (lf 132505178579145) (lf 103365233573926) (lf 132505178579145) (lf 132505178579145)) (lf 1121531563521802424) (lf 1035941170838618140)) (node (node (lf 3825606697) (lf 14496325720) (lf 3825606697) (lf 3825606697)) (lf 16913268957) (lf 3408183) (lf 123151745237038))) (node (node (node (lf 1646745) (lf 8855473100950141190230) (lf 1646745) (lf 1646745)) (node (lf 1515697) (lf 6789122476433113088020) (lf 1515697) (lf 1515697)) (lf 893027) (lf 3539325)) (node (node (lf 14161240211) (lf 120956211978260) (lf 14161240211) (lf 14161240211)) (node (lf 44535388872717) (lf 6789140497428692369440) (lf 44535388872717) (lf 44535388872717)) (lf 1085498367919587536) (lf 123154228822112)) (node (node (lf 1237135) (lf 15235072038) (lf 1237135) (lf 1237135)) (node (lf 22817570836) (lf 14765391920) (lf 22817570836) (lf 22817570836)) (lf 210015244697710) (lf 1035953265466703900)) (node (node (lf 11476942986) (lf 6493920523659648335884) (lf 11476942986) (lf 11476942986)) (lf 123710025179345) (lf 3457357) (lf 1135043453861691438)))) (node (node (node (node (lf 1335431) (lf 1117010363385823290) (lf 1335431) (lf 1335431)) (node (lf 11216124826914660876304) (lf 999895883695128588) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 13134568224772871192612) (lf 3539291)) (node (node (lf 81000834017446539126980612) (lf 1135033558391292006) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1026932878448541828) (lf 999917874464882708) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 9224444023323630321834) (lf 136347495137287)) (node (node (lf 2214797333) (lf 1022408385213284378) (lf 2214797333) (lf 2214797333)) (node (lf 122609573945543) (lf 14899478560) (lf 122609573945543) (lf 122609573945543)) (lf 9224480056518695862450) (lf 112155286667292)) (node (node (lf 12013838499) (lf 1022435875286089788) (lf 12013838499) (lf 12013838499)) (node (lf 9076770979996205891734) (lf 14899707964) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3244303) (lf 123151745237036))) (node (node (node (lf 1613957) (lf 136347898544186) (lf 1613957) (lf 1613957)) (node (lf 1515577) (lf 82472901722126) (lf 1515577) (lf 1515577)) (lf 9076870068535266394310) (lf 3359083)) (node (node (lf 3288473615) (lf 122055186735116) (lf 3288473615) (lf 3288473615)) (node (lf 5436416071) (lf 103364159832086) (lf 5436416071) (lf 5436416071)) (lf 15906676941) (lf 138547391594540)) (node (node (lf 3959660571) (lf 1022431475360464928) (lf 3959660571) (lf 3959660571)) (node (lf 101553901283135817486237712) (lf 103365099356196) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16712130775) (lf 125351036928028)) (node (node (lf 1035920284480454790) (lf 15235334214) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1117015867454570648) (lf 15571075176) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3506477) (lf 1117015860944044076))) (node (node (node (lf 1187975) (lf 9298122896727891165262) (lf 1187975) (lf 1187975)) (node (lf 8389107771) (lf 14899331086) (lf 8389107771) (lf 8389107771)) (lf 136904835915945) (lf 3408249)) (node (node (lf 14027202705) (lf 1044959917650018318) (lf 14027202705) (lf 14027202705)) (node (lf 14564335817) (lf 7231952423892539605018) (lf 14564335817) (lf 14564335817)) (lf 1974385) (lf 1135019265209892940)) (node (node (lf 1319067) (lf 1044959919126413348) (lf 1319067) (lf 1319067)) (node (lf 132506252353737) (lf 14899527718) (lf 132506252353737) (lf 132506252353737)) (lf 2072827) (lf 113258154016796)) (node (node (lf 11879653543) (lf 1802339) (lf 11879653543) (lf 11879653543)) (lf 123710025162959) (lf 3391803) (lf 8456192046))) (node (node (node (lf 1812045835) (lf 1080981566769725526) (lf 1812045835) (lf 1812045835)) (node (lf 12685090977) (lf 87970862596116) (lf 12685090977) (lf 12685090977)) (lf 909387) (lf 3441023)) (node (node (lf 237589) (lf 16845537300) (lf 237589) (lf 237589)) (node (lf 121510062301387) (lf 6789149504627947126816) (lf 121510062301387) (lf 121510062301387)) (lf 1085498367650955440) (lf 1080989263955099748)) (node (node (lf 999887088542466190) (lf 1130506872374657072) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1540295949653041222) (lf 103366441533496) (lf 1540295949653041222) (lf 1540295949653041222)) (lf 3195139) (lf 1080990361923141660)) (node (node (lf 33538393350157) (lf 990873291277369356) (lf 33538393350157) (lf 33538393350157)) (lf 123709622460577) (lf 3244369) (lf 963882476215304250)))) (node (node (node (node (lf 1335443) (lf 1080987063388209210) (lf 1335443) (lf 1335443)) (node (lf 12013813906) (lf 101164465455116) (lf 12013813906) (lf 12013813906)) (lf 9003074085041039229092) (lf 3514795)) (node (node (lf 112159649513604) (lf 1022395190134030348) (lf 112159649513604) (lf 112159649513604)) (node (lf 98530627489893313900199942) (lf 14899380244) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7584194637) (lf 8455946245)) (node (node (lf 5972959257) (lf 1022431474957811738) (lf 5972959257) (lf 5972959257)) (node (lf 122609439662223) (lf 6789194542823244169252) (lf 122609439662223) (lf 122609439662223)) (lf 2023543) (lf 126450682658844)) (node (node (lf 1351717) (lf 12617277500) (lf 1351717) (lf 1351717)) (node (lf 6510288983) (lf 108864805060676) (lf 6510288983) (lf 6510288983)) (lf 3162391) (lf 138546787074092))) (node (node (node (lf 581639) (lf 9150548943038434689100) (lf 581639) (lf 581639)) (node (lf 8120639529) (lf 999889286759481358) (lf 8120639529) (lf 8120639529)) (lf 1908841) (lf 3285391)) (node (node (lf 5435957261) (lf 15234859020) (lf 5435957261) (lf 5435957261)) (node (lf 5973286981) (lf 14899396630) (lf 5973286981) (lf 5973286981)) (lf 8523751535) (lf 125353251864622)) (node (node (lf 18143888236565) (lf 10738229280) (lf 18143888236565) (lf 18143888236565)) (node (lf 132505178595533) (lf 999913477492047908) (lf 132505178595533) (lf 132505178595533)) (lf 66527500640313) (lf 927853678659469340)) (node (node (lf 1384489) (lf 124809469624400) (lf 1384489) (lf 1384489)) (lf 2834506) (lf 3211569) (lf 125352782102572))) (node (node (node (lf 1187973) (lf 1026933973194670158) (lf 1187973) (lf 1187973)) (node (lf 4094009373) (lf 999881590580625428) (lf 4094009373) (lf 4094009373)) (lf 136905372803241) (lf 3187075)) (node (node (lf 10134659219) (lf 1022405086275698708) (lf 10134659219) (lf 10134659219)) (node (lf 5302231115) (lf 101165404979226) (lf 5302231115) (lf 5302231115)) (lf 13577312605488510992464) (lf 113258624172110)) (node (node (lf 14966595735) (lf 1022420480646676518) (lf 14966595735) (lf 14966595735)) (node (lf 8855446076609906966672) (lf 101166881374256) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 25502392380) (lf 1135024762163740700)) (node (node (lf 12416524453) (lf 2056414) (lf 12416524453) (lf 12416524453)) (lf 123160269340878) (lf 3522875) (lf 1135020364117164078))) (node (node (node (lf 10403029131) (lf 1026943868799320160) (lf 10403029131) (lf 10403029131)) (node (lf 4765294659) (lf 999890386673778708) (lf 4765294659) (lf 4765294659)) (lf 614443) (lf 136348368306183)) (node (node (lf 10201768068) (lf 1022408384944848918) (lf 10201768068) (lf 10201768068)) (node (lf 130306960662733) (lf 999895885037305888) (lf 130306960662733) (lf 130306960662733)) (lf 2023669) (lf 1135032459483644004)) (node (node (lf 10625756950164750401552) (lf 15235153968) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 135804653084887) (lf 114361557975096) (lf 135804653084887) (lf 135804653084887)) (lf 3514795) (lf 1135039055815114780)) (node (node (lf 90673421238059478307651620) (lf 82472767504396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 827491) (lf 3424597) (lf 1117004865827602490))))) (node (node (node (node (node (lf 155659) (lf 1080977167783411770) (lf 155659) (lf 155659)) (node (lf 11142328842871013457958) (lf 6493974566855176880140) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 1892579) (lf 3227993)) (node (node (lf 13624270987) (lf 1035953267077333092) (lf 13624270987) (lf 13624270987)) (node (lf 1613893) (lf 101165002326036) (lf 1613893) (lf 1613893)) (lf 1958115) (lf 8925954076)) (node (node (lf 14429642899) (lf 124809334931478) (lf 14429642899) (lf 14429642899)) (node (lf 8707800064226900869260) (lf 101165807632416) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023651) (lf 1135039056419192944)) (node (node (lf 1319065) (lf 1022431476971077688) (lf 1319065) (lf 1319065)) (node (lf 118211661586583) (lf 14899675192) (lf 118211661586583) (lf 118211661586583)) (lf 3260681) (lf 112155286683692))) (node (node (node (lf 106501) (lf 1135032458745249850) (lf 106501) (lf 106501)) (node (lf 169328817668132) (lf 114358605185036) (lf 169328817668132) (lf 169328817668132)) (lf 57731273252903) (lf 3506533)) (node (node (lf 81605370723237347941498886) (lf 1022405085738827788) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 7896134315035445444742) (lf 6789122477532624715798) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 8389501005) (lf 8925954092)) (node (node (lf 14563877015) (lf 1022407286104293408) (lf 14563877015) (lf 14563877015)) (node (lf 8781650092566125265038) (lf 990893084097576996) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8523800679) (lf 113254932529180)) (node (node (lf 125355399856260) (lf 1044959921273897028) (lf 125355399856260) (lf 125355399856260)) (node (lf 136904298930391) (lf 127556637229126) (lf 136904298930391) (lf 136904298930391)) (lf 3178785) (lf 112158642372652))) (node (node (node (lf 139271) (lf 1080976069211586636) (lf 139271) (lf 139271)) (node (lf 172627352576026) (lf 101164599672846) (lf 172627352576026) (lf 172627352576026)) (lf 66528037642341) (lf 3359091)) (node (node (lf 11879456911) (lf 1022413881966198798) (lf 11879456911) (lf 11879456911)) (node (lf 13490512069) (lf 90170288537626) (lf 13490512069) (lf 13490512069)) (lf 7449927727) (lf 125353251864634)) (node (node (lf 33537051025421) (lf 1022418281489170468) (lf 33537051025421) (lf 33537051025421)) (node (lf 123709085573265) (lf 999900283486535718) (lf 123709085573265) (lf 123709085573265)) (lf 136904835801273) (lf 963883575726948380)) (node (node (lf 3288670245) (lf 124809335472216) (lf 3288670245) (lf 3288670245)) (lf 139103322218701) (lf 3424565) (lf 138546921832492))) (node (node (node (lf 1384593) (lf 8486529212276024311894) (lf 1384593) (lf 1384593)) (node (lf 1548473) (lf 999883789603913748) (lf 1548473) (lf 1548473)) (lf 9150666052579047833768) (lf 3441021)) (node (node (lf 12013723795) (lf 1022425976996937748) (lf 12013723795) (lf 12013723795)) (node (lf 927853687049044106) (lf 14765211674) (lf 927853687049044106) (lf 927853687049044106)) (lf 132507191877809) (lf 1117010363385823237)) (node (node (lf 1269903) (lf 124809469280294) (lf 1269903) (lf 1269903)) (node (lf 5973254165) (lf 108863462883376) (lf 5973254165) (lf 5973254165)) (lf 1139548161054703804) (lf 1117015860944044060)) (node (node (lf 3154485291) (lf 5682263784414951669772) (lf 3154485291) (lf 3154485291)) (lf 123710025212121) (lf 3342663) (lf 125352782102574)))) (node (node (node (node (lf 1204357) (lf 1008923970718318650) (lf 1204357) (lf 1204357)) (node (lf 62125695688749) (lf 999889286625263628) (lf 62125695688749) (lf 62125695688749)) (lf 57731139018789) (lf 3440987)) (node (node (lf 42334217805837) (lf 1080990362862747750) (lf 42334217805837) (lf 42334217805837)) (node (lf 918844288368394372) (lf 108861583835156) (lf 918844288368394372) (lf 918844288368394372)) (lf 1859755) (lf 126452897726492)) (node (node (lf 2214797335) (lf 15234940950) (lf 2214797335) (lf 2214797335)) (node (lf 44535523106831) (lf 999913477223612448) (lf 44535523106831) (lf 44535523106831)) (lf 2056371) (lf 138547391611004)) (node (node (lf 1843361) (lf 15235219512) (lf 1843361) (lf 1843361)) (node (lf 9076798002144061571270) (lf 114361826410556) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244301) (lf 112155286781996))) (node (node (node (lf 1155205) (lf 1135039055815114810) (lf 1155205) (lf 1155205)) (node (lf 170432221610022) (lf 127552744914956) (lf 170432221610022) (lf 170432221610022)) (lf 131407277777063) (lf 3457383)) (node (node (lf 1187857) (lf 1022425976460066828) (lf 1187857) (lf 1187857)) (node (lf 8486466157489704943750) (lf 90170020102166) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16980517101) (lf 126452763508780)) (node (node (lf 12416458905) (lf 1022420480244023328) (lf 12416458905) (lf 12416458905)) (node (lf 62128917192783) (lf 7231970443788607258660) (lf 62128917192783) (lf 62128917192783)) (lf 974951) (lf 112155286781980)) (node (node (lf 6912598055) (lf 1022435875957178438) (lf 6912598055) (lf 6912598055)) (node (lf 136904298930329) (lf 127557845188696) (lf 136904298930329) (lf 136904298930329)) (lf 3375405) (lf 1117010363385823276))) (node (node (node (lf 204817) (lf 8486466157483194499150) (lf 204817) (lf 204817)) (node (lf 1548349) (lf 114358739402766) (lf 1548349) (lf 1548349)) (lf 136904835916005) (lf 3506547)) (node (node (lf 14026940557) (lf 1022431474152505358) (lf 14026940557) (lf 14026940557)) (node (lf 14027399365) (lf 6789194537325686030362) (lf 14027399365) (lf 14027399365)) (lf 16175194343) (lf 8926511162)) (node (node (lf 33537050976269) (lf 1022431475628900388) (lf 33537050976269) (lf 33537050976269)) (node (lf 132506252353741) (lf 114360350015526) (lf 132506252353741) (lf 132506252353741)) (lf 9187586568371679461560) (lf 1080977167783411740)) (node (node (lf 7046832169) (lf 15235481688) (lf 7046832169) (lf 7046832169)) (lf 138553499295948) (lf 3424567) (lf 126450682773550))) (node (node (node (lf 1646761) (lf 9150621006130030886998) (lf 1646761) (lf 1646761)) (node (lf 1515681) (lf 6936696429023057936404) (lf 1515681) (lf 1515681)) (lf 893003) (lf 3359103)) (node (node (lf 7748434236364146507923) (lf 124809469132820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12249124497688531386436) (lf 6936714450018637217824) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1085498367919587504) (lf 1035953267547095140)) (node (node (lf 14966513807) (lf 16845684774) (lf 14966513807) (lf 14966513807)) (node (lf 1761367) (lf 14899609648) (lf 1761367) (lf 1761367)) (lf 210015244697710) (lf 1080989262411497500)) (node (node (lf 33538124898317) (lf 6936642381429482881036) (lf 33538124898317) (lf 33538124898317)) (lf 123709890961617) (lf 3490125) (lf 136347898544174)))) (node (node (node (node (lf 1204363) (lf 1135024762163740730) (lf 1204363) (lf 1204363)) (node (lf 16174686377) (lf 96766418878476) (lf 16174686377) (lf 16174686377)) (lf 130307766132933) (lf 3318163)) (node (node (lf 81000834017453136398098436) (lf 1117024657439916144) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1026932878649892996) (lf 118757188632596) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1941613) (lf 136348502523932)) (node (node (lf 3825410069) (lf 1022418280818081818) (lf 3825410069) (lf 3825410069)) (node (lf 131405666967751) (lf 127554087092256) (lf 131405666967751) (lf 131405666967751)) (lf 16980582645) (lf 113254932512796)) (node (node (lf 11476983971) (lf 120958896332860) (lf 11476983971) (lf 11476983971)) (node (lf 9076798002144061472918) (lf 127555966140476) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3260687) (lf 125351036928044))) (node (node (node (lf 122887) (lf 138546921832506) (lf 122887) (lf 122887)) (node (lf 466985) (lf 6789095451536813932558) (lf 466985) (lf 466985)) (lf 9076870068535266394278) (lf 3391851)) (node (node (lf 5435957263) (lf 124809469067276) (lf 5435957263) (lf 5435957263)) (node (lf 5973286983) (lf 114359276273686) (lf 5973286983) (lf 5973286983)) (lf 16980484301) (lf 8926511148)) (node (node (lf 3959644179) (lf 1022435873407041568) (lf 3959644179) (lf 3959644179)) (node (lf 101553901350691461298454544) (lf 990899681167441956) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 16577781975) (lf 131948912001052)) (node (node (lf 1035920284480454790) (lf 16845946950) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1117012018962432152) (lf 3522861) (lf 1135030259721961516))) (node (node (node (lf 1253511) (lf 963883578411368526) (lf 1253511) (lf 1253511)) (node (lf 33539064438813) (lf 127552879132686) (lf 33539064438813) (lf 33539064438813)) (lf 136905372803301) (lf 3424633)) (node (node (lf 1204243) (lf 15234875406) (lf 1204243) (lf 1204243)) (node (lf 15638077641) (lf 7305739400187512029210) (lf 15638077641) (lf 15638077641)) (lf 62129856913457) (lf 112159112544332)) (node (node (lf 14966595739) (lf 15235055652) (lf 14966595739) (lf 14966595739)) (node (lf 132506252353681) (lf 990893084902883376) (lf 132506252353681) (lf 132506252353681)) (lf 2072701) (lf 1008923970718318620)) (node (node (lf 12416524455) (lf 1859804) (lf 12416524455) (lf 12416524455)) (lf 15101321431) (lf 3440955) (lf 927853678659469358))) (node (node (node (lf 5033271307) (lf 9298276023513268551766) (lf 5033271307) (lf 5033271307)) (node (lf 12685025441) (lf 90169885884436) (lf 12685025441) (lf 12685025441)) (lf 909355) (lf 3473791)) (node (node (lf 83572884127876) (lf 1022401787874983958) (lf 83572884127876) (lf 83572884127876)) (node (lf 121509793849541) (lf 7969741125347505913888) (lf 121509793849541) (lf 121509793849541)) (lf 1085497268139327664) (lf 1117018060839911524)) (node (node (lf 1318945) (lf 1022431476434206768) (lf 1318945) (lf 1318945)) (node (lf 122610110882003) (lf 999906881764360248) (lf 122610110882003) (lf 122610110882003)) (lf 3260675) (lf 1117019159478976540)) (node (node (lf 59926672416781) (lf 999880490532110348) (lf 59926672416781) (lf 59926672416781)) (lf 1013431976714764448) (lf 3342673) (lf 1008918473160097850)))) (node (node (node (node (lf 1597587) (lf 1117015860944044090) (lf 1597587) (lf 1597587)) (node (lf 4094107685) (lf 990895281510252556) (lf 4094107685) (lf 4094107685)) (lf 8707908163813707907236) (lf 3375461)) (node (node (lf 112159850864772) (lf 666609717308719116) (lf 112159850864772) (lf 112159850864772)) (node (lf 98531217821732469624815622) (lf 127553281785876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7584194605) (lf 8926511132)) (node (node (lf 5973155865) (lf 1022435873004388378) (lf 5973155865) (lf 5973155865)) (node (lf 8781650092566125297862) (lf 990888686051000356) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523817079) (lf 131948911886364)) (node (node (lf 6778363941) (lf 15235252284) (lf 6778363941) (lf 6778363941)) (node (lf 8120901719) (lf 8560226106682844512324) (lf 8120901719) (lf 8120901719)) (lf 3211543) (lf 8456192044))) (node (node (node (lf 1171591) (lf 963882478899740748) (lf 1171591) (lf 1171591)) (node (lf 16711622825) (lf 90169483231246) (lf 16711622825) (lf 16711622825)) (lf 62129454243941) (lf 3375473)) (node (node (lf 3288604689) (lf 16845471756) (lf 3288604689) (lf 3288604689)) (node (lf 7047028805) (lf 127553416003606) (lf 7047028805) (lf 7047028805)) (lf 7584211023) (lf 138547391594542)) (node (node (lf 18143888236557) (lf 15235022880) (lf 18143888236557) (lf 18143888236557)) (node (lf 114912858316945) (lf 14899511332) (lf 114912858316945) (lf 114912858316945)) (lf 1693419988264484952) (lf 1008918473160097820)) (node (node (lf 2751782949) (lf 1044959922079203408) (lf 2751782949) (lf 2751782949)) (lf 2834458) (lf 3260721) (lf 1117019159478976556))) (node (node (node (lf 1253509) (lf 9150621001731984375886) (lf 1253509) (lf 1253509)) (node (lf 8389107757) (lf 82473304375316) (lf 8389107757) (lf 8389107757)) (lf 9150666052579048063176) (lf 3219847)) (node (node (lf 10403094675) (lf 1022407285298987028) (lf 10403094675) (lf 10403094675)) (node (lf 630859) (lf 990895282449776666) (lf 630859) (lf 630859)) (lf 13577312605488510992432) (lf 1008923970718318599)) (node (node (lf 1319055) (lf 1022424878693253158) (lf 1319055) (lf 1319055)) (node (lf 8855446076609906933904) (lf 990895283926171696) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 208915598770236) (lf 117656200593436)) (node (node (lf 15637749925) (lf 15571116136) (lf 15637749925) (lf 15637749925)) (lf 1843297) (lf 3350935) (lf 1117010363385823278))) (node (node (node (lf 11476770955) (lf 1035951068054077536) (lf 11476770955) (lf 11476770955)) (node (lf 13356277955) (lf 91269397528596) (lf 13356277955) (lf 13356277955)) (lf 13355938164704931299370) (lf 138547391594503)) (node (node (lf 1237015) (lf 1022420479572934678) (lf 1237015) (lf 1237015)) (node (lf 121510062301325) (lf 96767761055776) (lf 121510062301325) (lf 121510062301325)) (lf 2056437) (lf 125353252077668)) (node (node (lf 1297089471455658008) (lf 16845766704) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 122610110881943) (lf 999917876880801848) (lf 122610110881943) (lf 122610110881943)) (lf 3383707) (lf 131949851967516)) (node (node (lf 90673421238059478307651596) (lf 5903651734897633214476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 843875) (lf 3473749) (lf 1135019264605519930))))) (node (node (node (node (node (lf 548875) (lf 1117005965339246650) (lf 548875) (lf 548875)) (node (lf 11142328842320922066958) (lf 6936696424625011425292) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 1859779) (lf 3277145)) (node (node (lf 11476885643) (lf 1080989263351119972) (lf 11476885643) (lf 11476885643)) (node (lf 6778626117) (lf 103364025614356) (lf 6778626117) (lf 6778626117)) (lf 2056431) (lf 113258757996572)) (node (node (lf 963853893275631750) (lf 124809469149206) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8707854109071898132620) (lf 103364830920736) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023635) (lf 131950321844336)) (node (node (lf 15100813465) (lf 1022435875017654328) (lf 15100813465) (lf 15100813465)) (node (lf 135804653068487) (lf 8560172059089269456956) (lf 135804653068487) (lf 135804653068487)) (lf 3293449) (lf 117653515911212))) (node (node (node (lf 172037) (lf 125352782102586) (lf 172037) (lf 172037)) (node (lf 169328817668116) (lf 118756651761676) (lf 169328817668116) (lf 169328817668116)) (lf 108203214782563847118798886) (lf 3539301)) (node (node (lf 13892722831) (lf 1022407284762116108) (lf 13892722831) (lf 13892722831)) (node (lf 8486430125394151096454) (lf 7969714098252183502870) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8389500973) (lf 112159112134700)) (node (node (lf 10805780629) (lf 1022408385615937568) (lf 10805780629) (lf 10805780629)) (node (lf 1712209) (lf 999900283352317988) (lf 1712209) (lf 1712209)) (lf 8523800663) (lf 126450682675228)) (node (node (lf 125355601207428) (lf 15235317828) (lf 125355601207428) (lf 125355601207428)) (node (lf 123709622509721) (lf 14765654096) (lf 123709622509721) (lf 123709622509721)) (lf 3211553) (lf 1135020364117164076))) (node (node (node (lf 204807) (lf 1117004866230616140) (lf 204807) (lf 204807)) (node (lf 1414163272302936090) (lf 103363622961166) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 108807751456828358694338600) (lf 3391859)) (node (node (lf 14026940559) (lf 1022418280012775438) (lf 14026940559) (lf 14026940559)) (node (lf 14027399367) (lf 6789149501329412243482) (lf 14027399367) (lf 14027399367)) (lf 8523735119) (lf 125353386082362)) (node (node (lf 18143888187405) (lf 1022420480512458788) (lf 18143888187405) (lf 18143888187405)) (node (lf 132505178595473) (lf 8560118003799113007142) (lf 132505178595473) (lf 132505178595473)) (lf 1121531563521933528) (lf 1008919572671741980)) (node (node (lf 3825541157) (lf 124809469689944) (lf 3825541157) (lf 3825541157)) (lf 138553499295948) (lf 3473717) (lf 112155286781998))) (node (node (node (lf 1646737) (lf 8855464093750886432854) (lf 1646737) (lf 1646737)) (node (lf 1548465) (lf 84672327663636) (lf 1548465) (lf 1548465)) (lf 9150666052578913616040) (lf 3473789)) (node (node (lf 14161207443) (lf 1022431474555158548) (lf 14161207443) (lf 14161207443)) (node (lf 1679437) (lf 14899429402) (lf 1679437) (lf 1679437)) (lf 132507057660081) (lf 1117010363385823239)) (node (node (lf 14966546575) (lf 138003608813606) (lf 14966546575) (lf 14966546575)) (node (lf 22817734724) (lf 999913478297354288) (lf 22817734724) (lf 22817734724)) (lf 1139548161054572732) (lf 1135030259721961500)) (node (node (lf 3959791659) (lf 5903624713299868942348) (lf 3959791659) (lf 3959791659)) (lf 123710025212113) (lf 3375437) (lf 126452293746734)))) (node (node (node (node (lf 1335429) (lf 1026938369496236090) (lf 1335429) (lf 1335429)) (node (lf 11215841098488869093392) (lf 90169349013516) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 13134568226422340206660) (lf 3473755)) (node (node (lf 80999653353768227677749252) (lf 9298276032309361573990) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8412634141899923931268) (lf 999913476418306068) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056395) (lf 131950455947292)) (node (node (lf 3825410071) (lf 16845553686) (lf 3825410071) (lf 3825410071)) (node (lf 12322920481182758551622) (lf 114359947362336) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 1859795) (lf 3087368220)) (node (node (lf 11208532131) (lf 16845832248) (lf 11208532131) (lf 11208532131)) (node (lf 8191327264458147414166) (lf 118759872987196) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3162383) (lf 113254932627500))) (node (node (node (lf 1220741) (lf 131949851967546) (lf 1220741) (lf 1220741)) (node (lf 170432221610006) (lf 81373390077966) (lf 170432221610006) (lf 170432221610006)) (lf 128108608413863) (lf 3228009)) (node (node (lf 1140973581) (lf 1022431474018287628) (lf 1140973581) (lf 1140973581)) (node (lf 1646665) (lf 96767089967126) (lf 1646665) (lf 1646665)) (lf 16175177933) (lf 131950321729580)) (node (node (lf 14563942553) (lf 1022424878290599968) (lf 14563942553) (lf 14563942553)) (node (lf 62128917192781) (lf 990895283120865316) (lf 62128917192781) (lf 62128917192781)) (lf 974935) (lf 117653516009500)) (node (node (lf 127004935774371) (lf 124809469542470) (lf 127004935774371) (lf 127004935774371)) (node (lf 1117015867454570696) (lf 1818844) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3440941) (lf 1135024762163740716))) (node (node (node (lf 598033) (lf 8855401038958056620110) (lf 598033) (lf 598033)) (node (lf 4094124077) (lf 118756785979406) (lf 4094124077) (lf 4094124077)) (lf 136905372803303) (lf 3252619)) (node (node (lf 11879587985) (lf 1022435872199081998) (lf 11879587985) (lf 11879587985)) (node (lf 14564270277) (lf 999895884634652698) (lf 14564270277) (lf 14564270277)) (lf 16175194319) (lf 8456192007)) (node (node (lf 10805797015) (lf 1022435873675477028) (lf 10805797015) (lf 10805797015)) (node (lf 123709085556881) (lf 118758396592166) (lf 123709085556881) (lf 123709085556881)) (lf 1121531562716496056) (lf 1117005965339246620)) (node (node (lf 7046897705) (lf 16846094424) (lf 7046897705) (lf 7046897705)) (lf 16913244364) (lf 3473719) (lf 131948912001070))) (node (node (node (lf 7379454317793767374980) (lf 1035945570495938646) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450145) (lf 7674566191972782178324) (lf 1450145) (lf 1450145)) (lf 892971) (lf 3383707)) (node (node (lf 1220629) (lf 1044959918052671508) (lf 1220629) (lf 1220629)) (node (lf 12249124497688531386380) (lf 999889287967440928) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 8892402629997261095088) (lf 1035953267681312868)) (node (node (lf 1826967) (lf 1022418282294476848) (lf 1826967) (lf 1826967)) (node (lf 48934106488855) (lf 127555160834096) (lf 48934106488855) (lf 48934106488855)) (lf 25636626550) (lf 1117018059967332380)) (node (node (lf 33538393350181) (lf 7231790286609372577804) (lf 33538393350181) (lf 33538393350181)) (lf 123709890961569) (lf 3457359) (lf 138546921832494)))) (node (node (node (node (lf 1335435) (lf 117656200593466) (lf 1335435) (lf 1335435)) (node (lf 16174686353) (lf 990893082486964236) (lf 16174686353) (lf 16174686353)) (lf 134705543946405) (lf 3375457)) (node (node (lf 79174300680324) (lf 1135039055949430896) (lf 79174300680324) (lf 79174300680324)) (node (lf 1630279) (lf 14765162516) (lf 1630279) (lf 1630279)) (lf 7584194661) (lf 138547391594524)) (node (node (lf 5972893717) (lf 1022420479841370138) (lf 5972893717) (lf 5972893717)) (node (lf 114912858267791) (lf 999890387747520548) (lf 114912858267791) (lf 114912858267791)) (lf 16712114405) (lf 117653515894812)) (node (node (lf 12013854883) (lf 124809335242812) (lf 12013854883) (lf 12013854883)) (node (lf 9076798001593970114710) (lf 7674737355146901635140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293455) (lf 131948912001068))) (node (node (node (lf 188423) (lf 7896134317226884448332) (lf 188423) (lf 188423)) (node (lf 466969) (lf 6493974567954688507918) (lf 466969) (lf 466969)) (lf 9076843046387410583718) (lf 3457387)) (node (node (lf 2214731789) (lf 1044959917515800588) (lf 2214731789) (lf 2214731789)) (node (lf 7047028807) (lf 118757322850326) (lf 7047028807) (lf 7047028807)) (lf 1957999) (lf 8456077319)) (node (node (lf 3959644171) (lf 124809335013408) (lf 3959644171) (lf 3959644171)) (node (lf 101553901350691461164236816) (lf 107763145932836) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2039929) (lf 138546787074076)) (node (node (lf 126455112851590) (lf 1022435876628267088) (lf 126455112851590) (lf 126455112851590)) (lf 9150593986187843141784) (lf 3408175) (lf 123153758814252))) (node (node (node (lf 1384583) (lf 9150611994532729618510) (lf 1384583) (lf 1384583)) (node (lf 68723570860077) (lf 5903633724897170210836) (lf 68723570860077) (lf 68723570860077)) (lf 132506789388489) (lf 3449251)) (node (node (lf 1543675923) (lf 16845488142) (lf 1543675923) (lf 1543675923)) (node (lf 15638143177) (lf 990893083426488346) (lf 15638143177) (lf 15638143177)) (lf 62129722695761) (lf 963883579015348302)) (node (node (lf 10805764239) (lf 16845668388) (lf 10805764239) (lf 10805764239)) (node (lf 8855446076609906966728) (lf 999900284157624368) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 25502392428) (lf 1080981565829988380)) (node (node (lf 15637749927) (lf 2056412) (lf 15637749927) (lf 15637749927)) (lf 15101321423) (lf 3473723) (lf 963883575726948398))) (node (node (node (lf 1812062219) (lf 1117010363788755030) (lf 1812062219) (lf 1812062219)) (node (lf 12416589985) (lf 6789149498030877360148) (lf 12416589985) (lf 12416589985)) (lf 811083) (lf 3506559)) (node (node (lf 83572884127876) (lf 1022405086409916438) (lf 83572884127876) (lf 83572884127876)) (node (lf 121510062301381) (lf 990883188224344096) (lf 121510062301381) (lf 121510062301381)) (lf 974947) (lf 1117018059967332359)) (node (node (lf 53328528777241) (lf 124809335144496) (lf 53328528777241) (lf 53328528777241)) (node (lf 119311441748119) (lf 999907981276004408) (lf 119311441748119) (lf 119311441748119)) (lf 3416479) (lf 126452293746716)) (node (node (lf 33538124849165) (lf 81373255860236) (lf 33538124849165) (lf 33538124849165)) (lf 1013431976714698912) (lf 3375445) (lf 1026932871938015290)))) (node (node (node (node (lf 1597603) (lf 1135030259721961530) (lf 1597603) (lf 1597603)) (node (lf 4094107669) (lf 103363488743436) (lf 4094107669) (lf 4094107669)) (lf 9003056068993060733092) (lf 3391845)) (node (node (lf 1171471) (lf 1022398488668962828) (lf 1171471) (lf 1171471)) (node (lf 98531217821735768226848774) (lf 5903651740395191353366) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 8389501029) (lf 8455946247)) (node (node (lf 10268893333) (lf 124809469181978) (lf 10268893333) (lf 10268893333)) (node (lf 8191291231262545068174) (lf 999895885305741348) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8121147495) (lf 136347495268380)) (node (node (lf 92370051022980) (lf 16845865020) (lf 92370051022980) (lf 92370051022980)) (node (lf 8120967257) (lf 127556503011396) (lf 8120967257) (lf 8120967257)) (lf 3227927) (lf 963882476215304236))) (node (node (node (lf 1237127) (lf 9298185946023162839116) (lf 1237127) (lf 1237127)) (node (lf 16711622809) (lf 91268994875406) (lf 16711622809) (lf 16711622809)) (lf 66527500755045) (lf 3408241)) (node (node (lf 5436088337) (lf 1022398488803180558) (lf 5436088337) (lf 5436088337)) (node (lf 5973352521) (lf 6936696432321592819738) (lf 5973352521) (lf 5973352521)) (lf 7584210991) (lf 8926511150)) (node (node (lf 33537319477275) (lf 16845635616) (lf 33537319477275) (lf 33537319477275)) (node (lf 123709085573321) (lf 6789194543922755797030) (lf 123709085573321) (lf 123709085573321)) (lf 1693419988264484920) (lf 1080976068271767580)) (node (node (lf 3288670247) (lf 15235416144) (lf 3288670247) (lf 3288670247)) (lf 23220273178) (lf 3309873) (lf 126452293746732))) (node (node (node (lf 1384581) (lf 1080977168723214414) (lf 1384581) (lf 1384581)) (node (lf 8389107741) (lf 5903651739295679725588) (lf 8389107741) (lf 8389107741)) (lf 9150666052579048063144) (lf 3375485)) (node (node (lf 12013707411) (lf 1022418280415428628) (lf 12013707411) (lf 12013707411)) (node (lf 647243) (lf 103364428267546) (lf 647243) (lf 647243)) (lf 13577312605488510795824) (lf 1026938369496236039)) (node (node (lf 14966595727) (lf 1022425978204897318) (lf 14966595727) (lf 14966595727)) (node (lf 8855446076609772716176) (lf 103365904662576) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 208915598770236) (lf 1026943867054456860)) (node (node (lf 12416589993) (lf 5903597691702104670220) (lf 12416589993) (lf 12416589993)) (lf 53332287299617) (lf 3547567) (lf 1135024762163740718))) (node (node (node (lf 13624254603) (lf 1080987064327864416) (lf 13624254603) (lf 13624254603)) (node (lf 13624713411) (lf 8560081965106489327636) (lf 13624713411) (lf 13624713411)) (lf 1958125) (lf 8925839388)) (node (node (lf 10256777027746147745798) (lf 1022425977131155478) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 121509793800333) (lf 6936804522011184791584) (lf 121509793800333) (lf 121509793800333)) (lf 2007267) (lf 125353386295396)) (node (node (lf 1297089471455658000) (lf 1022420481854636088) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 135804250415303) (lf 118759604551736) (lf 135804250415303) (lf 135804250415303)) (lf 3178761) (lf 1135043453861691420)) (node (node (lf 90673421238057828838834188) (lf 6936669403027247153164) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 811075) (lf 3490133) (lf 112158642372666))))))
set_option maxRecDepth 524288 in
private def p17610 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2eda1e3c43b078d123e0168031091d12463218622891f25f44ab81f11179121e36a86d10d82121c3694335800600b40198347089e10ec069848f060a0cd41e386d50da21b04243c6a70a4a095c5f243c7893e00bc018803307f60a1c20788e31296188432b86650446157a19ac3fb0e1a1b2438186d30a4a130425082dd0d66079c31a41b387ae0fe20ccc64f0b060142067c335018b315402840038dae1b1c1a3845b090e0f1c27880d30b2e113c205850d0a12124426980c50a8a085c0378125034e033c0018198819f243c4c781b318bd03164e084fd0a06033c49f80bf0a6e152c4e782bf02360f7c19a85f30be2193c32d86050b1e0e841b680c50552007413e89a906ca2fdc47940c5936a00ec1b7890f024601bc06580c5117a235c03880a28daf0c2c1a383c70b2e121c27886c70a0613f410b8c5117ce152c1d483ad13b5033e37d80cf0a95180e301859b8cb6166a35cc3ad00dd033e09680ce8b2f121c247803d00860c8463085450b2e1b5c35c46478cc6191c27c46d7938226d418688d68d73142c01f80430a060e4c36b89cf06de26d22cbc03f121d0f1e1a386c70b2e140c27e83c70a9613a435c8be68b3f1ee42cf46b9939e25f42858503007e00f40208043121e235c4b689b50726080c1b786b89313094c3c9496784a61e724a4c7950b0124262d48182878f0f1c2cbc35513ad084610880a10b7e18542cb43c78a8a116c1e383eb129200fc4848967045626224b3c04112cd0f1e1e3833b17fe3186020803f131e243c62fc22b12d9316606b80fe97ff01bc1d489da92e705e42c5cbff0b1525261d6885986aa01ba2e6c6570b99192632b864909f1170e33185c2907f1694412c65b0b1d1ee632785a88f2b19742c546fb825e033e067806e868f121c27684fd0a0609ac2a440d38d8e1424281848709fa317c1a3845509da13ac20c85490836077c069803300de004c0ef819e868f1b1c2438c59068e077c22d84ec8d8f140c24384fd08b213ac1698546868f316462f8263068e31844cf82170d8d0d1e62f8263090e13c41a3899f04a61e52363c6c717ce094c36246c784a61b1a1a3c327104a1be437d806f068e0d4442c883f0f72069c16f84a9049e25242f381f112e5316662f82630a0613f42a4845b08b23162630c6f90df6314262cc99f18b2093c12987b898b3121c36386c518b201bc27880d104f1317e131850309fa267c11f854b131e04ac10f88f28f2b09743ca4c5d8b1619742ce49d786a20f1e1e389d693b70f6c4ed4c5b8bee0da262cc6c70d8a314262bcbc10b9531562c1864f0be51bfe37e86ff00dd314e098806e8c23149c1de86110c36176433b824708ea15c2628c217042a01ba627c3bb08da155a626c24707870f0c625c5db0bbe184a624c0d300dd311e0998248988b177c2ed462d8c8618b2621c5d1048531065ec865e8acb12b42b24c3f811a0a1c1784c3d86760c82305c60b077530ee2d585858b0a01422bec57d0b5930e625784ea986f12ec294866d0ad530d631b847c8cc3023451545778aee1982618c32b09bd19b633686710afa15dc32f860b077611b42ae4601986218025a9c66f0c110ece25d8c14875f2d4c1158aba872b0ebc03583b2871f0e54283838e9867132460a4c318cae19ca617c525098215b2214c3fd085130b620284d1054614d421c4c2b83ae074420d4c29880a10240d946338afa18cc23e4c2787aa0fe2612c55f08fa197c33786328af715ec3084c238aae308632f857d0c122f3a60fc35b07753076331860a983715ac1adc35b0c15306620384090041305e293856a8bd7190c2f54569878a12d42b44c158a5215aa609c4dd0cc2198c31f463d88be18f2608c66d0afa197c2ab4c0f8ce615b2606c4030a3212c420d4c0b8aba197c2be866d0ad530260f2820d0409301e23e860f0c8618da5ebcbd70ae1179e1dd82ef0c1219bc2f34c058c1219bc32f45b98c8616e22c2c63b0b09300e13e82a6834300c40e881a0980301040e981b097ff19742d340e1816e05e206fc0e101be144a07dc02f01f52ff61ba837b0a252c2e15a82bf16152fd621782cb17e906860c781a097f71344170849297eb01045fa40f581ba03d25fcc0dd17ef04a407a4bf5836a007c1544bf380860b2c0374bf1962a13645874097805a025a003c1d10082063c0da40038082074c0db4001800e000c0008051053615fc2f1c65b0bc52fbe2be865f0abd2fb62ec8beb8af618441de4579833a096c2bc4be98aa612c428c856497cf08f411f806e97cb2f8c2af865f0afa1744322824308f213e25f1c46b08de13e41218be18c92195c2ea4bdf81b603e22bcc287011a0fec20986210af216bc2f48bdd977a11ec1784bdb80c60ec25ecc66f0ba12f0e5e1856c86b715dc338435786ae019c1ad45d38ba617642bb857b0ce218442b58473077d2ef62548bbc97af2f0c1234bb987f6128c5dc4bd581e60da25e9c4b507912f462018418979f0b7c1dd4bcd84aa2f2e0f3824697930b3c2a34bc788be185a2b3c5530acd2f16253825d0ab115be294856e977f2efc2be865f0ab52f0e3388bc18cc6174a5dfc5d104892ef604681fe9777154c2b24bb9833a104a234c6090c1615f42bb865f0ce2155c234856a976f0b741dd46358ada11f433886630c692ed613e82c50a2e0a4222fc66f0cd9117622e806d08bd) (ReplayFast.packedGroup 6 0x3da20ac12303aa090217cc41505f20a3a2d1c01b002e04e2192c5e50b450c7e18f832499430f7c5d54c9f85fa0d7a64ec0cd06b90ede09783b6976713645d94c9b80da01941ae4c138932304a64cc2b70331325e18b80aa8b1318b42c440e981d2144a64ac381020d324e2a2824099230c4c1c482a4991f01ec04c459180e2028c04887950b21029603880a4991b13dc2e341d983b2068a609cc130aad258e2c386508c2b0afc4de4581935a258c21289c88893160430a844897df2fbc2ad436186c20e42322c2c50c89322e09580fa99130e6c5ea4c8781920272642c0c30139320e264856c990303cc1134c7f8392161255fc261157d104e250841298fb0b741784c2b873230aa63dc4d10a6a0a8c2194c7981e61df2208c19d082131de28f864898eb31941244413850e104a2fcc5f90ce10ebe1d78b849383145c4e04c7388ee0eea638c1330c2131be1ce836698db12945634c6b8a6a10d2634c52908d1319e1fe852d0c91319623d83be98c7097c2ad4c618b0e197a62fcb53077d30ee61d817898b301b403483b898ab11e45fa482d84be0944416433383aa06da062c0c50665313e24f8556953f01f404b49c18a622702239c52708d32a7c23483bb0ce211ca621c45f077611ce239856a9883183c248840e985710ec2a349c1889a10de219843708fe270461581b08327064c0cf4c3581e6097c1b585590bfe19a2615c18f083530a613e82a4984b0e7432e4a01878a2802604c6490c1a0eea602c1d70361300e12f855886e70e741b94bff896214642b1461b8c361942145c4b305162f425fcc56d17ef191c3384bf58af613e2503c4b1140d1976143865c97df15dc3294be585b61b625f0c34507f116fe2df858097bf04a407b4bd7833a1b5a5e1c0df01ed192e250864a8cbb19745db4bb586722bce1e283f6958f30142ac4abf894e156254fcc1d0aee313a53bc59b0ae9281e28c8bd0940312d42b149ff86720b8418e49f986ce17fc31242479882091a4edc4b517751b660f48259184919be0ec81a68cc714542a4446183c2118232ec3670caf17ec3064655873e14f2327c5810b7e084a326c43b081d192e143840e863f122418f464584fa0aa2321c2dd0c7119061ce853c842302cc108463b8a0e1b622f9c1490be518be01b8c588c5312fc604440f87f6103a144c02b0511024e0128092811f00940474091804a024204ac025012903fe01b80fe814300d405040a5806a0292051c03501450a7601d829c853700ec14d429f80760a7a213c3fd084d17e633185f88c3f198c30f45878cde161a30dc66f0c51002631d80088b7b18ec2de45958c7616522efc64f0c5d16d62ef85b48bff186c2ff45ed8c3617b231cc643186918c632186408c43195c32a45c58cae17122fdc6570bf5178632b86208bbb17742f045f58bba17d22f2c5dd0bc9185630a86308b7f18542df45738cba15ca27cc64d09f1162632584f88b0f191427c447d8c7211f2028c58900a116062c380508aff160402845758afe0142004c575001115ce2b9800893af132409981e917ad10461fd841088270fec2094579895215e2141c043050522f619d88bc8bb712bc2ed40038aa6000a2b2c5530ac9273e06580969383100c61549b58086300a2b4c5530ad126a62638c16931f00bc5fc497d83ae2fd207ac02f01e925b603d8096836301040d841b5808206d20dcc04103710aa602182a8855b010c15642a780860a9a152c04305490aae02182aa836f01040db409b805a026a07cc02f01f102ae01e80aa8873101421c4957805e2f7a083c03f020d02660168098813b00b404e40f7805e03da20dc4030835107e201841e886f101421b4435880a10d2219c4050865067e018819e834f00c40d341a38062068a0d2c03103490a3e019828e851b00cc146429380660a4a148c03305210a560198294883b100c20e4421880610822b1c5530ac5034e25580d292970104614494980662ed20f9c1f303de283a246c9f914ae050454f43638a2603b4045436186c20d8c0104311960e2e341ef8b8e81171234245808b18310a0e1888283054d24fe27f85050a8d243e251819d03f515460ae817107f1153e2a784fb0aa11ae61d586b891e704ec0a38a0091c70eb41fc48bd899e0b8419145db899e0cec2784341899e11641a084ea8b07176c2ef85828f730ff4262852d035a109a2e8c25304ba1a922bec57d0ba11b6628083770a951b5e1fd861d0b821044112843b04661522369c49f0ab10d1e20283468b63190c2d846d196662a1c1108b728d8f050448842e585e60b921a3c44f0a620d1a354cac714ee04ec579465b8c1606a410482048c6f29cc31aca0902822b02311c19d1665185e267834309e1182e2278609899a13b22f7c6430bdd18162f98a0702822afa2f9c13b028e27fa2f8c24317de17422e3cbc30485165e10d85128b1f07a412145838cf230ba2b8c1e7049e090a2afc6230c86171a286c6210cae16ba281c5b90bad13f65f084f8891f06f44b44419929201421f0c4cf068613aa1e3c66f18850d1e2668434866b1824337861707c1034e201851708aa1062001c003068e113c069833509d20f1c19d84fd093e123c61186a889fb1c3438186d90a4a1304243c2df0c16198c3388570878f113c1fd848709420f1c38686c90e061acc16e81e7098211f431b86430c1e)) (q (ReplayFast.packedGroup 6 0xf5465a418b87ae062a083c125020d0be616a82f885970b2c6874c9383c6324a648c1d719f130461678ce2881f125c207462f895632da052c0af01490b16085862e800f00d40034045858a0112061c0c31921120e167867a85070b1c14140038906000a4dac2c51369115e6088c148517115c1454d1b82660efa625cc4b0491346616b83b898a7077c629438385aa13a40f08466820f0e0c0834d17819a027268ac5170835344e67d80f69a23032c4b64089819a0bf464740878112021c2494d0f88560c541534d0d818e0d6262bc4cf05c212bc24942318462315c1214d0b85b60bb2684c5151401341e6308c028c770e3c299863b0719341616382a6848b09441224607819225b213fc5850c0e0e82075c28d19de09fc18e40e981d603a2681c071015e024251fca3f0121339609e8025017e04346724d018076242214fc29f0bca014267fc3ef025e0ee267ec325053933ee00a8096992704c46494cf9885e06d267bc14119d933d6168829099e70bfc04c4cf18262151416b83b499df09f4162828c99db01cc0484ceb85660a6a674c1e300dd326601d8c9880230034008806e99cf018c03383b899cb00dc61d4005800a0242671c2ff051933861a286b880ff134421a407d80fa01fc249446f83a2063a100c1f1012507e60fc846f0401337e00c80aa97b7019c5ed407780ee02822f9c5f313ca04fc4f64cdd86de242a60cc0811831336e48e83df123533461ef8986934b23744a2897f0446237a4d0c0b11199254e4d089a5057226f2247ccd1091e254a66cc11b022623a266bc4030812076266ac12b0771251e06080b3119923764a388e1043a23724a3c21f0442251a669c0c700f20bf404c4cd18392070c4a049a185820af44d04ccf999e052409f88d8999f238409d8916999b02dc05f88ae99970bfc1494c29829230a264fc4ff177532564de83df1391324603c80aa9853052c44f45df8592177a528c9bb07be271a527c8e907be239a526c9dd082f100c2028416824f049c07d48d781ba03e220bc41711ae291622184450ed528fe2c5817a8543100c20482a0947b2f642e042118072080c108492f881a24ba519c10d01fd26be01d803711fd260605e864e929314142878405080e0e4c1c88313054d241e4ee89cd0a76263246bc403080a1dcc21f876c8def029c19146e988061024373c1dd03451b7e32b83688dbb269c1b289cc8cf7100c20382908bbf101420383790551150e3ca808e888f27344df83df12790a3e17b82cd051d10c611588f6883f254c47782211315105e2018405082b1dbc3bc843d0ee90e2e09480fa871325142068980870b033464f42a183b6068a0eac673185d06862068224824726bc4e3836f120d04863098c450489039616f83be809712ec28e856c800f00dc0038a328093065c10d4047824a3252022c27d0521001e01d8a4b008a00ec5258047149e001c03582c5020e292406d8365145d001e0238a4f0076292c01c8a3f12fa295400381070242047c0918a2f148a153c29d86e706ca0e6c5248a510dd209f4614828d07ae0bdc1fc4007800e007406d8a2f0092001c01c8a3f082a29141b28221149228f420b8290809300ec525894906ca2922023c03b149600e451f8007024a0b2408383b501b6150c28b8a2f148a06841108a3c800f00e451f803b1496235c46a8007024a0e041648107003a039421882a8800f00ec5258045007228fc02381d503ae153c5228a4f14aa14ec0038a390dce06341cd86dc808f235446b803b149600e451f8007147204840248a45008e041c00d80e5086206d2023c039147e00ec52588d711aa011c0cb81b519221052024c007147206240038a39024200e451f803b1496235c46a8049036a006c0cb8047020d01265278039147e00ec525803f11ae2354217843119222954072853b020e19ec150806e808f0e141c58512800f001c01d8a4b008b0e245294007949e00e451f803b1496001c211842f0862324452a88d511ae03945268039147e00ec5258045008e012c0248415148a14ec083806b023e28bc0c083650b5229242ef827d088e102c1484007949e00e451f803b149619145248ccb000e25f451e841f14aa103436f839d0ded332e4be8ccb0246153a665c10712fa006c2a78cc983aa06d236eca4f007228fc01d8a4b0dba0e743748c910c8a29241b28a2f01b6047c0834c91885e10c42a34a4d807228fc01d8a4b07be293452982c719220e2400e801f020e01a40d8418f831e067a219c439180a10ca663c42103ba2f4231ec12b01e9139e1cf851d0c7a0f8a272c4e709ca124a662c397024a0ee2661c4cd089e13aa328c6510a8131b61fd864889eb31b45db44f389ea11fc2794cc18a2a159265fc52f0b0d32f623b864892130664484453d888a14f25fdc40517f5170e2e186529977161c30e4cb98ada11d41214cb7889613342754cb5830e0e9c1fc4c4185ba12841438c4097c318cc2d6418b83162f82620cc4107751896248860e8bdb17b43124bc9852a0b445e44cb383ba069a658c2d105292b1e5638bce995f08cc1cc854a995b0cbc26d4cab83ce090a654c1e70e1d2f1e1eb83f68abb12642ae463f8c3e18fa207c445081d18f65e3856a820318f426d40e780360054080836081cb039c0728512994f01e406180968b3317942cc4ca588fe12241824ca3824e) (ReplayFast.packedGroup 6 0x1d4c6c087708357148c1b68d7f08d60f540d58783079e10e20d5c18d0a46363c2918d7f0d3e1a6c395874304720b746a18137026a14fc3b88be9049a163c6b685d50b96194c0d58d388a7f0fec25086490bd21962235cd7f0a46109c6a28782884f35fc29183c50ad2274c12686490baa163c65643359afe148c29f8dad084e0f2419a8bff0f0610e64248d1d13a62fd2213c53f1b5a0e7c21383cb13a611c2213cdad073e148c6bf8d5112c6351425a85530a461cac3b8842708d61ddc3068535179e10e43a94d519afe148c6a2877c8cab1e0c42481330caa3472656cd8f0e55305e6c7877097a3358c32ac613188a2f343e2453f9afe148c6a287830efa19546d2851909622fa41268d6d0472194c5e8853f0eee10ec6d54655878a15a41328c168c3704cc6c586650cbe357432444278a46110c213861b0ca911ae2588519073e17ec310846a97df0a1421d8a0690b7148c11c825317de150232ccd51050e0e64176832707f110e615184d117f6360c0ca843888e3148c323865304721502235cd6b0ca90cd619a86550cb2194c318864707f611ac2388887195a210219ac39f08763704443884108860cd44428c7b10b537062228d511089258e1fd89630a7930c624d8c309b4b1dc46d287429b7f02dc61d4d5382860da2122c133048906ae1ff81aa845f013449d41ab8a4608b41178541035604446a94dbd84a2171a5e3c343178d0d4e01f810306a5185e25686169873133c61c4dbb83ce36ea65ec133197936ee25d8cb69b73019403182409b6f300413c4db5869a13ca0bfc3fd02fd0e9e1ea83a31b6a0d341d383cf07e936d610a835307470f5465a83f9074631426a8c3fb050e35426d9c4010b0d34b629b82391a59103e20784450c8220f26d8c25b1b5f07941068d369b4b0fec6d24dad9afe148c41087691a8b04cc125cd3b1a8a092a6d5c535086d1fd639887f5103136a611c8da781e609441134c65899a31926aec47718bd31860318218989f0fec6308c4e99df0fec5fb4bd19a7e194c6ae443797a233bc21b4da59976103a646c251191935fe28e8da2991b14746bf8c8d1a7136863068d9a9b2706b42ea85cd0459162607985871b4105fe2c487b882fb0ff43234009801216ac026c17d009a05fa61cc33b187131962558d9288af12ec22b424b826631941254da38ade366433984710c9136862e082269a6b079c16d8d34890f131c2434d9f83ae06da213c1ad084d305e11c8b808bff17fc1b4435b877a0d6c60b4d9d8976305a6cdc133077913e609980f309f136662b58c738ce631cc3384c478676311a286c497041a1044286890e8abf0674208855f04511fd63c985790fe928f60f3819d049228f41144c5b8a42316a6cbc51d0b8d2a5609d8a948b8f13240f485c698b70e742c38c5a8caf0da432b83ba9b2b2f6430e4d93889613b26b2c2df1ac936462ac846d0781363e079813304a213e41e0847b08ee363627e824898c712ac5e845398cd2318a123c2470ab513e630686130af617ec2e28c4506d2089c124853908f213e26c5c2590ab518e624b86388b6717fc2d94d89811a28526c3cd17019613c26c2c4ad0ac5360e151853509a210ca60dcc1b176d36062258c7a98e7192460e8c729adb2f046b64d7f8baa19cc65c4c8d88f232326becb8f17120d94543409380e202bc0494d7b8a020e5a6bccb11152e051c5144c4d826631326b6cd6d0c8d0c1e257833b060d35de19d82e106090a56166829481d30bd42494087810e03a24fec14d13f9119e68c82d708cd35d616782949aa7354c07f433586520cd45db4d73806600c42104d71824a0e5a63bc3fd18ed35be1ce86411ad735ac1b34d6d88f2090a144c40d0511342e1438d0a9ad710ec1428bd09ad31eec21e87be9acf10ec2598d148b7b16f42d04be5894a132c5f24d65899618e26b1c13301c931d65ec8b53026631d26b0c13b06d118a602080430871147e16e82ee897306b431444278972110c28f8426947f01cc05b813d147d357e2598bd09abb110c28f853e9ab712cc20e4d4187fa35026acc0df01f1165e00e801f0b2d355e2ff85c89aab0cac6854d53801216822f6c5ed18f935461b38d4f8bfe13e26a6c3fd098618e26a5c133189634726a4c47b0491103e143840e8c83148432040e981d204e2233c06908cd34ce6258d329a8f0a141b54d458baa32f665e83c09a8734ec6994d418a56192269fc3fd0a3e191a69ec39d06d134ee30686130c92311423c824a860f0b84183463f850e18fa69cc5230c9134de04684a903f934d62548638986312f46184d3385ba0f0231fc497088a103c31f84dc8197032c04e448988fe1224181441b897e1372146cd2708360a32698c01d01f134be02885f5066134b63c0875d0a420e742a04d2b819a25b2694c43d1125331e663846517a1106e693806d05a2067c20d4d278842331c0cf4c47895e133c17088bd063a329c022830488fb0b7423e8c45188d307e60f8c169a4b287c56f8d2380f6026a2e7c1ad045a08142dc85ce9a43029c18f4d1f8876082427940fd81fa05ca32dc65b068d347616e8d1a9a1f13240f486390bae092a67cc20d03ca2f840fe4ce384ba07941068bc510b3243c2da866a86a70d4c42c44578932115a2f3c2dd0bcd32de29485c681cf01740734c8d88e23232100c0b9040116460578590996b))) (q (q (ReplayFast.packedGroup 6 0x1ba603c89ce8be312142408d6b1a8613b2281c1d7195910fe21f843d0c4910c611c8798823f1f34333407780ee099c08f41d3880a10240e981b482d710c44954081805e1024203808101ba008208fc5030f16047c3f784030fca1cac55f866709221214240840f087613b46d1411f823e1fa44c6411f8a0608e43f4850508061f943e9878b0fda362c21d866280ef140c3f385f1080a102403b81b912b501de3f4897f046e100c204822b11fa05ac03b8069023e068c46e416b8fd225fc20184050812101c06d88dd0dd2068c4cc806d084a264408282a880ef058c0ac816b122e24b446480b100ee20942d2817901ee333a2f8c5030be21fbc12f872a91f723ec485842511fd224648988f504562452218c431124d1f9e20285030fcd17c62408c9e8a07140c2028409037225c44b545039122140c126858f0bae18b43dc8c188a0713fc3f481e9080a10240dc840309022eec281827902c225940d68885112617c43bb450389fe12045dd889103d2101420481b90806082466b8c19098a06b42818967128130662018405110a362c3df45f1893e17c2448c405081206e44b5850509fe1fa421d8549080a002444849718a8206b43e947e9983227746648c19090a100c240840512e21fa413584ed111a06b41508d3912811fa613589710902306424284ed0fd125c62698da309fe12041328bbb1a5209ac69f8da504ba25c26d2c20d1a7d368e20184050fce1fa421e87e4912322440d687ec92c325844d54da19b4224c230ac61505860b044db46158c2a2722147c403080e0a3a4b0c9bd084a25826d0c927084a24e26cacd9513b933262028409199136564b58425136534a620184051a51364e4ee89a7081a255269ccd39110d30663748c190dd2101420481e3036a100c4b58955035a364c3f24c19880610144428c190f7d364e0ce878a9b17103c6ca85709b070b5c6b246c78d8e36060a3813d11b135de0f18cac9acb078444049679aca09744b34d73890a120427846dd8dba23c2492c8a5125207c44924d6f83ae06d2363c6c711b5250e0e381cb128535ae2028409042a06d26b4c959084a260a4aec941081a2572497c92f124934a6694888a9acb222c0ce87c4929f08844a74d5192aa25ec0f888ba9a8b25544c6822111e1350e0eb894a9a7f100c2028d689a7713644bd4d39833a1f0260cc19d12a9268e4a8840d1345038e0718c189a5b339c674c2d306b932e6079869c8a1b07942864cad85aa2202654c0f30f0531de05b8113028e05e2632c51d090d313e6d68764988703cc0ce8a74987b00bc016803114ea283c0a38af0982f096c34b4a77857a29da075c2d101d5194628e88890b921942606c45908b601ba5fac339063d2e8e5d48ba3061a294a5f9c4cf008600f41708c3c979711342a0489584be1572415c03f00860e5a3bcc10b021a297a312c6250ef2366c41546258c4a22525dec4c50a0520760f382551a951ece16382a8874f14b41d3463987f618e23b2c81d0f6615ec6cd87649103101420184628f671d9440e87b304aa1764440881c939714a465c48818f6604cc5e545038b1e06b4281820490ef03cc11444a5894a300a37bc88911020e6c43b433d867a1bda09bc2e1026d17c612c85f092c71334219493b87962eba03ec07d012d0dce290837283fb002441a40c1818202ec0fe4889873e36b242dc4910c951d66293875890530e6c1b447cd83d2359236fc28706d51806300856c8bdb0a1c2f684128d3714a46d14659897614a45fc46558a4a11a2329cc07179d18962bd856f8cee15ba067c2b9019d110e221843d1111186e5db86250825184e16482a88bff0b5467445e985ba307a2e5c4a9011a179a2e4cb531885170e16f84c7183d15f65e7857381e61b7a2a0c8290a5215046cc455585a60c7a2a0c7cd099220a2291c071014113e628a856288e317fc2e4446b97ea2eda213cc0d08de10d2144c2bd0511039e02a80e6882312bc6bb440f89461042200cbf300de00f418f43a79b26163a18ec2d306b108be0f48ca8835718343098649188a11e4124413786760c72004c13710b604dc6bf8009074e1e0a004c137045e00240d58d7f0a4614dc20083fb07fa272c4e9839507da305c5f4862f049a210c3bb84f91a3910060d58d7f0a461502117c13710b608bc09b81ab1afe148c29b846b072a272c3c183ff8c923682117c137035635fc2918537084e0e544e58540826f06ac6bf8523073a35143ae4009826e00246d6839f0a6e06ac1ca89ca826f00246d6839f08e100261178008826b17ec3108d6e801335fc23586551afe06ac1ee8523031a103c23b83ff080224ec0048d3b078100260998137026a1a7c34d8008881f192432385870c1a194c30e85f70aaa103c2b9857d0a3212c46b7457d908234746d245738eba347441e45558efa347442245418c8e161c32985c11b5234b2225c4b11ae51076225841c8a7f15f45de443980c60d621d3c523047236a42e18540835735fc29181ab0c3608bc1d384391b590e9e30d869d0d42313c3b88555031a0e9c632877718ee199419ac2530ab508be291861b1afe1a6c34f85550efa12642ab86650cbe19245a98db308ee0ffc1e08137026a15cc2d3822f0796274a117c3dd031a08ba0d5c335035636b46bf85231b1e10e61cf8523047215043298c1d0c8e34fc5e783fb0eee) (ReplayFast.packedGroup 6 0x101c66c88e9004e32642d4829305fe060c45840db934e2754147808b02ea111a03cc9a713aa0a3c04580790116038c04089a713aa0a3c30a850901ba036c08d8403080e06d4013857f0f2a0a4c4d389d5051e022c1ef8a5102360b9c17f88af028e13a46818167119906d604580e307be02044d389d5051e185428480dd023608cc2018407149e332c09482930b2206d445782e702a315fc3ca827e81c7269c201840702a2269c4ea828f011601e44ea89a7051e1854040850901c60374045811b04660b3419881b5117615fc3ca827f061a23944c78918861b0a3c186812901ea248a186c8e711b20c3445f816711d90cc642689a6859b27544d3828f0c2a020428480dd0116046c2018407004e06642d48183199622ea0c1c08b028e060a071c0dd0116046c11989a7051e00cc20184070cf60a4c02c806b05fe33340da857f00a21e542fa8331135622bc13f85911236051c0488d03000223341b780e3120109fe09e8cec836b00a4012846081bb33241c64079815a0b34666807919e5036e4d38403008a022c4d389d5051e26f405f8c95023618544d8803b01b622dc01280dd1211036e4d3884d13a902064d389d50806101c06d8081036a332c45b41b5934e275406d80810a0a13fc2a6808b06c60a3c30a8403080e0a4c02282e705fe22b445888af115600ec29d83df017e1d941e281b512ae227c013844118520cda0dac8ad007622c4282850f072622841b786e504fd036e20184090376036c0e781c90346251206dc1bb080a10244c581c1036a25a2040c0db01160d8c4d389d5051e185404080dd011602dc01289a70806011468089b081bb022c4d38147027a23bc06e89208103022c4d380810886051c09e88df01ba2452221c9a713aa0a3c04080db011602dc01283630c2a212c68089828103036c04580b7004a141427f854d06c6269c4ea828f0c2a100c2038511088623a433d8293008a01ac17389ad01ea326448e858d027a0202221c08b016e00944d384030a76110409e814b008a1d941478403080e19ec149806b05ce0f142c88337007626bc4ab88e4866f100c20280510bea0cdc19884d70886308c4474443958e110a2c8c8e701ea246a220c53b0882022a288c0db011602dc012850509fe15341b189a713aa0a3c30a81470a2214ec220c6931211036e04589a713aa0a3c64a8441149e036c4c38511934e100c204867b00da068c4a740db8116269c4ea828f192a11045278147016e009428284ff0a9a0d8c019850f080a0f7c4c2853b039e13a428489ab193216341cd80db0cf6233402c806d01c6252c1c9896110d9142642589a689d3022c0a389a713aa0a3c05b8cdb09d2212c4d544e980e600942018407193216340a880908883022c05b802506c6269c4ea828f0806101c33d8293008a01ac17380f519b601cc09e80910b1a110464c89ad07be26aa220c441039e334204ac58b012902060488d0300e6233c040891c88c3229c15088aa8883073c0e48985054225321c6c03b0072257a1b1c11b064704644c343218376252c24742cd817e26820abc9c919ba26c20a8c2e70525022e045893d059a2352076c3e913b100862048407007a01e4010850f0a22055c0a880ec859b057c4ec415b807a3142062c4eb1499022e062808b134e19ec1668405061626d4203840319ea056c241850509fe244c2a3841682b726f418689b0829f35fc34a409f9b2a1b82045c0c50116269c42e89a70806101c67a809f090a122c0a78321136212142018481080a1d2c2208748829f12142458481080a26d419185df09d624fc526408b934e022c42e89be81b7100c203829313720b9c17f8d03115d0326201840509d21182045c297018a027c242848b064e0c8404589a7052e100c2038cf5080a1d2c2018749090a120449c8da1087a1d340e984ee8117269c06489a7018a122c14b8485013e0c9c190808b09060554282850f071a053c09187448117269c14b848b090a027c19383210d0e00cc04580db0a0a027c28784ff0d0e1444019850906c6100c2038cf50906056c1c68745138e0e742a3874e81b70a5c282850f0806101c24180db07261d14091885707d20a4c3a382e7073616444584857938a0dbc482425784ae1562220c43d09d61d32062c9a710ae03142208937109b100c2038cca888300d404f8505090a122c201840709fe229401286c7015e120c49b8935051e212c1c58b0b12660c84498829319ea24ac2a6830d05ce24e408e853b0881031642b89a70806101c47f89d509060a3c42580c5109a33d4489891f133a051445d491f8a0a13fc1c582750a96245e483862511eb277469d89be909b269c42580c502c223b40a088b49097100c02240c5914602bc01289a713aa0a3c48d8035013e1214245832112320c34062867b134e00cc282850f0a22142427f805906c6056c48f40c592320a3c48d8483123a0afc282850f08061014203829319ea255c1738921072623d4088836f109603144264913890a120427548ff934e032606489d505fe027247ec48508061204202845d1aca13c242bc85713b12176166867a90af055449e44418806101442e8857018b10f422080c481bb037433d806b01ed2326282850f007e010c1c947e985a633523f3c48109fe158a3f2c0cd05fa0272040c03d01011ece20284070f651f3603980b9011d)) (q (ReplayFast.packedGroup 6 0x2c35a805f0066034c005805d00b6018437f80310c4506d6005870b00be017412081b500be0174120823916e506d610281b483e707a45de41a380121892080c00b05261ad2011c2df0ca5003e0f48c4c801b09540ce853f0ae1002e1f584c9001a0fc400581f31afe0034358851507d6003c0d186af092e1324017802d006609341118bbb13ee2a2c25a840d0d4e0e5c175810080170034005867e801b0fac00781f503e6068c0f284a3033a008c00641f580b6003c02f8219005e00c45918a810442088c5ad826516bd068e02d805f0432068c017802d00621bc4355820d16462a0450a81f504422d7c5ad82730d16051c57e41f5805e00b40fb822313d507ce0fa81f3001e016c018805f04322c8a0facc69001e1c140fa83ea83e731a4007870507d607cc0fac20d0d6507ce634802f005a07cc5408a150d6607dc5af822104062d6a0f9c05b001e017c10c400f98d200bc0168347001e07cc34b81f503e203cc4fb41f583e631a4005869683e7003c1a3802f005a008c0f981f1143e27dc1108265143507ce1a3800f00460fac0f2802d0062283c0fa800d83460fac005868b0d0a07cc1e385c70a2a146c36b400b805a00c4507802f14ea0034005814102722b120f9c3eb0d0a365c3484023805a00c40f9400f801e09340118cc100ba017c1028241036908160178031043a087c53a41b5805e00c459582231509008e634800f182e0d1a007c3eb068e07942698c69001e008c18c86f906c606d43814203805e1a5c0798271150106d663487090a3a132410185ce804731a4007867d07d60d1c0f2802f005a008c018819d121e16bc2f08bb9081e0af40da8b2314ea283c1388275165630f45788115039e36fa0dac0311665003e1f584c9068e07940d18c69001e083c2b885d70b8e16e428e8525040a1bd418d86ec801f0fac264834703ca00b401880330946003c203819d036a283c1748b36801f003c005834707d613240f284ad03d6154c251802d006200cc0ce81b51646255416c84e50609101e1f581e50d82243c1e385ac868f101c358851d18d20d1c1fd8bf7072d101e2038c6919821aca203cc690d6612b412683eb09921a940f4858f0b8e175c28e85250b721ac432d86ac87e31a940f48cb687d71a8c63486bd03461aec017803118861a0a1e9c0310066356a1cbcc330d450e260798d3c86c712ac018803308390cde28b8336868f1acc0d186aa866f00c401984b308410cc625684f8864b12a461f431b83520d1a18cc0330df2034c382430d84ba302a184c13d027627da166c287033a2cd2156c4c7183506860d08bb8853b12ac210429b95d6088c57f412182420ef2149ccb90d3a068c37e86cd04b604cc51e428f93da29b409e8a60841f1b140d186c8840708e438441b587f618cc2d6890e834714642254183818e0b1c18b8cdf054d05fe101820e82db167c0bc41679afe1dfa071c52d02fd008601080e3194e345c17e816704de05b20b3c97701662342010c16d01c6068c0b38183005a00820b3c1a302da100c204816703b209d44d2416781c6329c0b341a382da038c0568cfb1945060e13b8167928e231405a897482b70c4c0c140e39176038c05c80af118a013c494815f12f1038e0ad80e301b61ecc0278079050a100c20280c902ce074c13b88f7126a24e46d0893106de2194150892e82cf013c0e9826f02d5036e282850f01b60e4a0adc1671175038e45d80bb137e038c45d80b9015e02b4169816d025e056c462803d034606d41ae8293051e002c05542938a0a143c1db815f072d0a3e2428481181a13b20dac15b117602e405788c5063225e20adc16d01c622ec057815b034623520adc277036a03240e988fb051e056c46988cb084a230a147c1d3006200bc1478d6904ea2372147c9690456262a0dac0c9080610140e98277036a056c018802f0dda107c03c8285081a25741c4822b11f1056e01e80c9025e0b4c282850f09fe1bec2a483b7072e056c18c8c9a836b2304461822b118d05b6027893c81c722ec02780e302ce0fcc1f6893682cf02ec4df40e3917602ec282850f01c60e4c1c883d3030626fa071c8bb009e038c0b381b5051e05b447b83f112090a3e49a83f1138906d603c82850916120418483f1127905b605c804f00f2100c202816d125224c406481d306de368441c828710c905b61f889d482cf22ec05d804f126626e41f489ba81c722ec05780bb080a101c3d982ad119a0c6c4dd40db858e2522027c04f00f202dc05880db01c6333444d80c903a622dc45481a3115a09ec212816d1142059c45180d9036a0a3c14e832514650a3e0d188ad06da0dbc45a88b107d60b4c09583b0836b038c05b816d1142013c66680b11136036c0e988a9019222dc0d188ad084a06d403c827b007a02b444f828f06de22c41698c53045622aa0b3c16711690a3e67e82c4836b01e4201840500621bb420688a682db038c05b80b1113605b445a40e38162038c46a41a3862e060e20284071a09038e37480da81930b5406440dd84f60a6a06dc0bd12f501e64d3848300f1022e159858481030adc2c24079934e100c2038cf500f206ec04084030812068c664848e80f302044d389d5051e18540458403080e01e44db80db199604a445880f5123a33944ab890281b701e428489ad01b6022c4d389d5051e26dc05f89c90806) (ReplayFast.packedGroup 6 0x113c0b7828b040329f41158a5c83d7145468481f30816081c659844f07b614cc2a5837d05162c641158aac82a3085c1a88150837b0f6c29983a90a9505461038d0903e6102c25685150aa613c42428ca507b633d414085330b2d045e0f9840b040e32cc22c833105ce33042278443095a134c2a9811719ea011417b82ff05ea19ec00c801d003e04040f580f91ade124c0de84e3046e080459c8b3b141a2b0c58b826900760acc05d81c102a22bba100c1c704022d8c5098acf16ce09a401d82b30176054457d4201840208844fa4201838e07c405c82130b761e54100822100e6299211bcb2715062ddc5bc8a1915b22d145ab803b056607c40a08418822f2e1428a81170a66152c11b81f30816081c6598221167908de6458a9a837b06f408a811904d229c20deca8304d2044c5814117846e06f408480fb068e2a0c08b8b7c868f045408e8a92837b081c0f9840b19662cf46608269040e10ec0f981d5037a255c0b18d8b055604cc532822115b10aae34d87228517116c0db41bd837a235c07d80f900c60054055c0ab02e506f62278cc103e6081c22c82ab037908de684820708b20ec4097812502123304645844f055607cc0dec40b1966116c22184d3036e08dc1a3828b168a2dd45818b77037a099c1588b57033a2602145c28b0456088453d428b8442296a11bcb27162e08ac55542079a1207cc660820704ca198c2a7853319160f6c11b806d00d20ec211bc40b034e2cf4105c20b081a2a241108b7484172a641108b82840f0cc466082f704ce13ca0f9c1d503e6082c660828b09f217542e2824d005e066c43b41f38416075412281d5188a19e40f9847503d230543c541f38bae18b42dc81d51982113c221824d09a6148c3df86b70f1614b426281ad074e07cc3dc8207085208d411b84fc8a47311433c844f089230bc3c444fd81660adc327420b83aa3304126844f04161c3c391871b0b06163a105ccc103aa08bc12682430a6e134c2278cc1049a110c0ea85d70c5a082c622867909fa30bc39344fd8a6e134c2278cc1049a110c0ea85d70c5a082c224c529188a19e4641420b8eee1a7c395852d098a06b41d381f304161ee42148235046e0adc224428b85161dc429f81d509f217642bd8d9a851714fc0ea844f05161dac1fe852509fa15c2145c1d5045304cc29141d59982113c2a083fd049a07543ce8739051614b407988270b0e06742e0822883ab113c2a0852507fa19240ea456f881a0af4224431d89e613b4267831c88ab10ec1e9428b81e63304126802f08aa281c0cd82850515157e0998d8c801706140c4800a8a9b12ec6cc453f8d361eea1d0c13304b22efa0ffc87b087620843db81e7049e128c0ce840f07a618743138bd90b6a09240ff81410ed10b4612d879c85230a1c4fc841285030b441408290808f04441d08603008d14ee09982511a36174c6a4452397d615ba28bcc4118561972288c531089a145c2a44509858e0c5c686437986f20f6a27cc133179913a65e98bba889f33042568531089e182c138866289cb17dc2e080f31b4e32bc1b440e598960392123c133048d13762a984cd095a124a26bc4ad09e112863d881e7049e1d7424bc13317da0922247c4a90b6217ac0468bdc8837083420d447b887a103a23ccd4f1911110e126844288c311542754443805600a4013828b88860daa11fc51708aa36d4145841d075a08fa228c3990466153a225c54504f1110e6ab8228847f08fc2a74419817206fc20c87cc888306dc0dc806d003e0a9a005c00b18191006005840086a7002c1a943a380160e8a212c00b19c10d860058360883f002c35c441d80163142037c00b00dd1046264835a86671e3c3d382590e29075e0db833303ae153a0c3c18711c5101e00582d318910fc61ee8650866f12fc19b408b8076022a030c11900c100360f3800c87d7128468543d38946157a1e3c36500f10816195820484af129c12b433d85c20cf21cbc4a10bd9037615880dc805b0b240164363815e148a1a3c03715750cde24e8cf88637126c6aa408b817e022a123c259048d0c6623d847918110bae29a862882ff06fc2df817e85d3191420842db88a2182216cc00b17cd0aa600585fe82a300940a84293804a02bc2ba427f816e09fa10cc2b905822e62107c027004a279a102c2db097a0c3a0fdc49d03ca08340fd4203965a32cc5c341b5950e051c50f41018032007409c4061827a038202fc0c7192d017605980b913c5016e0148c7e808f044407f40338a2a10ec21e85470a621502018c5d9188a15ec3358d90805f12ac22a8d14805b0e04023801d0551002e00581b50e0e00b436d82050cce18c4080870d0932017402d802f0062017c0308203041e1c2c01986d5066e1bfc34e8cb9186a103453a4033801600cc35f420f80161afc21d84450dfa0f4c36a8033806630c2101c10100161c3435f84bf0406304a102c00b036a1c1c080870d112a1a72016c00b036a1c1c101802d0dd61ad4080800b0e1a126435f84bf178a338c33386fd0c62137c26e832f08760f4c36a420380161afc019c20d0d6900b6080800b0e1a1afc02e805b005a00cc02f806104061b5419c82e1060a1ad4259825d03ca2f1442c86fe840706d4005805b005a017c10c86b51b121a720fac571033a2f6436b41b58202098c0da8101001607d42e8870c83eb)))) (q (q (q (ReplayFast.packedGroup 6 0x14440068013002205f412682911a8236ec38d42918ce636720bec7390e221cbc2938d9d0cea19c424882910e6614440be85408523103c23d843b02a21502145c1e7026609242ec857b0a750046117800d049a004428a828b105e1cd43cb852901e60a442a083fd0b0e17042fb88770336067441184b11a8e1082148c5310a22198c22a882285170034008822f0026093414887ab0eae21cc14585d5188a171433c8877033a219c2888c2f10d50a46008800d049a08bc148877d0f8231e40f382a3111a14c4288866308aa221a151c52f052b0ff42af42918a5e0044006824d045e35b43388291185e31c43b942918a5e2f8c2988511052231c438e42918a2a07d4638876c851732ac3d5428183ce125a11ec0ad0019038e00b80e2846f006c07b422d865e172a100c2011509086e5828b7f07be2dea0f6c1ed13e202fc4f341ed817602dc537417f8bd6147a071c015043502b61268dba802707b4056822d0a6614540bf81e7046e2f24140823d01c6004c24e83dd07920b343b884bb176e274c321860e802702b4009423d834e32cc11e8662850308dc0bf80ad045a14cc006824d00221454122873f05021db20bfc1ed07ba02b411680e30e5a0a040bf87328503067430d423783da0f74056817e83db02b40f6823702fe1fd211bc5330a2a0e942a5822f84ca00320f6c533001a14540f683a504ca152a0f6c22d015a14cc0f6873d0a2a0f245ff875f179206741438291166a0e6411b40ad8a66003412680110a2a342414080ad045e091440d422f851608bc14a8540845f14cc6848281015a0a2c006822f045a093415187ca845f0034126822e854710ec226850d10310a56684828105161f2c410822d07fa149432385b709710a2e0f680ad850234243b4822d05020044684800d0ec61cc41268cab0a5219642ea8c6d090e0ff43af87470ec2134405642818022038c140869b0ef90a06071828104061ce2140c0e3045a0034126828103ce12746dd8753097a0cb45e782df0c1e18e46a685ef0ee21ddc187829713810a0625a8533001a09342a98dbb051630b4140877685170a043bb84d117f60a8c0ca84328503319c2ea858f0e5508ce54d813b1625038e071800d049a0a0411980f3044e17045a983bb08ee14a42c44281801a093407985150a66091411686630a9610ec1cc8c8b0afa0da42fe85f709222d4c20783bb08ee161c2928541153614441ec880281c707b40798515045a14cc006824d0aa601dc6ac822f0876038c3e9422f81e61454331854704660e642388c8081c70044417820d0a660034126850d104e038c331827114fd038e22680e30a8107b628a853303da0032116c533001a093428a82ab048a1e740088797040712ec2948d9883db093412241d597120a545c641518a62198a019cd4f06d500365f4800d0066209c019800d02a208bc16e8be90ae217642bd8d1b0ee100ce0a8819d0c3608ba006c151045e0b7428a8bbb092a2fa44ed8011001a07541fd819d0af21cd425d828708260a441cb861d073218cc11b803303da2cc4658820283ab0544006822f17d200441088822801b08bc28a8bbb092a2fa44ed8011049e079c2b885d7188a16c433c81d507f600346c581f5121e190c29884d509821dca0eac1d5011a04cc69241d587661db20a8c22f05ba07540a880110a2a276c11641d583aa08bc29480110f2e12ec60d41d58f3a00443e08be90a7e0fec11785151776125414081d50e4611f40f4878a850312fc3c5424598ea139211bc1a7196608f42a741f5849e07d2117c51513b6004a116c7130e461c74108c4bb0a52306a105c25118e9081e6508ba883ef0cbc194874c83e71d8c39e832b0e8d07ae1f48b9283ab094439141bd83ee103429f41a995a22b8426c8ae8822f276c08b41a1805600a40128a0a824304cc1ad41178792159a009c0130ce2045c5e085710e2609442c78784822f1e340098117024219d42dc854109721f1a090c0110ff1045e08b85310a2a12c42268436822f1fdc29880130ce6173433a849108be145408b840f049a10ec5dd866308fe08cc21a81a90ffe14a411640138d361ffc009869b049e1d0c099812082ff0f245ff411789462f5a056c531089a109a009c0110f460ecc3d24011802607cc0ea8cc1049a113c0088117015905461228133078502b61fd80ad0e3614b423540ad81e631d42fb86de8023004c00881f303aa3304126844f015a045e6c585710876175c2ea854f0922171411981a0815b0fec38987a10a5a0ffa009c0ad0bae045c315844f03aa07cc00880130876362c42d87a10f721e12056c1d5198209340568242822f004c21d81f303aa362c0088cc1049a2f0430f858f0c961e12056c245045d004e00982671981004e2278cc1095a0cc40f9801104ca198c2998013081635d464584d309e6345c1f6831d00ca031c0d381b707b6082c58f8b17141a28ec59381cb00e20842009c33100260fb400883c8802712b466084cf04ce13c2008ccc10022099c2ed4011998209946848331040e045c28a81bd1982116c22c8553089e07540f980fb04d2099c0b781eb0876110c0b4817107b60a2c299854b06f20044056815105fe362c15581330d5200e45698aa115aa28d45668779056205fa008c06f0022004c6c5821b055604cc4488bfc83d7045c0f582211a12081c28a81bd01f6) (ReplayFast.packedGroup 6 0x290a01cca2d174a2e7c0388a5480030a4c15b81cd0072000408989f7151628bc038c0dd00e216640514001800e066400085750b26178c05180dd149100e60038a8d14420e045258113007110663ca85a718ed0e0654681471441083e1078037141229cc58a8afd1612042c16281cd017229da02dcb6916de02fc160857500b6070c591846f168500162d285a70b361e5400280fe86fb01141abc00d079505b608680d902da03fa18ec2c518ba33da06fc0d91465012606f80488607339c4b642e386fa104a170c49d083507ce20284dc826f133c09b40619b7225b2022c26504c61f9c2a98061001a339c022812f07720b4c1678a9f012e321c24482e3096a124a022c00d17fe018426981f3190a12d42b184fb0a020c7406183d905c20c0c167804519890c761698c9d062e0ee41ec8d7083e7134c5ff800d08ce106418e810387b2040c0b941418256344a030cc8b00c1031e6bf871e80c30e040308171175d0186063841902821064173826900c105065d3814103e5031e20c838109a610a4063835705ce01860598ae516222a5c5c08a2919ee162c030442985a603441ae442789f635ea20cc169175d0e061ec8bae82070f6408183810aaa0ee218ecd2d063910565c08ab904562d420f7c42f0881031e0638ce8814307bc050409381260b121b1c2c50b36169415140938b3a16843ca8595012608341b1441397522ecc5b6414f829e1a82206c017012d102e5888a29027a2b921d8c2d7198e117214ac2950a7d02be05c80ae836b06d458343a98c6e0c2618483a914cd0aa60068262816702cc154414b829605244fb42b7857a0adc5cd414195ca2a5c0a08a2883bf077c0ff421f956a2d341158b7a8027004c24941bf82620ec2045c08b1212087c0df43ff832a06c2182c13b02922b7a166c22f03520b3409d830487a7098c13c40b3817a02ca1d9c201076618d21e1c1410286287a1d9c20102760ea60a38a02872f2af455784d915690dae5888351972204fc5724347942a28b426c8a2486632a0454e84d915210cb65548b0504562be218ecba716d613645d8431985a60d7a182ca8109b22a7217acb0f152204ec570420384062c42176ca97162204ec57242cd835208bc09d8a90845f2fc457e421f8116087c48441c780ce018c1da40a1838e028458d81c916b1080e4798a63027a27ca0ffc131048107de11781ff040627f452f40e18d8e22946c0889f0276228a04ac09501c1046626982cc822b046408a41f389a607cc0fb832d0e750b36522841485570fec1fe88848537044c61d421f857a0adc5cb421d843e29a4535821d14d90a4e013802b004a27ba0dfcba105622e7208ac11514ae043c53541bb837606dc0df41c78142071a10cc027005200944f44035806e00d2045c0bf02f616a42d581990116086208cc113023102860e681c5039607bc594408f80e2038405085a7041a150a01cc071004a066401c858d041a023a0e3c1c703df06ec0c781be838f071c0e78b20814b07bc29f4039852620940524035807200d4518421f8536087c1108aec822b0454089810b154902be05780bb14810aa61548a37015e281208cc119021a2962154c0b701622782151c11302f10a56222843d0f7902ce05980b913bd020601d8080852303341af428f86de1b82122c48109160c12121c24316aa07145924243838e072c58e41bf848609140e681bf168d09161218b3f03862d62121c1c1039e072c5a0423d969206fc5ad40a182f220fc050422f83fe052c2f9420b8a6a0e4a101c143028a279a0ffc605051d07d66bf877c8323129c611417d874a309a096c49b0c6217ac1768bef09b502b609680d1055100ce5ec845f1395004e0c8819e802301a4630400d8022004c0068291002600cc05680f3045e14542fd83690732152c2988d410a8100360be8033015a0044117800d049a1e743ff8579011a0b7441385110a820ff419b87d282fb004c01980ad01e634240be8821105217dc5a983bb08ee32fa0becd09002600cc05680f3002208bc006824d097607d43c980f302fa150429885110cc6115440c417d8a4e35046074013806600440098203102d00ce006824d015a0a0428a817d140202b4009800d049a00cc3cf82451a3a352c28d8c54806700cc056800d049a31c20a8c319092d00ce28a817d140202b40798011045e004c0a887b10f4a126c0ff853f07f60a1c019836b0a3617f433184910c9907fe28a8a010f4a14443df8d410c1a34720a8c51502fa28040568011045e003412681e703fe05441058511103a0a8c421420b8a2a280440e884082a303cc2bc83d3055610ec0a8884283ff004c250417d802605f4250817d015a08bc006824d047a082c0ff887d0a56090a0ffc5310a2207fc331424383ce0a52105c0ad01e6082a11ec17d015a03cc3db820b9052082c2fb417d815a00341268c7102f907d66ce85f9105105f60568013001a093428a817d048a146c2e3878682fb08f400840ad802208bc009800d049a05f40fa82cd03ea090c00880ad0a4e14fc6778d9c815b07d40068013045e0044056817c83eb090c009822f002205f428a87230eba1dc424e82ab0eee14c40fa42ab87f614ac65d847a84870034009822f002205f4126851105561c8c3ae877703ce35042ea8242855708bc0068013002205f412682ab059b36ec38b42ab845e)) (q (ReplayFast.packedGroup 6 0x6c00a81b915922bdc09e8099142102a61b58203049a321407e8230814f168c06680f5037203a2016c179001e021c0c6807f005a030201ec229112500b60f483d707ee0f3c1fc83ab030e00f408080a705b200b405480fb026e099c4e781f6826f09e41268496805b00b418f40a7814e3484016c02d02e504061eb83f90202184c0b28bf480ff1344298862907ae0634078834506720cfc16c83cf07ea0304212845300fe06bc6db824d0b1e17542fd85c505c611242c740f187ae063426885310c520fdc1fc83cf07560cf416c841f08a601fc0d782631b6d030611487ee810f003c043817906860f5c0c68bc7079e04dc62388bd0c5e329c1744087810e0304018c82f04b204cc018824903ce1f02060c08702f2003c1eb818d0322083c3e9826106720c2c17384990ab219942fd86670c6216c425f86cf0d960fe41cc836706d203c43ce81e5041a0b840fd84df03920af40608d2e841f098424c85590cce16c43ff87d31b5e1e720c8c2590322083c32f8bd90b1e1f820c8c307041d021e007817908ae0e843e788110a5e06341eb84c9082215b460d86730ce21fe42fd8c1d0aee0ce41dd83f908da0e646a9855880b714742938812801f016c0078835102a149c184400f80b60c5c04388530fbe0b7c00782550f5d021e29380871ac615ec33b89a8810f1f6c12289d680b705e411e805b010e202c5e7857b0cd22afc3ce408788e620040c8879080b7096402d8133048e1f8442a84cb05be021c434830117ca0bec41e430189ee0c0217dc34d0c5e21bc1fe86d9094e1ec2123c2fb060e095c3d4405b84b2016c23987d703d2091a130c2610f390d1e29389d70fa90cce6bf87ea866335fc43a431d8012211a18ac06f083a0b6a171cca9190211441b4424584aa0cca11ec2e3048a205c43c825910e608f442a82df0266317a122c24510a6131c40a85290ada19c460e8d62848b0914408884f04b2016a122c499048a308c40043078a5e0c1a171c2e3062a20d418bc86302662f4218ac52f04520c26243880885f7096429782fa860f197c5a98cbd0cc90bee09981ab1ac5021e1fd808685c70bec12f82e310be31c440242e38932157432f845f05c6367440542e38a5e04cc17142fb85f62f3a181c3030af619a460143038776069623b82fe82f3064c0bc81a4860306ac1e042ff8a5e341a17dc57b0a710b8e12f85591a0e357432f429f899217a214ac3cb060d05e60c9817910422034239881e82f30e840bc8882849f03743b242458a5212ec2b582590cd908f632f855c8467333c496422f950e2c1c09d8ade8433322c176407180e20cb2107c2590ab9081e1198ae68403288c5478147161905060a08b90835306a4117813d068d07f603c8285048907d6035806306b9072e1038b12834b1d9c3b484730ea9064e0068c4e82f308a440f416d82da09744c4416d8f6a093c40f411182220474552415f96022a9c1158af4812b02dc04a41498e6e093c39041419622052454b411f8ef6094c39a40cd819a323a08cc1fd113104560358438822707242b740bd817a1e02081c1f50c4903a65088a79028e2bda047c82110fa023c3f140dd9afe21fa05ec0090e7102be242848111fa13aa051c2d705a613ba050c2d705a613ca049c079057a0ac44d8408f84720e9a01ec03d00860c7a043c6d3093e047a02dcc210ab5011603c828512a624e44de88b71242339448540399b2a1bba012cb131536051c515400787960bb2002c5150771000613380010072134c00288f505a601141c28403080a102400681a513ba354414a400589a60114000848309fe12042028357076100060008005025e0df468c4005800a0df41818045079201141be800105ae335400284d31a3201a4232813108ce12cc173853508460494084836d02d2059405980070796154c2b080870b4610ac268842d033e34b410f832d043200945d18b6d0702023c159829e800b134c022800106fa016c002407d8ea635fc3a7405b85ae339c68c8467079201a409282ff060211941e585530ac201f421084d100b6030c5fe8172800b01141e4800106fa346409884d305ae01a423284670126011466a84b3000a0f2c2a98561076611bc1ff842d01d21082049c00106fa049468c408f839608f2012c36d004a2bf45398a091552024c0b28a38804b04540b2802480b707740c9400585ce04541b6800515fa282405c805a800b00145578a1515a202dc0b64005817a023c0028178811f02f452e8aa313f6106467b40058b4a166c16280ff000a03644f24071840204ec5518adb04562b2a02dca7314122b0418e8aa8804b02cc5b68a2b011e294a000c37d008a00941698cd509a60e141b68ce71a5a33fc1dc835f0616049417d82f700b6040c05980a10796154c2b0800106fe0c54043405b86fa00942698d2d07b201141698ce706be0bdc1dc812518f633fc66a838506da0c5c2138d5f00b6059403840a1841e2aa2038c309041e123202dc11916de2af458a8a9d017a0d8a012c2e306fa0db42098025072e00dc673814112da0cc408582c50b42166c0b08331045e0b342d2802700b602f40bc402588260d1c0128045072e00dc1be836d19160cc408582c50b4201c467f827302be0abc05080af0b0901c61b6839706620b142cd85a5068e31dc117403987960112000c039000228545b28b6100e2) (ReplayFast.packedGroup 6 0xf541e4816f02e2016c1e984ad09da13340dd848509e609e42b0855301ca000c1b682f701f603e46ac8c6300d203541c381a7034200d4059832d01d628cc2d08585056e03a45d640eb954604f44fd40e9856a0aec5cd40e795c604f451340e582de018c1e984ad0fca13c427984cd1b3e01c2069c5bd0425018e07d80f900c633ea067c533001d03365b88ad7028a285a060c11501b62f0a054c29d08c5029e2068c0480b7016c0bb815e8133255c0fb408d92ae235c0b9408789f614041c8406798b207fa02dc11b0221004e12d82510862004a018c07b0b460d8408281388027096c128805b07e21e62007c0fb01f2322c073400b99660774259801280070024001800b001a003a001c00300120f741ed800b001a0e541cd8baa8017000c00483dd07b60f7449d40038006002c004800f810e019c00784c90f921f7428e8030810f1eb46bf87b080cf0f743d8805b102e079c09982490baa17ec37b8bd48017021c001805b0012019c29081510015019e41982810f85016e12882d08063096c145400f801e08a402d400f8ad619cc33885fb183a003c1cf83bd1ac2139a007c8131b7a1f72005c3dd0dee20cc29080f30cae11dc23c4003801200c400184af06762fcc267800d04c6176c61c834100ce085c20e866f00160b6401686d102560c42001c003011a00340078c6910e1003e006808d0006003c61b87af1b762052046c003010f002429385c90bee3222033c4ab08c100c6006800907ba0f34131802d1721003e12f800e805b096c128825f0f35000e00483dd00ee00340188003005a176c62b8217153e0a52016c02d00ce21e43d8883d014e129c16e808d0cce12442f585b105de0bc4193828501a6021c4344067805a019c3e28849095202345db85e70c1e0c9c24885eb0b6231f414280d31116021e0ce840f1a3e07e2033c0a70cbe2d4c03383bb094e0692018c00d005a026401888790f6221cc5e286670b6218c404387e08063003401680c1015200c2060c83505021f12054c4990605021e67181fb05c2021c4344099801a002406080a9005a0f741e6899501321e944228849093a0bfa054c009001a02a4060c8790f6221cc41e8499014e0234197817f0ccd00b612f802c8153093400483dd001a0f3404c87a5108a212424e89d305fd02660338bb7045a15ec04c889680cf1f1427a87a48033026c04e8d170196361c00c801700ce019427984cd051a118a053cbc5094a1e9204cc669178a300c24c87c0810f066c6b3402d84b61f12007c25b0f5d0026004802d001e05e40548087014e205a043c179001e00b400480a9010e1e443f98099095a133c6c3861704120d0c04684a907ae06341fc87c9191613240f280f304b634dc44e82dd17c1026640884bb0f2202a43f9808d001a204c3e4820d013218fc04e82dd101e22e45f4824d066d02a61eb818d1769029e3ff879d001a20cc3e981e5014e20bc30b80f304b6082469e85b31a6d029e00688331b6203cc2d785fb1a79021e0bc800f005a00241eb830b031a00345da808709a60d0c25684cf0c2e0f841fc8d870132085407582d719e20e6464584010212029c16e80f30cad029e14986c30ff603cc5418201151207b411d80ce810f0f5c0c68bb5001a026404e80870f9e1fe43cb82dd176e13240f2808d095222cc6034087813a003404386610ff60e740798a9b19162eaa043c4bb0bd21e32004c02d001e05e41eb818d176a02a41a183f90732002406685731a3900260068009014e1eb43ee883b04aa12a404340a9815200340d140a987ae06345da800d0152002406040cd801a0c72060c7c3103a211a054c3d7031a2ed425d8121001a00243d6881d1075029e0998527049502660e3818a805f35e431e840a805b00b400781790132029c405882f102e0b7c5e7860f0c1a17ec0178389106500be2f58d0919821ffc12680a9104e034c01782850336123c3ce40a9864a1e72053c02d001e0034053880118ca204a053c179001e00b404c800d0b86201440380a9078a03cc05340a9895a1fc46128bb71006183428c8134813300b40078179013202a44058833102e2f3c30685fb0c4231bc142839d0a42190429e843b140e209a054c179001e00b404c805b0a990266684809910161ffc40b832b179e183c2f585ef06360fac10282850182209a04cc0990151030614c8bcb140d026625d8d090a2a0b7c60f87f3179e306c307851b0132145c40740a98976342440085e90fe100b6007802d02f1029e1ce8c5b11d6322c4e14099865604b2016c02d01321f8400680a70fd9026600680a9179e04cc12881ab0a3a0262054c00d191a1f62016c02d019a34242b4824d0152030442a40cd83d20944099800d1a660c72060c0a710c100b60608d090ad209340998c8d0059030612880a9099207a406085e9068d03066a58836815304cc0f480e4814f14846c740998c221f72043c13305ba0c04687402d83d210440728850801f021c0168179001e20d43e88099102a029c2a083fd102a13242938bf8814f0ce4264852707ae13444ff829701e220c430083728133205441a87d1053e1ff203fcb07143e04f456f403d94522e440a68a96805b00b4043811902660ccc264835b066100b60bc800f010e0f5c03f802d068a0ce41e780c1007a07a429681ad0132075c5a8409987e60eb405380a901ee))) (q (q (ReplayFast.packedGroup 6 0x100c00a405787ca2762029c1d30719013e027892901722292001c00300f1012627f85050a960e2c018403593260f1c4704025804a250c0e28944805f00bc1918934806301e414286dc805f047408d892a804b250c4b7401b8466333c488814311b5005e5dd83ca802b364c6a8853e801f1214240800f09d9004e02c80571101004649e88f10276051c4918d111175003e6bb84f0801722ec49e813d1245001e1178017003629ca001c2b1057626b2000c00104da0044005802f0006004400580070002003c01a805a80230004003800b000600441e2801319160092009c00d00c90046001800b0002003e00680668007000c003800f019e0aa40a0800f0006002c1d283ca801f0044000838b001d004600080070022004c1fb8d2b00b5004e005800100220fb403080010016077c1c58c9304ca13cc166882d045d004600580670001002e00080070026002c4c78024801f0994008400b8006004c007800b0751003e0098003000e0054299800e802b004c1d480130062000c003800112ae2f7c094838f002a090413581e300be06a427981cb049d00c6003800102e6099404c4013800e012400180070002004c4b680531b7214cc01840138002016c1ab80070026313a02dc26506d5001e0b48161000e016c1d4400782c201a4006800680d3000c1ea800100ce0004132800307aa0dac3f28085189d01966dc809c800f016c003800280b70e2c000400787aa001a007c003001e0ea201acd2b15e6348a005c3d50015007e0448010802f0c140a18ac08023016c0da400b92ae03ec0468c8b001e32d401a838e800300041378001002e002c008801f0049016e0a58a09029a29ca00fc00b0002005c0088d11040d004600880fa802f005c1338000802f007c5f4800104de05a400b822f0cde0874182801b827e299a00bc00307aa007c0068c4f02d205bc000826f07b2002c07d8c8b010603e40348311003606c402d8017161d016e19683df027e2b8a00fc00307aa000400f827502aa049c1e5801c803f000c1ea800107962c44133816906a1005e09f8ae08003005c0008185031a000c0ac826902c2045c04384270592001200bc001002e063449d401d952e2b940a18b90802f0584000401383961f945d74001803a004c012801d002609e41e9800d0016000c00f8001002e34ac3f282ec802f329c2a983f70ac20f1404e8d23013601940b98017002a038c1bb8107033e351428940018002189406e808f040d007e00f804987f21f941fa401f801a0124695801e8093003417687e5003d00760b4816f00060f5400983d3001a0ea400e8c5919ce01c420681b0803b000c1ea83d3001a05a400983a905da1f9417a8c4f02de086c00e846f009229cc1108af080930f7c54a8ae280270f4c009800d11ae255c0018173001e322c29a838f0306154400f4013800602841c3816907b20f4c13c80630026154c205805b0ac2110420280490a2502860018c8b0026255c10580a100b7000c1e98c8b00160f541ec808302d2018c4ab800d00b6313a050c1b7037201a411b408383ea03ea01ac5350305007610d832d043e0f7c55b822b169d004e280850b0a0e143c6ac400b801600d40098083095a0072047c96d1a56339c0e540838b46300201ac035005a002c133807f82d22e4a01ac00b02a60f4a00ec5a30069004e005816302d20eba005c00b0026329c001815d04ce05c40fb800f09f61594016807e8027002c137800b042a000c00983d502e600fc1a983a28027002c00982671b6e005c00d89cf01f207da009c00b04ce020c0068be90aca313c27d8501003a004c117401d8006255c64580fb011a03e41c9806b07b2007415384cd18d60e0c042c0130621020e0058267005a08bc005802d04ce0176031807e8017000c005805d030a06340b0815904d2159404380a1000900d601a81b080bb020c001800b09a60db40ae815904d20214066808f08de00b41218b5d15ba2ac45978a1d00ba043c06c80ff03e2034a047c083011e002a042c00b190e0214005808303120614257834b011e010418a840d0371023e0ac8414810b002c0ac8083031213cc05384148107002c0c683ca803308ac5a5400b8032002c5d740198032322c00582068033002c13c800307a612b40068561011e280430b83f900320d5404189570751020e0b9838f0156060c0428082811f0f4c00580030152255c1d487e5011d02a60b9838f011e142402f818305e6020e04181f2811f003400fc1cb189d002e0058219001605bc00183d9003e0f4c2568d8509f614041c981ef0c12110201ac2db0371007e005816f0829002e00183d907aa09e41ab800b06f60de41ba801f0be2098c2a985610a26065c4b181b8803f000c1ea8357001605bc64580708017000c1ec83d30aa612b401a800b0be230146cf801f002e0654266849305ca135a005c03507a603940b7800307b20f5413c80a907521d9400184ad049a03bc00584f1096e1334047851d0ada19cc2e28239044d02a601a83d301ca05bc00183d907aa09e402d800b0751016e196821f07be039a005c56100160bdc1e4400b85aa036c2568553001604541ac80c101ee019429a801b1a4e118a005c2d509c2154c17980fb1ab2002c0348535015100d61e984ad01ca13b42668035036e06e4034801b01ee0ea201ac00307aa313c07283a90006) (ReplayFast.packedGroup 6 0x2dcc5af8277160e00041514019817602d450f8ca7148d00165c8803b0796001409880188047008c0218b068047008c014802b15be00cc5598b910fca287c039803f150e042c020836d17b60e544b9809105ce0f44660831880532b7c01f8a8700620072011c04505a60344097802300662acc01f802904da1b42022c04506da00cc559803f150e035c08580ff0b361694583804918ee287a024c0891721011616981bf003300cc559803f0031010e0b08b92807f049c5c9803f00362e4201fc07f15be00fc6458b8f17262c1c0198ab31722007c18887e5143e01041b6836f17160c4c1638d310549010606f859d0f2a09fc17383c8807f235c02e403b89d20f2a010c033156633c44be8020806b02fc01a8b8c805702dc0158a1e80730fb45c84035816e02c401a8a1f148e0ce46424035816e02c450f80c3148d00ce0b78b9280631f941e1402f87de2e42004cb910012007a016cbe907a100ae05f80b117222e346698a4680332dcc368846f003100a60ed81d10041000e13e82cb05f2324421781950506000a00fc7190e62007c0c9816d04ae197c0198768803f064c3b3401b803e006a008c01f0021002600f8008804b007c0564023803e01ba003c0070281007e000801e80432d2c1158b72803f007c34c800d029d007e350801f0d1e12ec24c8529061a1a0200fc6a1003e1954346401f8d42133417584730d11006e1f4801080170f7413d802b0076072402885e50bba0a241978329001633ac29b836d0729005e0e78080802700b400940158d361caa009c013029100461f2800980120f1400080110036003400b8529002a0ab403e401b8e721d0c05e80170ea6113c3bb83fd09862f3c3078d350e45005e1a181b280230004004801700220f1408182110029005e00080bd002300340044007803e001a004c00100120f9c19380110f060f3c19c834f06920d3400d87510ef60b7c5e7860f0af617bc33b830f00960a5c3bf82d90c7626a43ad4011800200241f383cf05ce0bf41ee8b13175628ac08d80b7012a013451f84a70b4e155c3ca865f01222d4c03a83be8007000c2494009801200443c1816702fa0fe400b875a8037132439440178a4e0f5c24387508023002400b83f900221ce41eb8753179e15ec3348334802f00241e783f9002e006c11f83d70a52121c392874919de320a00dc3d500361d5c29383d7090e1d3200dc49908e6308c1eb8744802f1ce400b877d095e08fc661877105561cac3bb849f03d213141eb80230ea5005e24c83d7002d004623483d50021005e6118752801300241fc40159afe1d02004c3dd07aa0022009c25d04a61c42008c51d0eb1003e0868180801700a4089400393aa0054282850f00060164005800f07de0edc0b0882a8017000c02a8059002a002c1dc800f8006232400a80130086010401f8405139a24346ca828f1365002e00a80030026010c020803f0a0a143c202800b1056003c1f68123013d003e001800b0a1e1414415805500b200541da83f880170f9c00a800300260f9402c80af001623d4021804119ae00e2005c8c9002a004c021803f0806101437186f30e0210fc0ab400393b2005c001800b001e1f9466b805e8017000c13a800300160054000800f002209c400b87e919ae005403c82850806241c6c9876e8023003c00b815b0126000c0298cd7000201e4015801104e208542f883210036101c0848125004230ec0b5401b802a01e420289070eea23c41b28580802f00540008061001f120427f800f177600c2007c003002a03246c1800b04ea111c6274003802e00c400d800b002a100c20284ff08ba15942018015080a1174242848109e21fa43f2826900ee013c00a840508061174007802f090a1204278815b0006140c1c684090dce009400080790056031c61d89248063002c1e5401b8016005401884850902006c05184ed18b2220200dc0150002018a00bc001002a121424084ed1499002e00583e713b1004600a80111499002e02b848109fe006c00580491775002e00d805b006a0e2c46b8957002e074c00a80fb00d635940058044806b006c1fc805b02d200d2031c403080a11745264035890213fc5dd80e104ce00d202dc3c50196005c24084ff04ca2eea00dc0ed003501261398275002d011600a8485090213ac02484170089006e02d8063003501862428481018900d600a8079090a100c240840509e2117420b89c906ca23ba00dc01b1a22005c03d80151b72025a00dc2630036005424284030902102401a81d9134a031400a88fd00d6078400a8240806b0054242840309021014278845d006a23d408f405b83fa0f3a00bc015090a100c240840509e2117448b401593aa005415484ff0902005a00ac18d0029012602481cf03862562024c98b038225a201cc079050a100c2028d93007100560248c8b0552005466b805a80bf01e4201899d13ba22ec0de895480b72674478822312a900561548279055201242a280150542017a00ac2a904f2016c03082fd0092151400a4061855209e415080490a8a23d46b9800100f20a142018d930ed9017e03c82850806265c4bb89d112a2268c052405b93aa017c024850509fe152402d82d30902121427683ed05220056150801480b7017c47a8485090213c4000805a80bf0aa4225804880b701e4201876d050e1cfa00ac079050a)) (q (ReplayFast.packedGroup 4 0x98c0098003000a001c5c981610621001e00183dd064e00145c7803f150e35f41b28b9105ee00b40ea4003807e000c004836d1726001c0bc801b003a181c01e4007807e05040088178800700240018005171e00cc559803f150e035c5c88047002e2222001c005171e00fc15f82bb05860ad45c68b89172a2e2c003802516e600cc559899f0456000c5a54009972200240f5801e80130024002c033156600fc543810b133600141ee800b160e00d4007801902f616942cd82c506da08d465f8b730b8233c411281c917290066002800b007e050400bc01b1725003e002800b160e00d41ee8033156600fc543810b004e00dc00c8007171a005c0cc85a9001d0066002800b160e00d41ee8033156600fc543810b004e00dc484801700722e3200bc00500162c1c01a83dd00662acc01f8a8702160acc16082b917162e545c4827d002e05ec2d2859b058a0db40104017801600fc0da8c110281002e017800580462e341cc8033156600fc543800500da0abc16782c905ae2e2c00b82c506da0dc400c800b02ea266c0bc83e30c921862005c023160e00045ca8b8b17122e340198ab3007e2a1c0858027006e00a45a5818f16660724005808a8053009c01b81c30535005e5ca8b8d00662acc01f8a870216009c2d0859b0b4a00640408017039a) (ReplayFast.packedGroup 1 0x600046bf80048003003400080bc800b000400687810a5231cc64180148007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17610 : (runProg 6 (evenMask 217) (s17610,get4 s17610 0) p17610).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h26 h27 h42 h45 h46 h47 h64 h78 h79 h86 h90 h91 h95 h96 h106 h109 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u57 (R u42 (R u26 Z2956 26) 42) 57)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u41 := (R u57 (R u45 (R u42 Z2089 42) 45) 57)
  have good : Claims4 f s17610 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5533 u93 93),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1102,(R Z6775 u46 46),Z1102,Z1102⟩,(R u57 (R u53 Z2525 53) 57),Z3719⟩,⟨⟨(R u65 Z212 65),(R Z5851 u127 127),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u65 Z1694 65),(R (R Z7117 u64 64) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2738 117),(R (R Z3980 u78 78) u86 86)⟩,⟨⟨Z523,Z6210,Z523,Z523⟩,⟨Z1970,Z7439,Z1970,Z1970⟩,(R u121 Z2933 121),Z4696⟩,⟨⟨(R (R Z783 u15 15) u32 32),Z6502,(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z2224,(R (R (R Z7729 u46 46) u64 64) u128 128),Z2224,Z2224⟩,Z3352,(R (R Z4902 u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5571 u93 93) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u26 Z1302 26),(R (R Z6868 u64 64) u128 128),(R u26 Z1302 26),(R u26 Z1302 26)⟩,Z2611,Z3778⟩,⟨⟨(R Z302 u15 15),Z5962,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1799,Z7177,Z1799,Z1799⟩,(R u53 Z2759 53),(R (R Z4048 u78 78) u127 127)⟩,⟨⟨(R u68 Z577 68),Z6286,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z2026,Z7510,Z2026,Z2026⟩,(R u57 Z3002 57),(R (R Z4766 u78 78) u86 86)⟩,⟨⟨(R Z913 u86 86),Z6606,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2267,Z7821,Z2267,Z2267⟩,Z3427,(R Z5133 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5697 u127 127),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R (R Z1444 u90 90) u91 91),Z6976,(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,Z2670,Z3829⟩,⟨⟨(R u4 Z353 4),Z6034,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u4 Z1837 4),(R (R Z7306 u64 64) u128 128),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2817 53),(R Z4374 u93 93)⟩,⟨⟨Z657,Z6350,Z657,Z657⟩,⟨Z2062,Z7576,Z2062,Z2062⟩,(R (R Z3075 u58 58) u64 64),(R Z4846 u78 78)⟩,⟨⟨(R u4 Z978 4),(R (R Z6672 u64 64) u128 128),(R u4 Z978 4),(R u4 Z978 4)⟩,(R (R (R u45 (R Z2320 u41 41) 45) u46 46) u61 61),Z3563,(R (R Z5189 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5751 u127 127),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1520,Z7058,Z1520,Z1520⟩,Z2715,Z3874⟩,⟨⟨(R u65 Z422 65),Z6130,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u117 Z1900 117),(R (R Z7387 u64 64) u128 128),(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2891,Z4604⟩,⟨⟨(R u95 (R u79 Z741 79) 95),Z6426,(R u95 (R u79 Z741 79) 95),(R u95 (R u79 Z741 79) 95)⟩,⟨(R u121 Z2123 121),(R (R Z7666 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3203,(R Z4884 u78 78)⟩,⟨⟨(R u68 Z1015 68),Z6719,(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3641,(R (R Z5284 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5540 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1182,(R (R Z6792 u64 64) u128 128),Z1182,Z1182⟩,(R u121 (R u117 Z2551 117) 121),Z3733⟩,⟨⟨(R u65 Z219 65),Z5860,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1735,(R Z7149 u47 47),Z1735,Z1735⟩,(R u117 Z2744 117),(R Z4016 u78 78)⟩,⟨⟨Z546,(R Z6224 u47 47),Z546,Z546⟩,⟨Z1975,(R (R Z7467 u64 64) u128 128),Z1975,Z1975⟩,(R u121 Z2939 121),Z4722⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z6524 u47 47),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z2233,(R (R Z7747 u64 64) u128 128),Z2233,Z2233⟩,Z3359,(R (R Z5068 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5580 u93 93) u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R u26 (R Z1313 u25 25) 26) u58 58),(R (R (R Z6880 u46 46) u64 64) u128 128),(R (R u26 (R Z1313 u25 25) 26) u58 58),(R (R u26 (R Z1313 u25 25) 26) u58 58)⟩,Z2639,Z3784⟩,⟨⟨(R u79 Z322 79),Z5978,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1815,(R (R Z7201 u64 64) u128 128),Z1815,Z1815⟩,(R u53 Z2763 53),(R Z4146 u86 86)⟩,⟨⟨(R u68 Z586 68),Z6302,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z2032,Z7520,Z2032,Z2032⟩,(R u57 (R u27 Z3012 27) 57),(R (R Z4782 u78 78) u87 87)⟩,⟨⟨Z917,(R (R Z6628 u64 64) u128 128),Z917,Z917⟩,⟨Z2278,(R (R (R Z7841 u47 47) u64 64) u128 128),Z2278,Z2278⟩,Z3471,(R (R Z5147 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z5707 u127 127),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R (R Z1472 u25 25) u61 61),(R (R Z7015 u64 64) u128 128),(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,Z2692,Z3837⟩,⟨⟨(R u68 Z371 68),Z6062,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u68 Z1853 68),(R Z7328 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2821 53),(R Z4414 u93 93)⟩,⟨⟨Z664,Z6364,Z664,Z664⟩,⟨Z2067,(R (R Z7587 u64 64) u128 128),Z2067,Z2067⟩,(R Z3100 u128 128),(R Z4853 u78 78)⟩,⟨⟨(R u4 Z986 4),Z6682,(R u4 Z986 4),(R u4 Z986 4)⟩,(R (R (R Z2396 u78 78) u106 106) u109 109),Z3569,(R (R Z5226 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5806 u127 127),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u96 (R u95 Z1635 95) 96),Z7068,(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,(R u53 Z2721 53),Z3878⟩,⟨⟨(R u65 Z430 65),Z6150,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1931,(R (R Z7397 u64 64) u128 128),Z1931,Z1931⟩,Z2904,Z4663⟩,⟨⟨(R u95 (R u79 Z747 79) 95),Z6442,(R u95 (R u79 Z747 79) 95),(R u95 (R u79 Z747 79) 95)⟩,⟨(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58),(R (R Z7677 u64 64) u128 128),(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2159 u41 41) 42) u46 46) u58 58)⟩,(R Z3208 u128 128),(R (R Z4888 u78 78) u127 127)⟩,⟨⟨(R u53 Z1038 53),Z6734,(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2484,Z3674,(R (R Z5309 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5555 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1207 u32 32),(R Z6814 u46 46),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R Z2582 u58 58),Z3739⟩,⟨⟨Z250,(R Z5867 u127 127),Z250,Z250⟩,⟨(R Z1762 u106 106),(R (R Z7162 u64 64) u128 128),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u117 Z2750 117),(R Z4038 u78 78)⟩,⟨⟨(R u4 Z555 4),Z6234,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z2004,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2004,Z2004⟩,(R u121 Z2943 121),(R (R (R Z4754 u78 78) u86 86) u93 93)⟩,⟨⟨(R u65 Z843 65),Z6542,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2238,(R (R (R Z7765 u46 46) u64 64) u128 128),Z2238,Z2238⟩,Z3384,(R (R Z5106 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5584 u93 93),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R u27 (R Z1367 u25 25) 27) u31 31),Z6904,(R (R u27 (R Z1367 u25 25) 27) u31 31),(R (R u27 (R Z1367 u25 25) 27) u31 31)⟩,Z2659,Z3799⟩,⟨⟨(R u4 Z339 4),Z6010,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u4 Z1822 4),(R Z7253 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2784 117),(R Z4178 u86 86)⟩,⟨⟨(R u68 Z592 68),Z6322,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z2052,Z7529,Z2052,Z2052⟩,(R u121 Z3027 121),(R (R Z4819 u78 78) u93 93)⟩,⟨⟨(R (R Z964 u87 87) u91 91),Z6646,(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R Z2290 u106 106),(R (R (R Z7851 u46 46) u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3531,(R (R Z5164 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z5722,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u26 Z1506 26),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u26 Z1506 26),(R u26 Z1506 26)⟩,Z2699,Z3858⟩,⟨⟨(R u68 Z378 68),(R Z6086 u46 46),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u68 Z1860 68),(R (R Z7342 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2844 117),Z4494⟩,⟨⟨(R u79 Z733 79),(R Z6386 u46 46),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z2072,(R (R (R Z7629 u46 46) u64 64) u128 128),Z2072,Z2072⟩,(R Z3104 u128 128),(R Z4857 u78 78)⟩,⟨⟨(R u68 Z999 68),(R Z6694 u46 46),(R u68 Z999 68),(R u68 Z999 68)⟩,(R (R Z2400 u78 78) u106 106),Z3589,(R (R Z5233 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5812,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 Z1643 96),(R Z7079 u47 47),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u53 Z2726 53),Z3882⟩,⟨⟨(R u42 Z453 42),(R (R Z6166 u64 64) u128 128),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R Z1949 u46 46),(R (R Z7410 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R Z2909 u128 128),Z4678⟩,⟨⟨(R u95 (R u79 Z751 79) 95),Z6454,(R u95 (R u79 Z751 79) 95),(R u95 (R u79 Z751 79) 95)⟩,⟨Z2209,(R Z7693 u46 46),Z2209,Z2209⟩,(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R Z4893 u78 78) u127 127)⟩,⟨⟨Z1088,Z6742,Z1088,Z1088⟩,Z2495,Z3689,(R Z5521 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5566 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1231 u86 86) u87 87),(R Z6836 u47 47),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,Z2607,Z3760⟩,⟨⟨(R Z277 u86 86),(R Z5872 u127 127),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1782,(R Z7170 u47 47),Z1782,Z1782⟩,(R u53 Z2755 53),(R Z4044 u78 78)⟩,⟨⟨(R u4 Z563 4),Z6266,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z2012,(R (R Z7500 u64 64) u128 128),Z2012,Z2012⟩,(R u121 Z2977 121),(R (R Z4761 u78 78) u86 86)⟩,⟨⟨Z859,Z6562,Z859,Z859⟩,⟨Z2242,Z7801,Z2242,Z2242⟩,Z3390,(R (R Z5112 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z5675,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u27 (R u26 Z1398 26) 27),(R (R Z6945 u64 64) u128 128),(R u27 (R u26 Z1398 26) 27),(R u27 (R u26 Z1398 26) 27)⟩,Z2665,Z3809⟩,⟨⟨(R u4 Z346 4),(R (R Z6025 u64 64) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u4 Z1831 4),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2807 53),(R Z4220 u87 87)⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),Z6342,(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨Z2058,(R Z7549 u47 47),Z2058,Z2058⟩,Z3062,(R (R (R Z4825 u78 78) u93 93) u127 127)⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z6658 u46 46),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,(R Z2294 u106 106),Z3540,(R Z5181 u86 86)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z5741,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1510,Z7042,Z1510,Z1510⟩,Z2709,Z3862⟩,⟨⟨(R u1 Z398 1),Z6106,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1871,(R Z7350 u47 47),Z1871,Z1871⟩,Z2878,Z4546⟩,⟨⟨(R u95 (R u79 Z737 79) 95),Z6406,(R u95 (R u79 Z737 79) 95),(R u95 (R u79 Z737 79) 95)⟩,⟨Z2078,Z7641,Z2078,Z2078⟩,(R (R (R Z3180 u58 58) u61 61) u64 64),(R Z4873 u78 78)⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u79 Z2445 79),Z3595,(R Z5265 u87 87)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z5816 u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z7103 u46 46),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R u53 Z2732 53),Z3886⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z6178,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1962,(R (R Z7422 u64 64) u128 128),Z1962,Z1962⟩,(R (R (R u57 (R (R Z2929 u25 25) u41 41) 57) u58 58) u61 61),Z4686⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z6482 u47 47),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z2220,(R Z7720 u47 47),Z2220,Z2220⟩,Z3333,(R Z4898 u78 78)⟩,⟨⟨Z1097,Z6749,Z1097,Z1097⟩,(R Z2505 u128 128),Z3708,(R Z5528 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5536 u93 93),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1135,(R (R Z6778 u64 64) u128 128),Z1135,Z1135⟩,(R u121 (R u117 Z2538 117) 121),Z3725⟩,⟨⟨(R u65 Z213 65),(R Z5852 u127 127),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u65 Z1698 65),(R Z7125 u47 47),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2739 117),(R (R Z3982 u78 78) u87 87)⟩,⟨⟨(R u79 Z526 79),Z6214,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1971,(R Z7441 u47 47),Z1971,Z1971⟩,(R u121 Z2935 121),Z4702⟩,⟨⟨(R Z784 u32 32),Z6506,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z2225,(R Z7730 u47 47),Z2225,Z2225⟩,Z3353,(R (R Z4903 u78 78) u127 127)⟩⟩,⟨⟨⟨Z35,(R Z5573 u93 93),Z35,Z35⟩,⟨(R u26 Z1305 26),(R Z6871 u47 47),(R u26 Z1305 26),(R u26 Z1305 26)⟩,Z2613,Z3780⟩,⟨⟨(R Z303 u15 15),Z5966,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1808,(R (R Z7187 u64 64) u128 128),Z1808,Z1808⟩,(R u53 Z2760 53),(R (R Z4122 u86 86) u87 87)⟩,⟨⟨(R u68 Z580 68),(R (R Z6290 u64 64) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z2027,(R (R Z7511 u64 64) u128 128),Z2027,Z2027⟩,(R u57 (R u27 Z3003 27) 57),(R (R (R Z4767 u78 78) u86 86) u127 127)⟩,⟨⟨(R Z914 u90 90),(R Z6614 u46 46),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2273,(R (R (R Z7831 u47 47) u64 64) u128 128),Z2273,Z2273⟩,Z3430,(R Z5134 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z5701 u127 127),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R (R (R Z1469 u25 25) u31 31) u61 61),(R (R Z6981 u64 64) u128 128),(R (R (R Z1469 u25 25) u31 31) u61 61),(R (R (R Z1469 u25 25) u31 31) u61 61)⟩,Z2671,Z3830⟩,⟨⟨(R u68 Z361 68),Z6050,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u4 Z1838 4),(R Z7317 u47 47),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2818 53),(R Z4375 u93 93)⟩,⟨⟨Z658,Z6354,Z658,Z658⟩,⟨Z2064,(R (R Z7577 u64 64) u128 128),Z2064,Z2064⟩,Z3094,(R (R Z4848 u78 78) u127 127)⟩,⟨⟨(R u4 Z980 4),(R Z6673 u46 46),(R u4 Z980 4),(R u4 Z980 4)⟩,(R (R (R u45 (R Z2321 u41 41) 45) u47 47) u61 61),Z3564,(R (R Z5191 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5752 u127 127),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R (R (R (R Z1551 u78 78) u86 86) u90 90) u93 93),(R Z7064 u46 46),(R (R (R (R Z1551 u78 78) u86 86) u90 90) u93 93),(R (R (R (R Z1551 u78 78) u86 86) u90 90) u93 93)⟩,Z2716,Z3875⟩,⟨⟨(R u65 Z424 65),Z6140,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u117 Z1907 117),(R (R Z7391 u64 64) u128 128),(R u117 Z1907 117),(R u117 Z1907 117)⟩,Z2892,Z4608⟩,⟨⟨(R u95 (R u79 Z743 79) 95),Z6430,(R u95 (R u79 Z743 79) 95),(R u95 (R u79 Z743 79) 95)⟩,⟨(R u121 Z2125 121),(R Z7670 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3205 u128 128),(R Z4885 u78 78)⟩,⟨⟨(R u68 Z1016 68),(R Z6727 u46 46),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3642,(R (R Z5297 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5541 u93 93) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1185,Z6798,Z1185,Z1185⟩,Z2560,Z3735⟩,⟨⟨Z225,(R Z5862 u127 127),Z225,Z225⟩,⟨Z1750,(R (R Z7151 u64 64) u128 128),Z1750,Z1750⟩,(R u117 Z2747 117),(R Z4026 u78 78)⟩,⟨⟨(R u4 Z548 4),Z6226,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1977,Z7468,Z1977,Z1977⟩,(R u121 Z2940 121),(R Z4726 u127 127)⟩,⟨⟨(R u79 Z793 79),Z6526,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2235,(R (R Z7753 u64 64) u128 128),Z2235,Z2235⟩,Z3373,(R (R (R Z5072 u86 86) u87 87) u127 127)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z5581 u93 93),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u27 Z1349 27),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u27 Z1349 27),(R u27 Z1349 27)⟩,Z2645,Z3786⟩,⟨⟨(R Z330 u87 87),Z5986,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1816,(R Z7212 u47 47),Z1816,Z1816⟩,(R u117 Z2780 117),(R Z4166 u86 86)⟩,⟨⟨(R u68 Z587 68),Z6306,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z2033,(R (R Z7521 u64 64) u128 128),Z2033,Z2033⟩,(R u57 Z3013 57),(R (R (R Z4783 u78 78) u87 87) u127 127)⟩,⟨⟨(R u27 Z928 27),Z6630,(R u27 Z928 27),(R u27 Z928 27)⟩,⟨Z2285,(R (R (R Z7847 u47 47) u64 64) u128 128),Z2285,Z2285⟩,Z3472,(R Z5161 u86 86)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z5719,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R (R (R Z1473 u25 25) u31 31) u61 61),(R (R Z7021 u64 64) u128 128),(R (R (R Z1473 u25 25) u31 31) u61 61),(R (R (R Z1473 u25 25) u31 31) u61 61)⟩,Z2693,Z3839⟩,⟨⟨(R u68 Z372 68),Z6074,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u68 Z1854 68),(R (R Z7331 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2822 53),(R (R Z4417 u93 93) u127 127)⟩,⟨⟨Z666,Z6372,Z666,Z666⟩,⟨Z2068,(R (R Z7596 u64 64) u128 128),Z2068,Z2068⟩,(R Z3101 u128 128),(R Z4854 u78 78)⟩,⟨⟨(R u4 Z987 4),(R (R Z6685 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,(R (R (R Z2397 u78 78) u106 106) u109 109),Z3574,(R (R Z5228 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5807,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 (R u95 Z1637 95) 96),Z7071,(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,(R u53 Z2722 53),Z3879⟩,⟨⟨(R u65 Z431 65),(R Z6153 u46 46),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1937,Z7400,Z1937,Z1937⟩,(R Z2906 u128 128),(R Z4670 u127 127)⟩,⟨⟨(R u95 (R u79 Z748 79) 95),(R (R Z6446 u64 64) u128 128),(R u95 (R u79 Z748 79) 95),(R u95 (R u79 Z748 79) 95)⟩,⟨(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58)⟩,(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z4889 u78 78)⟩,⟨⟨(R (R (R Z1070 u86 86) u87 87) u93 93),Z6736,(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,Z2485,Z3675,(R Z5310 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5556 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1208 u32 32),(R Z6826 u47 47),(R Z1208 u32 32),(R Z1208 u32 32)⟩,(R Z2585 u58 58),Z3741⟩,⟨⟨Z251,(R Z5868 u127 127),Z251,Z251⟩,⟨(R Z1763 u106 106),(R Z7164 u47 47),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u117 Z2752 117),(R Z4039 u78 78)⟩,⟨⟨(R u4 Z557 4),Z6242,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z2008,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2008,Z2008⟩,(R u121 Z2945 121),(R (R Z4756 u78 78) u86 86)⟩,⟨⟨(R u65 Z845 65),Z6550,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2239,(R (R (R Z7767 u47 47) u64 64) u128 128),Z2239,Z2239⟩,Z3385,(R (R Z5108 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5585 u93 93) u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1394,(R (R Z6916 u64 64) u128 128),Z1394,Z1394⟩,Z2660,Z3801⟩,⟨⟨(R u4 Z340 4),(R Z6017 u47 47),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u4 Z1825 4),(R (R Z7256 u64 64) u128 128),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2785 117),(R Z4182 u86 86)⟩,⟨⟨(R u45 Z609 45),Z6326,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨Z2053,(R (R Z7530 u64 64) u128 128),Z2053,Z2053⟩,(R u121 Z3028 121),(R (R Z4820 u78 78) u93 93)⟩,⟨⟨(R Z966 u87 87),(R (R Z6650 u64 64) u128 128),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z2291 u106 106),(R (R (R Z7852 u47 47) u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3533,(R Z5175 u86 86)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z5723,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u26 Z1507 26),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u26 Z1507 26),(R u26 Z1507 26)⟩,Z2701,Z3859⟩,⟨⟨(R u68 Z379 68),Z6094,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u68 Z1862 68),Z7345,(R u68 Z1862 68),(R u68 Z1862 68)⟩,Z2859,Z4506⟩,⟨⟨(R u95 (R u79 Z734 79) 95),Z6394,(R u95 (R u79 Z734 79) 95),(R u95 (R u79 Z734 79) 95)⟩,⟨Z2073,(R (R (R Z7631 u47 47) u64 64) u128 128),Z2073,Z2073⟩,(R u121 (R u117 Z3136 117) 121),(R (R Z4858 u78 78) u127 127)⟩,⟨⟨(R u68 Z1002 68),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2432,Z3591,(R (R (R Z5234 u87 87) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5813 u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1644 96),(R (R Z7081 u64 64) u128 128),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u53 Z2728 53),Z3883⟩,⟨⟨(R u42 (R u26 Z459 26) 42),(R (R Z6168 u64 64) u128 128),(R u42 (R u26 Z459 26) 42),(R u42 (R u26 Z459 26) 42)⟩,⟨Z1952,Z7412,Z1952,Z1952⟩,(R Z2910 u128 128),Z4680⟩,⟨⟨(R u79 Z753 79),Z6456,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z2210 u41 41) u47 47),(R (R Z7696 u64 64) u128 128),(R (R Z2210 u41 41) u47 47),(R (R Z2210 u41 41) u47 47)⟩,Z3319,(R Z4894 u78 78)⟩,⟨⟨Z1090,(R Z6744 u46 46),Z1090,Z1090⟩,Z2498,Z3691,(R Z5523 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5568 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R Z6838 u64 64) u128 128),(R (R (R Z1282 u90 90) u91 91) u93 93),(R (R (R Z1282 u90 90) u91 91) u93 93)⟩,Z2608,Z3763⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z5954,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨Z1787,(R (R (R Z7171 u47 47) u64 64) u128 128),Z1787,Z1787⟩,(R u53 Z2756 53),(R (R Z4045 u78 78) u127 127)⟩,⟨⟨(R u4 Z564 4),Z6270,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z2021,Z7501,Z2021,Z2021⟩,Z2999,(R (R Z4763 u78 78) u86 86)⟩,⟨⟨Z864,(R (R Z6565 u64 64) u128 128),Z864,Z864⟩,⟨(R u42 Z2243 42),(R (R Z7802 u64 64) u128 128),(R u42 Z2243 42),(R u42 Z2243 42)⟩,Z3422,(R (R Z5113 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5677,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u26 Z1409 26),(R Z6956 u47 47),(R u26 Z1409 26),(R u26 Z1409 26)⟩,Z2666,Z3823⟩,⟨⟨(R u4 Z347 4),(R (R Z6026 u64 64) u128 128),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u4 Z1833 4),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2808 53),(R Z4230 u87 87)⟩,⟨⟨Z653,(R (R Z6345 u64 64) u128 128),Z653,Z653⟩,⟨Z2059,(R Z7554 u47 47),Z2059,Z2059⟩,Z3072,(R Z4838 u78 78)⟩,⟨⟨Z970,(R Z6662 u47 47),Z970,Z970⟩,(R (R (R (R u45 (R Z2316 u41 41) 45) u46 46) u47 47) u61 61),Z3546,(R (R Z5182 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z5742 u127 127),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u26 Z1517 26),(R Z7050 u47 47),(R u26 Z1517 26),(R u26 Z1517 26)⟩,Z2710,Z3866⟩,⟨⟨(R u65 Z415 65),Z6110,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u53 Z1874 53),(R (R Z7352 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R Z2880 u64 64),(R Z4550 u127 127)⟩,⟨⟨(R u79 Z738 79),Z6410,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z2080,(R (R Z7642 u64 64) u128 128),Z2080,Z2080⟩,(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R Z4874 u78 78)⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,(R (R Z2448 u109 109) u127 127),Z3596,(R Z5266 u87 87)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z5842 u127 127),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u1 Z1663 1),(R Z7104 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2735 53),Z3963⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z6182,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1964,(R Z7431 u47 47),Z1964,Z1964⟩,(R u121 Z2930 121),Z4688⟩,⟨⟨(R Z780 u15 15),(R (R Z6490 u64 64) u128 128),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z2221,(R (R Z7722 u64 64) u128 128),Z2221,Z2221⟩,Z3337,(R Z4899 u78 78)⟩,⟨⟨Z1098,(R (R Z6763 u64 64) u128 128),Z1098,Z1098⟩,(R u57 (R u53 Z2512 53) 57),Z3710,(R Z5529 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5538 u93 93),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1151 u31 31),Z6781,(R Z1151 u31 31),(R Z1151 u31 31)⟩,(R u121 (R u117 Z2544 117) 121),Z3727⟩,⟨⟨(R u65 Z214 65),(R Z5856 u127 127),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1712,(R (R Z7127 u64 64) u128 128),Z1712,Z1712⟩,(R u117 Z2742 117),(R (R Z3994 u78 78) u93 93)⟩,⟨⟨(R u79 Z532 79),(R Z6218 u46 46),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1973,(R (R Z7443 u64 64) u128 128),Z1973,Z1973⟩,(R u121 Z2936 121),Z4714⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z6510,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨Z2230,(R (R (R Z7731 u47 47) u64 64) u128 128),Z2230,Z2230⟩,Z3355,(R (R Z5061 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z5575 u93 93),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R (R u26 (R Z1310 u25 25) 26) u58 58),(R (R Z6873 u64 64) u128 128),(R (R u26 (R Z1310 u25 25) 26) u58 58),(R (R u26 (R Z1310 u25 25) 26) u58 58)⟩,Z2623,Z3782⟩,⟨⟨Z304,Z5970,Z304,Z304⟩,⟨Z1813,Z7191,Z1813,Z1813⟩,(R u53 Z2761 53),(R (R Z4134 u86 86) u93 93)⟩,⟨⟨(R u68 Z581 68),Z6294,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z2028,(R Z7518 u46 46),Z2028,Z2028⟩,(R u57 Z3010 57),(R (R Z4773 u78 78) u87 87)⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z6622,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2274,(R (R Z7832 u64 64) u128 128),Z2274,Z2274⟩,Z3469,(R (R Z5137 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z5704 u127 127),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R (R (R Z1470 u25 25) u31 31) u61 61),(R (R Z6991 u64 64) u128 128),(R (R (R Z1470 u25 25) u31 31) u61 61),(R (R (R Z1470 u25 25) u31 31) u61 61)⟩,Z2677,Z3833⟩,⟨⟨(R u68 Z366 68),Z6054,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u68 Z1848 68),(R (R Z7319 u64 64) u128 128),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2819 53),(R Z4398 u93 93)⟩,⟨⟨Z660,Z6358,Z660,Z660⟩,⟨Z2065,(R Z7585 u47 47),Z2065,Z2065⟩,Z3098,(R Z4850 u78 78)⟩,⟨⟨(R u4 Z982 4),(R Z6674 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2388,Z3566,(R (R Z5192 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z5802,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z7065 u47 47),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,Z2717,Z3876⟩,⟨⟨(R u65 Z427 65),Z6142,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1919 u109 109),(R (R (R Z7394 u46 46) u64 64) u128 128),(R Z1919 u109 109),(R Z1919 u109 109)⟩,Z2895,Z4609⟩,⟨⟨(R u95 (R u79 Z745 79) 95),(R Z6438 u47 47),(R u95 (R u79 Z745 79) 95),(R u95 (R u79 Z745 79) 95)⟩,⟨(R u42 Z2151 42),(R (R Z7672 u64 64) u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R Z3206 u128 128),(R Z4886 u78 78)⟩,⟨⟨(R u53 Z1027 53),Z6732,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2481,Z3651,(R (R Z5302 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5552 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1186,(R Z6803 u47 47),Z1186,Z1186⟩,Z2576,Z3737⟩,⟨⟨Z248,(R Z5865 u127 127),Z248,Z248⟩,⟨(R Z1760 u106 106),(R (R Z7157 u64 64) u128 128),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2748 117),(R Z4032 u78 78)⟩,⟨⟨(R u4 Z551 4),(R (R Z6230 u64 64) u128 128),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1984,(R Z7476 u47 47),Z1984,Z1984⟩,(R u121 Z2941 121),(R Z4730 u127 127)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R (R Z6530 u64 64) u128 128),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2236,(R (R Z7758 u64 64) u128 128),Z2236,Z2236⟩,Z3375,(R (R Z5103 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5582 u93 93),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R u27 (R Z1363 u25 25) 27) u31 31),(R (R Z6883 u64 64) u128 128),(R (R u27 (R Z1363 u25 25) 27) u31 31),(R (R u27 (R Z1363 u25 25) 27) u31 31)⟩,Z2646,Z3789⟩,⟨⟨Z334,Z6002,Z334,Z334⟩,⟨Z1817,(R (R Z7214 u64 64) u128 128),Z1817,Z1817⟩,(R u117 Z2781 117),(R Z4170 u86 86)⟩,⟨⟨(R u68 Z589 68),Z6310,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z2038,Z7523,Z2038,Z2038⟩,(R u57 (R u27 Z3014 27) 57),(R (R Z4814 u78 78) u93 93)⟩,⟨⟨(R u27 Z935 27),Z6634,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z2287,(R (R Z7848 u64 64) u128 128),Z2287,Z2287⟩,Z3527,(R Z5162 u86 86)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z5720,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1500,(R (R Z7026 u64 64) u128 128),Z1500,Z1500⟩,Z2694,Z3840⟩,⟨⟨(R u68 Z373 68),Z6078,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u68 Z1857 68),Z7332,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2833 117),(R (R Z4418 u93 93) u127 127)⟩,⟨⟨Z669,Z6378,Z669,Z669⟩,⟨Z2070,(R (R Z7622 u64 64) u128 128),Z2070,Z2070⟩,Z3102,(R Z4855 u78 78)⟩,⟨⟨(R u4 Z989 4),(R (R Z6686 u64 64) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,(R (R Z2398 u78 78) u109 109),Z3575,(R (R Z5230 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5808,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u96 (R u95 Z1638 95) 96),Z7072,(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,(R u53 Z2724 53),Z3880⟩,⟨⟨Z436,(R Z6158 u47 47),Z436,Z436⟩,⟨(R Z1945 u46 46),Z7401,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R Z2907 u128 128),Z4674⟩,⟨⟨(R u79 Z749 79),(R (R Z6448 u64 64) u128 128),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2189,(R (R (R Z7686 u47 47) u64 64) u128 128),Z2189,Z2189⟩,(R (R (R Z3233 u31 31) u61 61) u64 64),(R Z4890 u78 78)⟩,⟨⟨Z1084,Z6738,Z1084,Z1084⟩,Z2491,Z3677,(R (R Z5311 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5557 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1226 96),(R (R Z6828 u64 64) u128 128),(R u96 Z1226 96),(R u96 Z1226 96)⟩,Z2598,Z3756⟩,⟨⟨Z254,(R Z5870 u127 127),Z254,Z254⟩,⟨(R Z1764 u106 106),(R (R Z7166 u64 64) u128 128),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2753,(R Z4040 u78 78)⟩,⟨⟨(R u4 Z560 4),Z6250,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z2009,(R (R Z7488 u64 64) u128 128),Z2009,Z2009⟩,(R u121 Z2973 121),(R (R Z4757 u78 78) u86 86)⟩,⟨⟨(R u65 Z849 65),(R Z6553 u46 46),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2240,(R (R Z7768 u64 64) u128 128),Z2240,Z2240⟩,Z3386,(R (R Z5109 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5586 u93 93) u127 127),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u27 (R u26 Z1396 26) 27),Z6921,(R u27 (R u26 Z1396 26) 27),(R u27 (R u26 Z1396 26) 27)⟩,Z2661,Z3803⟩,⟨⟨(R u4 Z341 4),(R Z6018 u47 47),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u4 Z1827 4),(R (R Z7282 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2787 117),(R (R Z4186 u86 86) u127 127)⟩,⟨⟨(R u45 Z618 45),Z6330,(R u45 Z618 45),(R u45 Z618 45)⟩,⟨Z2055,(R Z7542 u46 46),Z2055,Z2055⟩,(R u121 Z3039 121),(R (R Z4822 u78 78) u93 93)⟩,⟨⟨(R Z967 u91 91),(R (R Z6652 u64 64) u128 128),(R Z967 u91 91),(R Z967 u91 91)⟩,(R Z2292 u106 106),Z3534,(R Z5176 u86 86)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5724 u127 127),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1508,(R (R Z7036 u64 64) u128 128),Z1508,Z1508⟩,Z2703,Z3860⟩,⟨⟨Z387,(R (R Z6098 u64 64) u128 128),Z387,Z387⟩,⟨(R u68 Z1863 68),Z7346,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2866,(R Z4510 u127 127)⟩,⟨⟨(R u79 Z735 79),(R (R Z6398 u64 64) u128 128),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z2076,(R Z7639 u46 46),Z2076,Z2076⟩,Z3158,(R Z4869 u78 78)⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u79 Z2434 79),Z3593,(R Z5247 u87 87)⟩⟩,⟨⟨⟨(R u1 Z182 1),Z5814,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u96 Z1646 96),(R (R Z7094 u64 64) u128 128),(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u53 Z2729 53),Z3884⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z6170,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1955,Z7418,Z1955,Z1955⟩,(R Z2911 u128 128),Z4682⟩,⟨⟨Z758,Z6470,Z758,Z758⟩,⟨Z2216,(R Z7709 u47 47),Z2216,Z2216⟩,Z3323,(R Z4895 u78 78)⟩,⟨⟨Z1092,(R Z6745 u47 47),Z1092,Z1092⟩,(R Z2503 u128 128),Z3696,(R Z5525 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5569 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u26 Z1299 26),(R Z6844 u46 46),(R u26 Z1299 26),(R u26 Z1299 26)⟩,Z2609,Z3775⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z5957,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨Z1789,(R (R Z7172 u64 64) u128 128),Z1789,Z1789⟩,(R u53 Z2757 53),(R (R Z4046 u78 78) u127 127)⟩,⟨⟨(R u4 Z566 4),Z6274,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z2024,(R Z7508 u46 46),Z2024,Z2024⟩,(R u57 Z3000 57),(R (R Z4764 u78 78) u86 86)⟩,⟨⟨(R u26 Z882 26),(R (R Z6566 u64 64) u128 128),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u42 Z2245 42),Z7806,(R u42 Z2245 42),(R u42 Z2245 42)⟩,Z3424,(R (R (R Z5114 u86 86) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5679 u127 127),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u96 Z1438 96),(R (R Z6958 u64 64) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2667,Z3826⟩,⟨⟨(R u4 Z351 4),(R (R Z6028 u64 64) u128 128),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u4 Z1834 4),(R (R Z7292 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2809 53),(R Z4246 u87 87)⟩,⟨⟨Z654,(R (R Z6346 u64 64) u128 128),Z654,Z654⟩,⟨Z2060,(R (R (R Z7565 u47 47) u64 64) u128 128),Z2060,Z2060⟩,(R (R Z3073 u58 58) u64 64),(R Z4842 u78 78)⟩,⟨⟨(R u4 Z973 4),Z6666,(R u4 Z973 4),(R u4 Z973 4)⟩,(R (R (R (R u45 (R Z2318 u41 41) 45) u46 46) u47 47) u61 61),Z3548,(R Z5184 u86 86)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z5744,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u26 Z1518 26),(R (R Z7052 u64 64) u128 128),(R u26 Z1518 26),(R u26 Z1518 26)⟩,Z2713,Z3868⟩,⟨⟨(R u65 Z418 65),Z6114,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z7358 u46 46),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R Z2881 u64 64),Z4595⟩,⟨⟨(R u95 (R u79 Z739 79) 95),Z6418,(R u95 (R u79 Z739 79) 95),(R u95 (R u79 Z739 79) 95)⟩,⟨Z2081,(R Z7648 u46 46),Z2081,Z2081⟩,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z4875 u78 78) u127 127)⟩,⟨⟨(R u68 Z1012 68),(R (R Z6710 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2454,Z3613,(R Z5282 u87 87)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z5846 u127 127),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u65 Z1689 65),(R (R Z7106 u64 64) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R u53 Z2736 53) u61 61),Z3967⟩,⟨⟨Z493,Z6194,Z493,Z493⟩,⟨Z1965,(R (R Z7433 u64 64) u128 128),Z1965,Z1965⟩,(R u121 Z2931 121),(R Z4690 u127 127)⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R Z6492 u64 64) u128 128),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z2222,(R Z7724 u47 47),Z2222,Z2222⟩,Z3341,(R (R Z4900 u78 78) u127 127)⟩,⟨⟨Z1100,Z6764,Z1100,Z1100⟩,(R u57 (R u53 Z2518 53) 57),Z3712,(R Z5530 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5539 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1155 u31 31),Z6783,(R Z1155 u31 31),(R Z1155 u31 31)⟩,(R u121 (R u117 Z2550 117) 121),Z3729⟩,⟨⟨(R u65 Z218 65),(R Z5859 u127 127),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u42 Z1729 42),(R (R Z7136 u64 64) u128 128),(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u117 Z2743 117),(R Z4008 u78 78)⟩,⟨⟨(R Z543 u91 91),(R Z6222 u47 47),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1974,(R (R Z7452 u64 64) u128 128),Z1974,Z1974⟩,(R u121 Z2937 121),(R Z4718 u127 127)⟩,⟨⟨(R u79 Z791 79),Z6514,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2232,Z7746,Z2232,Z2232⟩,Z3357,(R (R Z5064 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5576 u93 93) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R u26 (R Z1311 u25 25) 26) u58 58),(R (R Z6877 u64 64) u128 128),(R (R u26 (R Z1311 u25 25) 26) u58 58),(R (R u26 (R Z1311 u25 25) 26) u58 58)⟩,Z2635,Z3783⟩,⟨⟨(R u79 Z316 79),Z5974,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1814,Z7197,Z1814,Z1814⟩,(R u53 Z2762 53),(R Z4142 u86 86)⟩,⟨⟨(R u68 Z583 68),Z6298,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z2030,(R Z7519 u47 47),Z2030,Z2030⟩,(R u57 Z3011 57),(R (R Z4779 u78 78) u87 87)⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R (R Z6626 u64 64) u128 128),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z2275,(R (R (R Z7839 u46 46) u64 64) u128 128),Z2275,Z2275⟩,Z3470,(R Z5146 u86 86)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5706 u127 127),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R (R Z1471 u31 31) u61 61),(R (R Z7000 u64 64) u128 128),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,Z2690,Z3835⟩,⟨⟨(R u68 Z367 68),Z6058,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u68 Z1851 68),Z7321,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2820 53),(R Z4400 u93 93)⟩,⟨⟨Z663,Z6362,Z663,Z663⟩,⟨Z2066,Z7586,Z2066,Z2066⟩,(R Z3099 u128 128),(R Z4852 u78 78)⟩,⟨⟨(R u4 Z984 4),(R Z6678 u47 47),(R u4 Z984 4),(R u4 Z984 4)⟩,(R (R Z2395 u106 106) u109 109),Z3568,(R (R Z5223 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5803,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R (R Z7067 u64 64) u128 128),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,Z2718,Z3877⟩,⟨⟨(R u65 Z428 65),Z6146,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1924,(R (R (R Z7396 u47 47) u64 64) u128 128),Z1924,Z1924⟩,Z2901,Z4611⟩,⟨⟨(R u79 Z746 79),(R Z6440 u47 47),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58),(R Z7675 u47 47),(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2157 u41 41) 42) u46 46) u58 58)⟩,(R Z3207 u128 128),(R Z4887 u78 78)⟩,⟨⟨(R u53 Z1032 53),Z6733,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2482,Z3671,(R (R Z5306 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5553 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1203 u32 32),(R (R Z6805 u64 64) u128 128),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R Z2581 u58 58),Z3738⟩,⟨⟨Z249,Z5866,Z249,Z249⟩,⟨Z1761,(R Z7160 u47 47),Z1761,Z1761⟩,(R u117 Z2749 117),(R Z4036 u78 78)⟩,⟨⟨(R u4 Z554 4),(R (R Z6232 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1998 u47 47),(R (R Z7478 u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 Z2942 121),(R (R (R Z4751 u78 78) u86 86) u87 87)⟩,⟨⟨(R u65 Z840 65),(R (R Z6532 u64 64) u128 128),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2237,(R (R Z7762 u64 64) u128 128),Z2237,Z2237⟩,Z3382,(R (R Z5104 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5583 u93 93) u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R u27 (R Z1364 u25 25) 27) u31 31),(R (R Z6900 u64 64) u128 128),(R (R u27 (R Z1364 u25 25) 27) u31 31),(R (R u27 (R Z1364 u25 25) 27) u31 31)⟩,Z2649,Z3795⟩,⟨⟨(R u4 Z335 4),Z6006,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1818,(R (R Z7237 u64 64) u128 128),Z1818,Z1818⟩,(R u117 Z2782 117),(R Z4174 u86 86)⟩,⟨⟨(R u68 Z590 68),Z6318,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z2044,(R Z7527 u46 46),Z2044,Z2044⟩,(R u57 (R u27 Z3015 27) 57),(R (R Z4817 u78 78) u93 93)⟩,⟨⟨Z947,(R Z6642 u47 47),Z947,Z947⟩,⟨(R Z2289 u106 106),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3530,(R Z5163 u86 86)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5721,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u26 Z1505 26),(R (R Z7030 u64 64) u128 128),(R u26 Z1505 26),(R u26 Z1505 26)⟩,Z2697,Z3854⟩,⟨⟨(R u68 Z377 68),Z6082,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u68 Z1859 68),(R Z7340 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2835 117),(R (R Z4419 u93 93) u127 127)⟩,⟨⟨(R u79 Z732 79),Z6382,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z2071,(R (R Z7626 u64 64) u128 128),Z2071,Z2071⟩,(R Z3103 u128 128),(R Z4856 u78 78)⟩,⟨⟨(R u4 Z990 4),(R (R Z6688 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,(R (R (R Z2399 u78 78) u106 106) u109 109),Z3577,(R (R Z5231 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5810 u127 127),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z7076,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,(R u53 Z2725 53),Z3881⟩,⟨⟨Z440,Z6162,Z440,Z440⟩,⟨(R Z1948 u46 46),(R Z7408 u47 47),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2908,Z4676⟩,⟨⟨(R u95 (R u79 Z750 79) 95),Z6450,(R u95 (R u79 Z750 79) 95),(R u95 (R u79 Z750 79) 95)⟩,⟨Z2198,(R (R Z7687 u64 64) u128 128),Z2198,Z2198⟩,(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R Z4891 u78 78)⟩,⟨⟨Z1087,Z6740,Z1087,Z1087⟩,Z2493,Z3684,(R (R Z5312 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5558 u93 93) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 Z1228 96),(R Z6835 u46 46),(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2606,Z3758⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z5871 u127 127),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨Z1765,(R (R (R Z7169 u46 46) u64 64) u128 128),Z1765,Z1765⟩,(R u53 Z2754 53),(R Z4042 u78 78)⟩,⟨⟨(R u4 Z561 4),Z6254,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z2010,(R Z7498 u47 47),Z2010,Z2010⟩,(R u121 Z2974 121),(R (R Z4759 u78 78) u86 86)⟩,⟨⟨(R u65 Z851 65),(R Z6554 u46 46),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2241,Z7797,Z2241,Z2241⟩,Z3388,(R (R Z5111 u86 86) u93 93)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5654,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u27 (R u26 Z1397 26) 27),Z6934,(R u27 (R u26 Z1397 26) 27),(R u27 (R u26 Z1397 26) 27)⟩,Z2663,Z3806⟩,⟨⟨(R u4 Z345 4),Z6022,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u4 Z1828 4),(R (R Z7286 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2806,(R (R Z4187 u86 86) u127 127)⟩,⟨⟨(R u45 Z619 45),(R Z6334 u46 46),(R u45 Z619 45),(R u45 Z619 45)⟩,⟨Z2056,(R (R Z7545 u64 64) u128 128),Z2056,Z2056⟩,Z3052,(R (R Z4824 u78 78) u93 93)⟩,⟨⟨(R (R Z968 u87 87) u91 91),Z6654,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,Z2293,Z3538,(R (R Z5177 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z5740,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1509,Z7038,Z1509,Z1509⟩,Z2704,Z3861⟩,⟨⟨(R u1 Z389 1),(R (R Z6100 u64 64) u128 128),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u68 Z1864 68),(R Z7349 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2871,Z4520⟩,⟨⟨(R u79 Z736 79),(R (R Z6400 u64 64) u128 128),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z2077,(R Z7640 u47 47),Z2077,Z2077⟩,(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R Z4872 u78 78)⟩,⟨⟨(R u68 Z1006 68),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u79 Z2436 79),Z3594,(R Z5259 u87 87)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z5815 u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1649 96),Z7096,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u53 Z2731 53),Z3885⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z6174,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨Z1961,(R Z7419 u46 46),Z1961,Z1961⟩,(R u57 Z2920 57),Z4683⟩,⟨⟨Z771,(R Z6478 u46 46),Z771,Z771⟩,⟨Z2219,(R Z7715 u47 47),Z2219,Z2219⟩,Z3331,(R (R Z4897 u78 78) u127 127)⟩,⟨⟨Z1093,(R (R Z6747 u64 64) u128 128),Z1093,Z1093⟩,(R Z2504 u128 128),Z3707,(R Z5526 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5570 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u26 Z1300 26),(R (R Z6847 u64 64) u128 128),(R u26 Z1300 26),(R u26 Z1300 26)⟩,Z2610,Z3776⟩,⟨⟨Z281,Z5958,Z281,Z281⟩,⟨Z1790,Z7173,Z1790,Z1790⟩,(R u53 Z2758 53),(R (R Z4047 u78 78) u127 127)⟩,⟨⟨(R u68 Z574 68),(R Z6282 u47 47),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z2025,(R Z7509 u47 47),Z2025,Z2025⟩,(R u57 Z3001 57),(R (R Z4765 u78 78) u86 86)⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z6568 u64 64) u128 128),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u42 Z2254 42),(R (R Z7817 u64 64) u128 128),(R u42 Z2254 42),(R u42 Z2254 42)⟩,Z3425,(R Z5129 u86 86)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z5696,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u96 Z1439 96),(R (R Z6970 u64 64) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2668,Z3827⟩,⟨⟨(R u4 Z352 4),Z6030,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u4 Z1836 4),Z7297,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2810 53),(R (R Z4250 u87 87) u127 127)⟩,⟨⟨Z655,(R (R Z6348 u64 64) u128 128),Z655,Z655⟩,⟨Z2061,Z7567,Z2061,Z2061⟩,(R (R Z3074 u58 58) u64 64),(R Z4845 u78 78)⟩,⟨⟨(R u4 Z976 4),(R (R Z6670 u64 64) u128 128),(R u4 Z976 4),(R u4 Z976 4)⟩,(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),Z3550,(R (R Z5186 u86 86) u127 127)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5749 u127 127),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u26 Z1519 26),Z7053,(R u26 Z1519 26),(R u26 Z1519 26)⟩,Z2714,Z3873⟩,⟨⟨(R u65 Z421 65),Z6126,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u53 (R u45 Z1885 45) 53),(R (R Z7361 u64 64) u128 128),(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R Z2883 u64 64),Z4599⟩,⟨⟨(R u79 Z740 79),Z6422,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z2082,(R (R Z7651 u64 64) u128 128),Z2082,Z2082⟩,(R (R (R Z3183 u46 46) u58 58) u61 61),(R Z4883 u78 78)⟩,⟨⟨(R u68 Z1013 68),Z6716,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2472,Z3620,(R Z5283 u87 87)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5849 u127 127),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u65 Z1692 65),Z7116,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u117 Z2737 117),(R (R Z3978 u78 78) u86 86)⟩,⟨⟨(R Z515 u15 15),Z6206,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1968,Z7434,Z1968,Z1968⟩,(R u121 Z2932 121),(R Z4692 u127 127)⟩,⟨⟨(R (R Z782 u15 15) u32 32),Z6494,(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z2223,(R (R Z7726 u64 64) u128 128),Z2223,Z2223⟩,Z3351,(R Z4901 u78 78)⟩,⟨⟨Z1101,Z6769,Z1101,Z1101⟩,(R u57 (R u53 Z2524 53) 57),Z3713,(R (R Z5531 u93 93) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17610 ok17610)
