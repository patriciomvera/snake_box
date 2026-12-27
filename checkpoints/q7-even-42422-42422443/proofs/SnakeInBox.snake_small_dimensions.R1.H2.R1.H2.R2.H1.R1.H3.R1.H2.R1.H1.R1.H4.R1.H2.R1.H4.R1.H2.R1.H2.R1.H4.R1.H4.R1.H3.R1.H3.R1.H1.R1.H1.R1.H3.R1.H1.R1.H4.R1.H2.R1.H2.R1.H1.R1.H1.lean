import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s31466 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126450682527749) (lf 103366442385444) (lf 90117)) (node (lf 1026913085091496068) (lf 7895990176750040891422) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1062970472097464460) (lf 9298194954321929224270) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16980549813) (lf 972880883000999948) (lf 16980549813) (lf 16980549813))) (node (node (lf 1812062219) (lf 1144009971790233646) (lf 118759604600920) (lf 1812062219)) (node (lf 97318524477583) (lf 963872580610506796) (lf 97318524477583) (lf 97318524477583)) (node (lf 1777753) (lf 1022405086275698708) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 140749837549582) (lf 3293449) (lf 3293449))) (node (node (lf 12013707411) (lf 1144031962157006934) (lf 12013707411) (lf 12013707411)) (node (lf 101716906541208) (lf 8486430111093989425198) (lf 101716906541208) (lf 101716906541208)) (node (lf 13208364209916567371846) (lf 124807321796646) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3391803) (lf 104463537520660) (lf 3391803) (lf 3391803))) (node (node (lf 86871821664394) (lf 918833285130780700) (lf 86871821664394) (lf 86871821664394)) (node (lf 1630279) (lf 9298086856935755857978) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 15235514448) (lf 1957999) (lf 1957999)) (node (lf 3506533) (lf 855780696558796826) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597579) (lf 963857187447488519) (lf 103366442483760) (lf 1597579)) (node (lf 1384489) (lf 9297996769550045495326) (lf 1384489) (lf 1384489)) (node (lf 44535523155985) (lf 1026938369496268886) (lf 44535523155985) (lf 44535523155985)) (node (lf 2089211) (lf 140746884366348) (lf 2089211) (lf 2089211))) (node (node (lf 42334217707533) (lf 102263507550266) (lf 140751985410136) (lf 42334217707533)) (node (lf 3288702993) (lf 1026933971449659436) (lf 3288702993) (lf 3288702993)) (node (lf 104576584825607806998102042) (lf 1022408384944848918) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3211543) (lf 120955809284110) (lf 3211543) (lf 3211543))) (node (node (lf 83418980732527781374738436) (lf 1135033558861054054) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150620029098) (lf 1135002771931217966) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047258185) (lf 15235252408) (lf 7047258185) (lf 7047258185)) (node (lf 3260741) (lf 990876590483390486) (lf 3260741) (lf 3260741))) (node (node (lf 52229017165851) (lf 1135009369000722460) (lf 52229017165851) (lf 52229017165851)) (node (lf 8486466154191170060422) (lf 1144016568389943354) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040714415) (lf 6493893502061884063756) (lf 16040714415) (lf 16040714415)) (node (lf 3359091) (lf 104463940173850) (lf 3359091) (lf 3359091)))) (node (node (node (lf 319495) (lf 8926167084) (lf 140749300170800) (lf 319495)) (node (lf 15637881001) (lf 86867459080222) (lf 15637881001) (lf 15637881001)) (node (lf 48933972369477) (lf 9372081021903331885156) (lf 48933972369477) (lf 48933972369477)) (node (lf 9335178535360133824700) (lf 675618015739559950) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 113810124955787) (lf 1144026463994478599) (lf 891820484667686980) (lf 113810124955787)) (node (lf 12550824083) (lf 138546787336236) (lf 12550824083) (lf 12550824083)) (node (lf 14832836769) (lf 1022425977399590938) (lf 14832836769) (lf 14832836769)) (node (lf 3178785) (lf 6493974571253223391252) (lf 3178785) (lf 3178785))) (node (node (lf 963857191877664902) (lf 927828389891653660) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 139650796044446) (lf 927840484922605620) (lf 139650796044446) (lf 139650796044446)) (node (lf 909355) (lf 124807724630084) (lf 909355) (lf 909355)) (node (lf 3244369) (lf 104465953898518) (lf 3244369) (lf 3244369))) (node (node (lf 105014032031895) (lf 117653516222492) (lf 105014032031895) (lf 105014032031895)) (node (lf 14564270277) (lf 1135019264605585484) (lf 14564270277) (lf 14564270277)) (node (lf 811091) (lf 828747003226963980) (lf 811091) (lf 811091)) (node (lf 3375485) (lf 792721501656055840) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1646727) (lf 837765192095219719) (lf 12752191568) (lf 1646727)) (node (lf 24741897609229) (lf 9372080983420424912926) (lf 24741897609229) (lf 24741897609229)) (node (lf 12617996333166656897094) (lf 124803965763596) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 2105599) (lf 990879888481452046) (lf 2105599) (lf 2105599))) (node (node (lf 5436088337) (lf 126450682986501) (lf 14764720208) (lf 5436088337)) (node (lf 134702859460773) (lf 837765194242801710) (lf 134702859460773) (lf 134702859460773)) (node (lf 1859747) (lf 1022425977802244128) (lf 1859747) (lf 1859747)) (node (lf 3457327) (lf 103366442254356) (lf 3457327) (lf 3457327))) (node (node (lf 12416458905) (lf 125351036813340) (lf 12416458905) (lf 12416458905)) (node (lf 1613893) (lf 9371972909123995729972) (lf 1613893) (lf 1613893)) (node (lf 2056363) (lf 15235514558) (lf 2056363) (lf 2056363)) (node (lf 3277145) (lf 140747555340310) (lf 3277145) (lf 3277145))) (node (node (lf 2885984291) (lf 1144039658134208540) (lf 2885984291) (lf 2885984291)) (node (lf 44535388921869) (lf 113255738146894) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859795) (lf 7231862344203410636812) (lf 1859795) (lf 1859795)) (node (lf 86870478536732) (lf 104464342712352) (lf 86870478536732) (lf 86870478536732))))) (node (node (node (node (lf 548875) (lf 138546786828295) (lf 140750106165284) (lf 548875)) (node (lf 1368103) (lf 9297942726354516951070) (lf 1368103) (lf 1368103)) (node (lf 44535523106831) (lf 1035945568885194836) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577781975) (lf 891817189219811340) (lf 16577781975) (lf 16577781975))) (node (node (lf 13624254603) (lf 98964972666932) (lf 17181671608) (lf 13624254603)) (node (lf 105015105872015) (lf 1135009369000722476) (lf 105015105872015) (lf 105015105872015)) (node (lf 5973385289) (lf 1022424877485293588) (lf 5973385289) (lf 5973385289)) (node (lf 3260685) (lf 140750105985038) (lf 3260685) (lf 3260685))) (node (node (lf 14161207443) (lf 138547525812314) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 95663552102446) (lf 32439015923739) (lf 32439015923739)) (node (lf 135805324288199) (lf 1044959919260631078) (lf 135805324288199) (lf 135805324288199)) (node (lf 3350935) (lf 1153030366190682132) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236565) (lf 98962086723612) (lf 18143888236565) (lf 18143888236565)) (node (lf 98531217785703672605851654) (lf 1026922976333430842) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735119) (lf 120960775381080) (lf 8523735119) (lf 8523735119)) (node (lf 3424615) (lf 101165405175834) (lf 3424615) (lf 3424615)))) (node (node (node (lf 7158066364012550996100) (lf 1035914784774340638) (lf 101166881685552) (lf 7158066364012550996100)) (node (lf 3288670245) (lf 7896125284738862252062) (lf 3288670245) (lf 3288670245)) (node (lf 1513254010252525584) (lf 9298185951520720978006) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1711436586065756268) (lf 828743704826249230) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 79174300680324) (lf 1026922978548154426) (lf 140753059151976) (lf 79174300680324)) (node (lf 97318457376912) (lf 6040485932) (lf 97318457376912) (lf 97318457376912)) (node (lf 69825364451415) (lf 1022425977131155478) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 5903633724897170210836) (lf 3162395) (lf 3162395))) (node (node (lf 810731505810817156) (lf 1144040758115811430) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227823600260169882) (lf 9371972905825460846638) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 128108608659625) (lf 124807858815046) (lf 128108608659625) (lf 128108608659625)) (node (lf 3227975) (lf 6493974572352735019030) (lf 3227975) (lf 3227975))) (node (node (lf 17044242358287) (lf 112156226453532) (lf 17044242358287) (lf 17044242358287)) (node (lf 5436416071) (lf 9298194943326812946490) (lf 5436416071) (lf 5436416071)) (node (lf 15906709681) (lf 5903624713299868942348) (lf 15906709681) (lf 15906709681)) (node (lf 3506547) (lf 120956614590490) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1368199) (lf 125351036813317) (lf 140749300285488) (lf 1368199)) (node (lf 3959791659) (lf 1144001175227105310) (lf 3959791659) (lf 3959791659)) (node (lf 64327403610133) (lf 1022405085738827788) (lf 64327403610133) (lf 64327403610133)) (node (lf 210015244730462) (lf 846761401870663694) (lf 210015244730462) (lf 210015244730462))) (node (node (lf 7600842263877932630150) (lf 963883575726948357) (lf 1044942872669454404) (lf 7600842263877932630150)) (node (lf 1387172460461703188) (lf 1144039658134208556) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14765719712) (lf 138003474497562) (lf 14765719712) (lf 14765719712)) (node (lf 3326241) (lf 7969714097152671875092) (lf 3326241) (lf 3326241))) (node (node (lf 2214797335) (lf 1026907583170199580) (lf 2214797335) (lf 2214797335)) (node (lf 2621472) (lf 9298086853637220974644) (lf 2621472) (lf 2621472)) (node (lf 614443) (lf 14765490275) (lf 614443) (lf 614443)) (node (lf 3391829) (lf 101165136855062) (lf 3391829) (lf 3391829))) (node (node (lf 855771900802187414) (lf 138546787287068) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5302231115) (lf 9298122895628379537484) (lf 5302231115) (lf 5302231115)) (node (lf 2023669) (lf 990876589812301836) (lf 2023669) (lf 2023669)) (node (lf 3473789) (lf 101165807829024) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1646725) (lf 963865983540641797) (lf 17181425848) (lf 1646725)) (node (lf 11068532859376786292748) (lf 95663551791148) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 119311441748119) (lf 1022401787338113038) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227907) (lf 828753600431046670) (lf 3227907) (lf 3227907))) (node (node (lf 11879456911) (lf 139646903238740) (lf 140751984640088) (lf 11879456911)) (node (lf 9002857885867424759956) (lf 9371783754641110941742) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 107598678076773038304280612) (lf 138003474546720) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309873) (lf 972878684514615316) (lf 3309873) (lf 3309873))) (node (node (lf 32437673631771) (lf 810743593928343580) (lf 32437673631771) (lf 32437673631771)) (node (lf 55531042086981) (lf 918836584202731578) (lf 55531042086981) (lf 55531042086981)) (node (lf 8389501029) (lf 1022435875822960708) (lf 8389501029) (lf 8389501029)) (node (lf 3440987) (lf 6051252716781923729434) (lf 3440987) (lf 3440987))) (node (node (lf 12013854883) (lf 810734797835304990) (lf 12013854883) (lf 12013854883)) (node (lf 12249124497688531386380) (lf 1144027563506171982) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007157) (lf 792710505600253964) (lf 2007157) (lf 2007157)) (node (lf 95666571690012) (lf 1153029267484344352) (lf 95666571690012) (lf 95666571690012))))) (node (node (node (node (lf 1335429) (lf 86870478651422) (lf 120958628446246) (lf 1335429)) (node (lf 88859811084653856798556166) (lf 9371756724247253647390) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100949364644899552838074382) (lf 126450683035732) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 25233883224) (lf 140750240186380) (lf 25233883224) (lf 25233883224))) (node (node (lf 11476885643) (lf 1035926877187244037) (lf 118760008024152) (lf 11476885643)) (node (lf 8781505959783715651726) (lf 963882476215304236) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14564384921) (lf 120956211978260) (lf 14564384921) (lf 14564384921)) (node (lf 3260687) (lf 882783597659455502) (lf 3260687) (lf 3260687))) (node (node (lf 1220629) (lf 139647037456474) (lf 1220629) (lf 1220629)) (node (lf 11585104749883086422042) (lf 1144009971320127534) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9076870068535266394278) (lf 1022424879364341808) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473729) (lf 140752253517844) (lf 3473729) (lf 3473729))) (node (node (lf 10477894764999764770828) (lf 1144013269854748700) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 127007486189767) (lf 963872580879171642) (lf 127007486189767) (lf 127007486189767)) (node (lf 2089199) (lf 140751984681048) (lf 2089199) (lf 2089199)) (node (lf 3309929) (lf 104466222366746) (lf 3309929) (lf 3309929)))) (node (node (node (lf 303109) (lf 95666437472300) (lf 140750106263600) (lf 303109)) (node (lf 11879653543) (lf 927828390294700062) (lf 11879653543) (lf 11879653543)) (node (lf 5839167571) (lf 9372081014206750490710) (lf 5839167571) (lf 5839167571)) (node (lf 208915598835820) (lf 5682272792713718054926) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 1171471) (lf 1135009369739460666) (lf 14765506640) (lf 1171471)) (node (lf 3557187603) (lf 139646433132588) (lf 3557187603) (lf 3557187603)) (node (lf 69825364451359) (lf 124804636852246) (lf 69825364451359) (lf 69825364451359)) (node (lf 3375389) (lf 5903651739295679725588) (lf 3375389) (lf 3375389))) (node (node (lf 5838725143) (lf 1144052852743716988) (lf 5838725143) (lf 5838725143)) (node (lf 16912982202) (lf 7600896326860307644468) (lf 16912982202) (lf 16912982202)) (node (lf 15638241449) (lf 15235514552) (lf 15638241449) (lf 15638241449)) (node (lf 3440973) (lf 7231844335302459260950) (lf 3440973) (lf 3440973))) (node (node (lf 10551960966121102983190) (lf 1144026463994478620) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 5973286981) (lf 7896134317226884448332) (lf 5973286981) (lf 5973286981)) (node (lf 1153052362330144944) (lf 855765302456254476) (lf 1153052362330144944) (lf 1153052362330144944)) (node (lf 3408249) (lf 6493992592248802672672) (lf 3408249) (lf 3408249)))) (node (node (node (lf 335897) (lf 126452763508780) (lf 108864269123654) (lf 335897)) (node (lf 3959775243) (lf 9371909846634584522782) (lf 3959775243) (lf 3959775243)) (node (lf 1761367) (lf 103363489062924) (lf 1761367) (lf 1761367)) (node (lf 140204310388927) (lf 693632414249074702) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1140973581) (lf 113255738097671) (lf 120959567265862) (lf 1140973581)) (node (lf 101716973740181) (lf 7527082325669036064814) (lf 101716973740181) (lf 101716973740181)) (node (lf 140752254075040) (lf 1022413883174158368) (lf 140752254075040) (lf 140752254075040)) (node (lf 3162407) (lf 7231862348601457147924) (lf 3162407) (lf 3162407))) (node (node (lf 5972959257) (lf 95660598984732) (lf 5972959257) (lf 5972959257)) (node (lf 1597507) (lf 1026919677798547508) (lf 1597507) (lf 1597507)) (node (lf 1941707) (lf 127555966140515) (lf 1941707) (lf 1941707)) (node (lf 3539285) (lf 140750106050582) (lf 3539285) (lf 3539285))) (node (node (lf 1318945) (lf 1135024762163740700) (lf 1318945) (lf 1318945)) (node (lf 6107521035) (lf 1144026463994593356) (lf 6107521035) (lf 6107521035)) (node (lf 2007219) (lf 828750301761896460) (lf 2007219) (lf 2007219)) (node (lf 3383707) (lf 140749837697056) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1384601) (lf 95666437832750) (lf 972886383511928902) (lf 1384601)) (node (lf 26941189316623) (lf 918833285130780716) (lf 26941189316623) (lf 26941189316623)) (node (lf 118211661586583) (lf 138001461133326) (lf 118211661586583) (lf 118211661586583)) (node (lf 3449251) (lf 990888684574605326) (lf 3449251) (lf 3449251))) (node (node (lf 792721505079378060) (lf 1026938371710943318) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 20804157478) (lf 918829987535618094) (lf 20804157478) (lf 20804157478)) (node (lf 128108474179749) (lf 124806919127076) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473717) (lf 104466222317588) (lf 3473717) (lf 3473717))) (node (node (lf 32437539397643) (lf 95663149137948) (lf 32437539397643) (lf 32437539397643)) (node (lf 97926681115943860034904068) (lf 8486421110491804434490) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 8389500973) (lf 140752723673156) (lf 8389500973) (lf 8389500973)) (node (lf 3244383) (lf 855771900465643546) (lf 3244383) (lf 3244383))) (node (node (lf 55528357437477) (lf 963857187447603230) (lf 55528357437477) (lf 55528357437477)) (node (lf 121509793849485) (lf 9298122896727891165262) (lf 121509793849485) (lf 121509793849485)) (node (lf 958517) (lf 104465953816588) (lf 958517) (lf 958517)) (node (lf 102263641554972) (lf 972865486348484640) (lf 102263641554972) (lf 102263641554972))))) (node (node (node (node (lf 1335431) (lf 918821194462494750) (lf 120958896881702) (lf 1335431)) (node (lf 8486285992611741450374) (lf 7896044219945569435678) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071970524325265550) (lf 1144039658134208596) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1040507) (lf 140746884251660) (lf 1040507) (lf 1040507))) (node (node (lf 15944059559947) (lf 1144013270325116980) (lf 140750643232836) (lf 15944059559947)) (node (lf 3288719405) (lf 1144026463994478636) (lf 3288719405) (lf 3288719405)) (node (lf 12765696389844703002698) (lf 140747421278228) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227925) (lf 1153030365788028942) (lf 3227925) (lf 3227925))) (node (node (lf 29139004497941) (lf 1144039658604183652) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916399583387) (lf 9298122879135705120814) (lf 103916399583387) (lf 103916399583387)) (node (lf 7047274597) (lf 140749300326448) (lf 7047274597) (lf 7047274597)) (node (lf 3457347) (lf 846761402407534614) (lf 3457347) (lf 3457347))) (node (node (lf 1279039888305586188) (lf 963872580610506780) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 127008023044291) (lf 9371909862027747311674) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040911055) (lf 17181728988) (lf 16040911055) (lf 16040911055)) (node (lf 3457387) (lf 103364428546074) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1351813) (lf 102258474057735) (lf 140750240481328) (lf 1351813)) (node (lf 12416524453) (lf 8486430102297896402974) (lf 12416524453) (lf 12416524453)) (node (lf 6107619411) (lf 1135033558256894042) (lf 6107619411) (lf 6107619411)) (node (lf 139104127525053) (lf 846759202847375374) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 81605370723245044590043142) (lf 1026932874152804428) (lf 14765506654) (lf 81605370723245044590043142)) (node (lf 12550840499) (lf 1135024762163740716) (lf 12550840499) (lf 12550840499)) (node (lf 69825364353055) (lf 103364428587034) (lf 69825364353055) (lf 69825364353055)) (node (lf 3490077) (lf 7969687075554907602964) (lf 3490077) (lf 3490077))) (node (node (lf 118208171532435) (lf 783713199668314140) (lf 118208171532435) (lf 118208171532435)) (node (lf 140200551866527) (lf 918833285667848244) (lf 140200551866527) (lf 140200551866527)) (node (lf 893003) (lf 17181728952) (lf 893003) (lf 893003)) (node (lf 3457359) (lf 1153009475603660822) (lf 3457359) (lf 3457359))) (node (node (lf 88521357582479) (lf 1026933971449659420) (lf 88521357582479) (lf 88521357582479)) (node (lf 7047159881) (lf 963882476215369804) (lf 7047159881) (lf 7047159881)) (node (lf 140753327947952) (lf 1153002877862707212) (lf 140753327947952) (lf 140753327947952)) (node (lf 3506553) (lf 846773497706709024) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1106053) (lf 139646903238700) (lf 12617973854) (lf 1106053)) (node (lf 11745452171) (lf 8486529181489698734110) (lf 11745452171) (lf 11745452171)) (node (lf 52232775720983) (lf 124803965648908) (lf 52232775720983) (lf 52232775720983)) (node (lf 1153061709118554302) (lf 855771899660337166) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 2214731789) (lf 1144027563506122759) (lf 140752253927494) (lf 2214731789)) (node (lf 134702859493557) (lf 7527109347266800336942) (lf 134702859493557) (lf 134702859493557)) (node (lf 811043) (lf 124807187529760) (lf 811043) (lf 811043)) (node (lf 3440941) (lf 846773496901402644) (lf 3440941) (lf 3440941))) (node (node (lf 14563877015) (lf 113254932512796) (lf 14563877015) (lf 14563877015)) (node (lf 13624713411) (lf 9371909858729212428340) (lf 13624713411) (lf 13624713411)) (node (lf 1958059) (lf 17181925564) (lf 1958059) (lf 1958059)) (node (lf 3490135) (lf 990899680227917846) (lf 3490135) (lf 3490135))) (node (node (lf 10625473221738958618640) (lf 138546787336220) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 13893198019) (lf 9298194953222417596492) (lf 13893198019) (lf 13893198019)) (node (lf 2023603) (lf 7969714092754625363980) (lf 2023603) (lf 2023603)) (node (lf 3506559) (lf 120958896832544) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1138699) (lf 1135002771930857477) (lf 14765457488) (lf 1138699)) (node (lf 11142328842320922066958) (lf 1144013269854748716) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1108004270019068054) (lf 124809334865934) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3178761) (lf 891813890819145742) (lf 3178761) (lf 3178761))) (node (node (lf 1812127763) (lf 1135024762163740677) (lf 1812127763) (lf 1812127763)) (node (lf 170427658059798) (lf 927837186387722286) (lf 170427658059798) (lf 170427658059798)) (node (lf 9003056068993060733092) (lf 1022413883576811558) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3424567) (lf 140750106034196) (lf 3424567) (lf 3424567))) (node (node (lf 85232590831888008332066826) (lf 1035923578652311580) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8412634141899923931268) (lf 7896134307331279798330) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1941709) (lf 124807858077766) (lf 1941709) (lf 1941709)) (node (lf 3375461) (lf 720660609083113498) (lf 3375461) (lf 3375461))) (node (node (lf 88255274414891845003001860) (lf 1144001175226777630) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306960629901) (lf 1144027563506221134) (lf 130306960629901) (lf 130306960629901)) (node (lf 7852564565) (lf 120958628233228) (lf 7852564565) (lf 7852564565)) (node (lf 8926216220) (lf 140752253616160) (lf 8926216220) (lf 8926216220)))))) (node (node (node (node (node (lf 548871) (lf 126452897726492) (lf 120958628429860) (lf 548871)) (node (lf 8412526037914533249156) (lf 783713202621235230) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1062970472097415308) (lf 9371981930616901648462) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16443547829) (lf 120958896668684) (lf 16443547829) (lf 16443547829))) (node (node (lf 9597722763) (lf 1144009971924451374) (lf 140751985377368) (lf 9597722763)) (node (lf 105015240155279) (lf 102260621656108) (lf 105015240155279) (lf 105015240155279)) (node (lf 5973401685) (lf 101165002678292) (lf 5973401685) (lf 5973401685)) (node (lf 3326217) (lf 104466222268430) (lf 3326217) (lf 3326217))) (node (node (lf 14161191059) (lf 126450683035653) (lf 14161191059) (lf 14161191059)) (node (lf 12416516248) (lf 9298086850338686091310) (lf 12416516248) (lf 12416516248)) (node (lf 13208364209916567371814) (lf 1022424878693253158) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3440955) (lf 140750240251924) (lf 3440955) (lf 3440955))) (node (node (lf 102265185853586) (lf 927840484519739420) (lf 102265185853586) (lf 102265185853586)) (node (lf 56630151028807) (lf 9371873833230728282170) (lf 56630151028807) (lf 56630151028807)) (node (lf 8523735143) (lf 15234482256) (lf 8523735143) (lf 8523735143)) (node (lf 3539301) (lf 990888685379911706) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335443) (lf 963857190736281630) (lf 104465954111536) (lf 1335443)) (node (lf 2751782949) (lf 9371783745845017919518) (lf 2751782949) (lf 2751782949)) (node (lf 1513254010252525640) (lf 1035945568885227606) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 2056379) (lf 5534689832924518449166) (lf 2056379) (lf 2056379))) (node (node (lf 42334217805837) (lf 102263641767994) (lf 14765490270) (lf 42334217805837)) (node (lf 11215841098488869093392) (lf 1135020364117164076) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16980353229) (lf 103364160151574) (lf 16980353229) (lf 16980353229)) (node (lf 3227927) (lf 140752253468686) (lf 3227927) (lf 3227927))) (node (node (lf 83418980840614172431630340) (lf 1135033558256893959) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227824150620029082) (lf 1144009971320176686) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047258153) (lf 12752191587) (lf 7047258153) (lf 7047258153)) (node (lf 3342661) (lf 693636812295585814) (lf 3342661) (lf 3342661))) (node (node (lf 18144022421519) (lf 1144016568389681180) (lf 18144022421519) (lf 18144022421519)) (node (lf 8486466157489772093574) (lf 8486529196882861523002) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 17248936169) (lf 828740406157099020) (lf 17248936169) (lf 17248936169)) (node (lf 3391859) (lf 140750240301082) (lf 3391859) (lf 3391859)))) (node (node (node (lf 581639) (lf 5637505031) (lf 1153040263674527792) (lf 581639)) (node (lf 1400875) (lf 1026907583170641950) (lf 1400875) (lf 1400875)) (node (lf 48933972369429) (lf 9372081023002843512934) (lf 48933972369429) (lf 48933972369429)) (node (lf 2089087) (lf 1153003977508569102) (lf 2089087) (lf 2089087))) (node (node (lf 113811198828687) (lf 1144026464598868044) (lf 8560181070686570725444) (lf 113811198828687)) (node (lf 1482805) (lf 139646433181740) (lf 1482805) (lf 1482805)) (node (lf 17248788641) (lf 124804905173018) (lf 17248788641) (lf 17248788641)) (node (lf 3211553) (lf 828750302298767380) (lf 3211553) (lf 3211553))) (node (node (lf 963857191810515078) (lf 86867055984668) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1144019321196232862) (lf 7896134304032744914996) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 811083) (lf 108864268427334) (lf 811083) (lf 811083)) (node (lf 3260753) (lf 891813891356016662) (lf 3260753) (lf 3260753))) (node (node (lf 105014032031887) (lf 6040485916) (lf 105014032031887) (lf 105014032031887)) (node (lf 15638012101) (lf 1144026463994544204) (lf 15638012101) (lf 15638012101)) (node (lf 811059) (lf 846761401736445964) (lf 811059) (lf 811059)) (node (lf 3391869) (lf 1153018272367902752) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1187973) (lf 918829990421299246) (lf 118760007991384) (lf 1187973)) (node (lf 26941055082509) (lf 837765192095219756) (lf 26941055082509) (lf 26941055082509)) (node (lf 12617996333166656897046) (lf 140752723214348) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 2105597) (lf 720654012013346830) (lf 2105597) (lf 2105597))) (node (node (lf 5436219409) (lf 126452763508820) (lf 127558113624144) (lf 5436219409)) (node (lf 134702859460757) (lf 8412553062806469427246) (lf 134702859460757) (lf 134702859460757)) (node (lf 1876069) (lf 124805307826208) (lf 1876069) (lf 1876069)) (node (lf 3178801) (lf 104465953882132) (lf 3178801) (lf 3178801))) (node (node (lf 14563942553) (lf 126450682658844) (lf 14563942553) (lf 14563942553)) (node (lf 46734412128323) (lf 9371981916323250487348) (lf 46734412128323) (lf 46734412128323)) (node (lf 1663147) (lf 16845881438) (lf 1663147) (lf 1663147)) (node (lf 3342681) (lf 120956346155030) (lf 3342681) (lf 3342681))) (node (node (lf 3422855203) (lf 1135033558256893980) (lf 3422855203) (lf 3422855203)) (node (lf 44535388872717) (lf 1026933971449708622) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 990883186882166796) (lf 1859763) (lf 1859763)) (node (lf 2953019399) (lf 120959031050272) (lf 2953019399) (lf 2953019399))))) (node (node (node (node (lf 77978150488493595035746308) (lf 138547525812252) (lf 120959031083044) (lf 77978150488493595035746308)) (node (lf 3154452519) (lf 7600869293167915466782) (lf 3154452519) (lf 3154452519)) (node (lf 61029271347279) (lf 1135024762163740756) (lf 61029271347279) (lf 61029271347279)) (node (lf 139654554501334) (lf 104463000535052) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 10403045515) (lf 963869285229969460) (lf 17181376606) (lf 10403045515)) (node (lf 7010555477762724118670) (lf 1144016568389681196) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5973385241) (lf 1022425976996937748) (lf 5973385241) (lf 5973385241)) (node (lf 3162383) (lf 120959030902798) (lf 3162383) (lf 3162383))) (node (node (lf 12013756563) (lf 139646433181701) (lf 12013756563) (lf 12013756563)) (node (lf 1414197357163462698) (lf 1026916379263664174) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 128108608413863) (lf 140752723427366) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375425) (lf 81370169344020) (lf 3375425) (lf 3375425))) (node (node (lf 18143888236557) (lf 1026919677798285340) (lf 18143888236557) (lf 18143888236557)) (node (lf 98531217821732469624815622) (lf 1035930175722389562) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523735087) (lf 124809335472216) (lf 8523735087) (lf 8523735087)) (node (lf 3457383) (lf 120958628347930) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1089541) (lf 1134993976576671774) (lf 1044936280431722544) (lf 1089541)) (node (lf 7046766629) (lf 918821191442595870) (lf 7046766629) (lf 7046766629)) (node (lf 1513254010252492816) (lf 9371972927815693402198) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 208915598884980) (lf 666610815545278478) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 918813498284261508) (lf 1035930177802911802) (lf 120959433949252) (lf 918813498284261508)) (node (lf 1466419) (lf 125351037141036) (lf 1466419) (lf 1466419)) (node (lf 52232909938719) (lf 124804636737558) (lf 52232909938719) (lf 52232909938719)) (node (lf 3195163) (lf 846759203250028564) (lf 3195163) (lf 3195163))) (node (node (lf 98966046916740) (lf 1144040757645852679) (lf 98966046916740) (lf 98966046916740)) (node (lf 139100906021045) (lf 9298194936729743179822) (lf 139100906021045) (lf 139100906021045)) (node (lf 15638257865) (lf 15235219536) (lf 15638257865) (lf 15638257865)) (node (lf 3260743) (lf 828750302432985110) (lf 3260743) (lf 3260743))) (node (node (lf 52228882915351) (lf 1026932871938015260) (lf 52228882915351) (lf 52228882915351)) (node (lf 5973286983) (lf 9371981919621785370682) (lf 5973286983) (lf 5973286983)) (node (lf 17248919729) (lf 6051198665889813790732) (lf 17248919729) (lf 17248919729)) (node (lf 3539315) (lf 140752253567002) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1630343) (lf 125353251864620) (lf 1153049059767681072) (lf 1630343)) (node (lf 3020251147) (lf 963857187716382750) (lf 3020251147) (lf 3020251147)) (node (lf 12544308436063486623812) (lf 1022407284762116108) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1720444884832075870) (lf 855768601125404686) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 7600842271574581174406) (lf 963883575726948359) (lf 8560262135479863541828) (lf 7600842271574581174406)) (node (lf 11363716796102272647188) (lf 1135033558256893996) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 140752254075040) (lf 124804905287706) (lf 140752254075040) (lf 140752254075040)) (node (lf 3195173) (lf 990879888884105236) (lf 3195173) (lf 3195173))) (node (node (lf 5972893719) (lf 1035914782559158300) (lf 5972893719) (lf 5972893719)) (node (lf 21475229728) (lf 9371873829932193398836) (lf 21475229728) (lf 21475229728)) (node (lf 109412288176133264657432618) (lf 15235514556) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3424597) (lf 140749837615126) (lf 3424597) (lf 3424597))) (node (node (lf 855771900802187406) (lf 139646433132572) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 5167996995) (lf 9371909871923351961676) (lf 5167996995) (lf 5167996995)) (node (lf 2056437) (lf 693631314737446924) (lf 2056437) (lf 2056437)) (node (lf 3506557) (lf 972878685319921696) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1253521) (lf 963865986695086126) (lf 120959433900100) (lf 1253521)) (node (lf 11068532857727317475340) (lf 1026916379263352876) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 135804250415303) (lf 1022405085873045518) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260675) (lf 1153012773601722382) (lf 3260675) (lf 3260675))) (node (node (lf 10805715085) (lf 139646433132551) (lf 17181671518) (lf 10805715085)) (node (lf 9002839869819446395028) (lf 7600977388355065577518) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 107598678076771388835266596) (lf 124805307940896) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375413) (lf 120958628298772) (lf 3375413) (lf 3375413))) (node (node (lf 50029859676187) (lf 837765192095219740) (lf 50029859676187) (lf 50029859676187)) (node (lf 97926090784102505085681668) (lf 7896125300132025040954) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315693645) (lf 124809335308356) (lf 7315693645) (lf 7315693645)) (node (lf 3473755) (lf 6493974574551758274586) (lf 3473755) (lf 3473755))) (node (node (lf 8338730055520019054755) (lf 837756396002181150) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124496039062568972) (lf 963883575995449422) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1024117) (lf 990888684440387596) (lf 1024117) (lf 1024117)) (node (lf 102258473926661) (lf 891800692518862880) (lf 102258473926661) (lf 102258473926661))))) (node (node (node (node (lf 1597573) (lf 783713205641134110) (lf 1044936279760633894) (lf 1597573)) (node (lf 127005338443943) (lf 7527109338470707314718) (lf 127005338443943) (lf 127005338443943)) (node (lf 113813078204559) (lf 138546787336276) (lf 113813078204559) (lf 113813078204559)) (node (lf 206715971502168) (lf 1153029266142167052) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 13624369291) (lf 1035926879268028468) (lf 14765506748) (lf 13624369291)) (node (lf 8781505959783715618958) (lf 112156226453548) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311374549144) (lf 124809334915092) (lf 119311374549144) (lf 119311374549144)) (node (lf 3326223) (lf 882783598598979598) (lf 3326223) (lf 3326223))) (node (node (lf 29139004465171) (lf 1035953265466703877) (lf 29139004465171) (lf 29139004465171)) (node (lf 105016045559979) (lf 963865983809404974) (lf 105016045559979) (lf 105016045559979)) (node (lf 8781695141208057757862) (lf 1022425978875985968) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506497) (lf 140747421237268) (lf 3506497) (lf 3506497))) (node (node (lf 1279039888305635348) (lf 918836583665713180) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 127008023060679) (lf 8412679170193105797178) (lf 127008023060679) (lf 127008023060679)) (node (lf 1958095) (lf 140752723837016) (lf 1958095) (lf 1958095)) (node (lf 3342697) (lf 103364428431386) (lf 3342697) (lf 3342697)))) (node (node (node (lf 565253) (lf 98964972404780) (lf 104465416454192) (lf 565253)) (node (lf 12416524455) (lf 7896134291938117009438) (lf 12416524455) (lf 12416524455)) (node (lf 6107603027) (lf 1035953265466703962) (lf 6107603027) (lf 6107603027)) (node (lf 141304224719037) (lf 5903633721598635327502) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 43433863667727) (lf 1144016568860000314) (lf 12751454288) (lf 43433863667727)) (node (lf 483379) (lf 117653784674348) (lf 483379) (lf 483379)) (node (lf 69825364418639) (lf 1022405086678351898) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391773) (lf 828747003763834900) (lf 3391773) (lf 3391773))) (node (node (lf 84023517438318590189256710) (lf 1144052852273938439) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16912982196) (lf 837768492777685044) (lf 16912982196) (lf 16912982196)) (node (lf 1049465172316979368) (lf 12348842078) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3457357) (lf 7969714098252183502870) (lf 3457357) (lf 3457357))) (node (node (lf 88521357615255) (lf 113255335444508) (lf 88521357615255) (lf 88521357615255)) (node (lf 7047028805) (lf 927853679464792140) (lf 7047028805) (lf 7047028805)) (node (lf 130857723297968) (lf 7969660049559096819724) (lf 130857723297968) (lf 130857723297968)) (node (lf 3424633) (lf 846766900636844064) (lf 3424633) (lf 3424633)))) (node (node (node (lf 598041) (lf 138546786959365) (lf 12617973840) (lf 598041)) (node (lf 90067113590792198824411146) (lf 1035914782559649822) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232775721043) (lf 124807321583628) (lf 52232775721043) (lf 52232775721043)) (node (lf 1153061709118619886) (lf 6493974567954688507918) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 2214731791) (lf 1035941170838618117) (lf 140750776565830) (lf 2214731791)) (node (lf 103915996995733) (lf 810743596478529582) (lf 103915996995733) (lf 103915996995733)) (node (lf 827491) (lf 101165807984672) (lf 827491) (lf 827491)) (node (lf 3244331) (lf 990882087907393556) (lf 3244331) (lf 3244331))) (node (node (lf 10268893333) (lf 98959536521244) (lf 10268893333) (lf 10268893333)) (node (lf 4765294659) (lf 1144013269855010868) (lf 4765294659) (lf 4765294659)) (node (lf 1941675) (lf 17181409379) (lf 1941675) (lf 1941675)) (node (lf 3408215) (lf 120959030968342) (lf 3408215) (lf 3408215))) (node (node (lf 2214846493) (lf 1144031961552699420) (lf 2214846493) (lf 2214846493)) (node (lf 13893214411) (lf 8486529206778466173004) (lf 13893214411) (lf 13893214411)) (node (lf 2056439) (lf 846764700271378444) (lf 2056439) (lf 2056439)) (node (lf 3408255) (lf 104466222415904) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1646745) (lf 1026916381478387758) (lf 120959568117830) (lf 1646745)) (node (lf 11142328842871013457958) (lf 927840484519739436) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 135804116066455) (lf 1022424877082640398) (lf 135804116066455) (lf 135804116066455)) (node (lf 3514795) (lf 1153018271159943182) (lf 3514795) (lf 3514795))) (node (node (lf 1204243) (lf 1026938371845161046) (lf 1204243) (lf 1204243)) (node (lf 20804157462) (lf 8486421103894734667822) (lf 20804157462) (lf 20804157462)) (node (lf 9003074085041039229124) (lf 103365099675684) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522869) (lf 103364025778196) (lf 3522869) (lf 3522869))) (node (node (lf 50031738724379) (lf 963865983540641820) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311491) (lf 9298077849736501100602) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315497005) (lf 124807857963078) (lf 7315497005) (lf 7315497005)) (node (lf 3277151) (lf 7231844337501482516506) (lf 3277151) (lf 3277151))) (node (node (lf 55528894308389) (lf 86867458752542) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306960629957) (lf 9371909873022863589454) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389566565) (lf 882806691430170636) (lf 8389566565) (lf 8389566565)) (node (lf 113258757996572) (lf 140748226428960) (lf 113258757996572) (lf 113258757996572))))) (node (node (node (node (lf 1597575) (lf 927828393717252126) (lf 140750106181670) (lf 1597575)) (node (lf 1035920284480454790) (lf 837756398149779486) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130855776895118) (lf 1135033558256894036) (lf 130855776895118) (lf 130855776895118)) (node (lf 1007707) (lf 120955675066380) (lf 1007707) (lf 1007707))) (node (node (lf 42333143932939) (lf 1144013269854748679) (lf 140750777450566) (lf 42333143932939)) (node (lf 3288719401) (lf 113255335444524) (lf 3288719401) (lf 3288719401)) (node (lf 12765696389844703002650) (lf 140752723279892) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3277077) (lf 120955809169422) (lf 3277077) (lf 3277077))) (node (node (lf 46732801155093) (lf 1144039658134208519) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276715) (lf 9371909855430677545006) (lf 105015911276715) (lf 105015911276715)) (node (lf 57731273498665) (lf 140749300523056) (lf 57731273498665) (lf 57731273498665)) (node (lf 3178821) (lf 855768601662275606) (lf 3178821) (lf 3178821))) (node (node (lf 1302559) (lf 102260621656092) (lf 1302559) (lf 1302559)) (node (lf 127008023109831) (lf 1026922976333479994) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911023) (lf 17181671547) (lf 16040911023) (lf 16040911023)) (node (lf 3539307) (lf 140750106083354) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1613957) (lf 112159112134700) (lf 1153029268558086192) (lf 1613957)) (node (lf 15637749925) (lf 9298086841542593069086) (lf 15637749925) (lf 15637749925)) (node (lf 6107586579) (lf 1144040757645852762) (lf 6107586579) (lf 6107586579)) (node (lf 9445872513900345131228) (lf 855766402102116366) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 96217938927759) (lf 1035940071326973957) (lf 17181671614) (lf 96217938927759)) (node (lf 12148170915) (lf 1144031961552699436) (lf 12148170915) (lf 12148170915)) (node (lf 12913148743045081579550) (lf 124807187480602) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522845) (lf 990876590349172756) (lf 3522845) (lf 3522845))) (node (node (lf 711652314142883974) (lf 810734797835190300) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 140200551768223) (lf 7896125296833490157620) (lf 140200551768223) (lf 140200551768223)) (node (lf 892971) (lf 17181376635) (lf 892971) (lf 892971)) (node (lf 3490127) (lf 1153012774138593302) (lf 3490127) (lf 3490127))) (node (node (lf 105014166282391) (lf 1035941170838618140) (lf 105014166282391) (lf 105014166282391)) (node (lf 13490512069) (lf 112156226519116) (lf 13490512069) (lf 13490512069)) (node (lf 958563) (lf 846759202713157644) (lf 958563) (lf 958563)) (node (lf 3539321) (lf 855780696961450016) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1187975) (lf 810743599364210734) (lf 127555966795880) (lf 1187975)) (node (lf 12550758563) (lf 9298185920734395400222) (lf 12550758563) (lf 12550758563)) (node (lf 48934106488855) (lf 1022435872064864268) (lf 48934106488855) (lf 48934106488855)) (node (lf 1148555360443678910) (lf 7231844330904412749838) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3288473613) (lf 117656670355540) (lf 140750776680518) (lf 3288473613)) (node (lf 101716973625493) (lf 7600896323561772761134) (lf 101716973625493) (lf 101716973625493)) (node (lf 1876195) (lf 124807321747488) (lf 1876195) (lf 1876195)) (node (lf 3457325) (lf 855780696156143636) (lf 3457325) (lf 3457325))) (node (node (lf 10805780629) (lf 5637505052) (lf 10805780629) (lf 10805780629)) (node (lf 13624729795) (lf 1026919677798596660) (lf 13624729795) (lf 13624729795)) (node (lf 1859787) (lf 124807724646468) (lf 1859787) (lf 1859787)) (node (lf 3178841) (lf 1153029266813255702) (lf 3178841) (lf 3178841))) (node (node (lf 10805829785) (lf 139646433181724) (lf 10805829785) (lf 10805829785)) (node (lf 13893197963) (lf 9371981929517390020684) (lf 13893197963) (lf 13893197963)) (node (lf 2056419) (lf 990879888347234316) (lf 2056419) (lf 2056419)) (node (lf 3539327) (lf 103364831199264) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1006739467) (lf 1135002772535476270) (lf 12348801104) (lf 1006739467)) (node (lf 105015240155307) (lf 918836583665713196) (lf 105015240155307) (lf 105015240155307)) (node (lf 9076770979996205891734) (lf 124804099981326) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211529) (lf 101164599869454) (lf 3211529) (lf 3211529))) (node (node (lf 3422773267) (lf 1135024762163740679) (lf 3422773267) (lf 3422773267)) (node (lf 101716906541208) (lf 7896134300734210031662) (lf 101716906541208) (lf 101716906541208)) (node (lf 9003074083391570215076) (lf 124806919143462) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3473719) (lf 891817189756682260) (lf 3473719) (lf 3473719))) (node (node (lf 102815008776339) (lf 1135002771930857500) (lf 102815008776339) (lf 102815008776339)) (node (lf 1026930679425286276) (lf 927843783860142138) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16980484325) (lf 1044959921408114758) (lf 16980484325) (lf 16980484325)) (node (lf 3391845) (lf 1153009475872096282) (lf 3391845) (lf 3391845))) (node (node (lf 125906229436579) (lf 6641611579735509680158) (lf 125906229436579) (lf 125906229436579)) (node (lf 1062970472097464516) (lf 8486529207877977800782) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7852564533) (lf 101164465766412) (lf 7852564533) (lf 7852564533)) (node (lf 9060433948) (lf 140748226543648) (lf 9060433948) (lf 9060433948)))))) (node (node (node (node (node (lf 155659) (lf 138546786828293) (lf 140749837729828) (lf 155659)) (node (lf 1026919682161262724) (lf 8412499010814847860766) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1695823) (lf 9372081009808703979598) (lf 1695823) (lf 1695823)) (node (lf 17114783975) (lf 103363489021964) (lf 17114783975) (lf 17114783975))) (node (node (lf 10403029131) (lf 918833288956182580) (lf 14765457502) (lf 10403029131)) (node (lf 131404458762415) (lf 1026922976333217836) (lf 131404458762415) (lf 131404458762415)) (node (lf 5973401673) (lf 103364025933844) (lf 5973401673) (lf 5973401673)) (node (lf 3195149) (lf 120958896685070) (lf 3195149) (lf 3195149))) (node (node (lf 10403111059) (lf 126450683035655) (lf 10403111059) (lf 10403111059)) (node (lf 101716906541208) (lf 9371873826633658515502) (lf 101716906541208) (lf 101716906541208)) (node (lf 13208364209366475784230) (lf 1022425978204897318) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3506491) (lf 1153029266679037972) (lf 3506491) (lf 3506491))) (node (node (lf 102265185853578) (lf 98961684070428) (lf 102265185853578) (lf 102265185853578)) (node (lf 56630687948871) (lf 963872580610719802) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449927759) (lf 127558583386192) (lf 7449927759) (lf 7449927759)) (node (lf 3359079) (lf 1153018271965249562) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597587) (lf 86870479028254) (lf 101166881570864) (lf 1597587)) (node (lf 3288670247) (lf 7600977379558972555294) (lf 3288670247) (lf 3288670247)) (node (lf 12396576851988690042896) (lf 1135024762163773526) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2072701) (lf 5682263785514463297550) (lf 2072701) (lf 2072701))) (node (node (lf 80999653353768227677749252) (lf 963872583764852794) (lf 17181671612) (lf 80999653353768227677749252)) (node (lf 11879702697) (lf 1144027563506122796) (lf 11879702697) (lf 11879702697)) (node (lf 16913244364) (lf 138001461198870) (lf 16913244364) (lf 16913244364)) (node (lf 3277079) (lf 140747018584078) (lf 3277079) (lf 3277079))) (node (node (lf 99516071190675) (lf 1135033558995271782) (lf 99516071190675) (lf 99516071190675)) (node (lf 9224227824150619963546) (lf 8486529190285791756334) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13282128667113555558440) (lf 15235268792) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3162439) (lf 1153006177068728342) (lf 3162439) (lf 3162439))) (node (node (lf 52229017165847) (lf 112155823800348) (lf 52229017165847) (lf 52229017165847)) (node (lf 8486466157489704943750) (lf 9298185936127558189114) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040927409) (lf 846754804666581004) (lf 16040927409) (lf 16040927409)) (node (lf 3424627) (lf 891797394923503642) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1171591) (lf 117656670355500) (lf 120958090985520) (lf 1171591)) (node (lf 3154485291) (lf 1035914782559600670) (lf 3154485291) (lf 3154485291)) (node (lf 46734814781461) (lf 16845865059) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884832075870) (lf 5903651735997144842254) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 6420178585566483398790) (lf 113255335444485) (lf 972885277557784644) (lf 6420178585566483398790)) (node (lf 29140480991253) (lf 1035953265466703916) (lf 29140480991253) (lf 29140480991253)) (node (lf 17248755873) (lf 1022435873004388378) (lf 17248755873) (lf 17248755873)) (node (lf 3244321) (lf 846764700808249364) (lf 3244321) (lf 3244321))) (node (node (lf 1253401) (lf 963857187447488540) (lf 1253401) (lf 1253401)) (node (lf 139650795946142) (lf 927840485325258804) (lf 139650795946142) (lf 139650795946142)) (node (lf 811051) (lf 12617277520) (lf 811051) (lf 811051)) (node (lf 3342673) (lf 972878684648833046) (lf 3342673) (lf 3342673))) (node (node (lf 105014031999119) (lf 125351037141020) (lf 105014031999119) (lf 105014031999119)) (node (lf 15638143177) (lf 963882476483821644) (lf 15638143177) (lf 15638143177)) (node (lf 679987) (lf 855768600991186956) (lf 679987) (lf 679987)) (node (lf 3416479) (lf 103366442352672) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1253509) (lf 927837189676056622) (lf 14765506744) (lf 1253509)) (node (lf 11068262641749675245580) (lf 95663149137964) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12617996332616565440534) (lf 1022398488803180558) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3162371) (lf 1153009475066789902) (lf 3162371) (lf 3162371))) (node (node (lf 9731956877) (lf 138547391594580) (lf 17181671504) (lf 9731956877)) (node (lf 6936804533563976614036) (lf 8486340039101441851438) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 57731139018789) (lf 1022435873407041568) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244337) (lf 882806691967041556) (lf 3244337) (lf 3244337))) (node (node (lf 14564139161) (lf 138546786959388) (lf 14564139161) (lf 14564139161)) (node (lf 55530505150531) (lf 9372080995515052818484) (lf 55530505150531) (lf 55530505150531)) (node (lf 9224444023323630321834) (lf 1022425980218163268) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3359067) (lf 140752253534230) (lf 3359067) (lf 3359067))) (node (node (lf 11208532131) (lf 1144040757645852700) (lf 11208532131) (lf 11208532131)) (node (lf 59928820162573) (lf 1035941170838667342) (lf 59928820162573) (lf 59928820162573)) (node (lf 1728691) (lf 846773496364531724) (lf 1728691) (lf 1728691)) (node (lf 9060057116) (lf 104464342827040) (lf 9060057116) (lf 9060057116))))) (node (node (node (node (lf 1138821) (lf 139646432673799) (lf 828759099599880230) (lf 1138821)) (node (lf 3154436131) (lf 7896017198347805163550) (lf 3154436131) (lf 3154436131)) (node (lf 52232238784527) (lf 1144031961552699476) (lf 52232238784527) (lf 52232238784527)) (node (lf 206715971502168) (lf 120959030886412) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 11476787339) (lf 98964972716084) (lf 140753059119208) (lf 11476787339)) (node (lf 8781505959783715651750) (lf 927853678659469356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12691760790363645214744) (lf 124804502519828) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3211535) (lf 140750240202766) (lf 3211535) (lf 3211535))) (node (node (lf 14161240211) (lf 139646903238746) (lf 14161240211) (lf 14161240211)) (node (lf 1414197357163462682) (lf 1035923578652622894) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 131407143297191) (lf 124806919225392) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408193) (lf 140747421122580) (lf 3408193) (lf 3408193))) (node (node (lf 15944730714125) (lf 1035926877187244060) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768226848774) (lf 1135009369000935482) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449731119) (lf 124809066037336) (lf 7449731119) (lf 7449731119)) (node (lf 3506535) (lf 101165405290522) (lf 3506535) (lf 3506535)))) (node (node (node (lf 106501) (lf 1144001175697211422) (lf 140749837828144) (lf 106501)) (node (lf 7046832169) (lf 9298077834343338311710) (lf 7046832169) (lf 7046832169)) (node (lf 1513254010118275088) (lf 9298194958719975735382) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 208915598884972) (lf 990873291411587086) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 112159649513604) (lf 1035930177937129530) (lf 107764890976324) (lf 112159649513604)) (node (lf 434227) (lf 126450682986540) (lf 434227) (lf 434227)) (node (lf 69825364451407) (lf 1022435872735952918) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244315) (lf 7969669061156398088212) (lf 3244315) (lf 3244315))) (node (node (lf 98966248267908) (lf 1144040758250029158) (lf 98966248267908) (lf 98966248267908)) (node (lf 12685099188) (lf 9371981913024715604014) (lf 12685099188) (lf 12685099188)) (node (lf 15638257833) (lf 124809066774616) (lf 15638257833) (lf 15638257833)) (node (lf 3342663) (lf 846764700942467094) (lf 3342663) (lf 3342663))) (node (node (lf 52228882915343) (lf 1035940071326973980) (lf 52228882915343) (lf 52228882915343)) (node (lf 7047028807) (lf 9372080998813587701818) (lf 7047028807) (lf 7047028807)) (node (lf 17248886961) (lf 828743704692031500) (lf 17248886961) (lf 17248886961)) (node (lf 3252619) (lf 140747823890458) (lf 3252619) (lf 3252619)))) (node (node (node (lf 335889) (lf 125351036813319) (lf 12752224440) (lf 335889)) (node (lf 3959808043) (lf 8412679154799943008286) (lf 3959808043) (lf 3959808043)) (node (lf 12544308436063486623764) (lf 101164465807372) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 141304358953151) (lf 7231817309306648477710) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 7600842271574514024582) (lf 963883579015348302) (lf 140752253911108) (lf 7600842271574514024582)) (node (lf 1387172460461588500) (lf 1144040757645852716) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 17181671584) (lf 1022407286104293408) (lf 17181671584) (lf 17181671584)) (node (lf 3227941) (lf 720657310548230164) (lf 3227941) (lf 3227941))) (node (node (lf 2214797333) (lf 1134993975837704220) (lf 2214797333) (lf 2214797333)) (node (lf 21475229728) (lf 963869282075836468) (lf 21475229728) (lf 21475229728)) (node (lf 1958125) (lf 16846127292) (lf 1958125) (lf 1958125)) (node (lf 3473749) (lf 120958896750614) (lf 3473749) (lf 3473749))) (node (node (lf 855771900802154638) (lf 117653784674332) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 6107537483) (lf 1035940071327088716) (lf 6107537483) (lf 6107537483)) (node (lf 2007267) (lf 1153006176397639692) (lf 2007267) (lf 2007267)) (node (lf 3539325) (lf 120958628397088) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1384593) (lf 963865983540641799) (lf 140750643200068) (lf 1384593)) (node (lf 11068532859376786243596) (lf 1135002771930857516) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 119311441649815) (lf 1022413881966198798) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293443) (lf 846773496498749454) (lf 3293443) (lf 3293443))) (node (node (lf 11879456909) (lf 117653784674309) (lf 140753058463838) (lf 11879456909)) (node (lf 9002857884217955877012) (lf 918829987132964910) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 130307766132933) (lf 1044959918857977888) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391797) (lf 101165002637332) (lf 3391797) (lf 3391797))) (node (node (lf 32437539397651) (lf 918829986595848220) (lf 32437539397651) (lf 32437539397651)) (node (lf 97926681079912863791333380) (lf 918836584605384762) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693613) (lf 124807723860036) (lf 7315693613) (lf 7315693613)) (node (lf 3490139) (lf 828750302701420570) (lf 3490139) (lf 3490139))) (node (node (lf 1351717) (lf 927828389891768350) (lf 1351717) (lf 1351717)) (node (lf 121509793849541) (lf 8412679181188222074958) (lf 121509793849541) (lf 121509793849541)) (node (lf 958565) (lf 1153018271025725452) (lf 958565) (lf 958565)) (node (lf 102263507337244) (lf 7969885240535582031904) (lf 102263507337244) (lf 102263507337244))))) (node (node (node (node (lf 1138823) (lf 837756401035460638) (lf 140749837746214) (lf 1138823)) (node (lf 127005338427555) (lf 7600896314765679738910) (lf 127005338427555) (lf 127005338427555)) (node (lf 131405532684431) (lf 139646433181780) (lf 131405532684431) (lf 131405532684431)) (node (lf 25233784920) (lf 1153030365653811212) (lf 25233784920) (lf 25233784920))) (node (node (lf 7453250302387237781643) (lf 1135006071070359604) (lf 12752224350) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1026932871938015276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232909905947) (lf 124804502634516) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178773) (lf 990900779202691086) (lf 3178773) (lf 3178773))) (node (node (lf 46731190509587) (lf 1135032459349426276) (lf 46731190509587) (lf 46731190509587)) (node (lf 105016045559963) (lf 8412679163596036030510) (lf 105016045559963) (lf 105016045559963)) (node (lf 9076870067985174806694) (lf 124806381568048) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522881) (lf 5903651740395191353366) (lf 3522881) (lf 3522881))) (node (node (lf 1279039888305635340) (lf 927843783054671900) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 118211393151171) (lf 8486466146488078221370) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958063) (lf 15235514462) (lf 1958063) (lf 1958063)) (node (lf 3359083) (lf 972880883940524058) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1155205) (lf 102258474057733) (lf 120959031181360) (lf 1155205)) (node (lf 15637749927) (lf 927828390697353246) (lf 15637749927) (lf 15637749927)) (node (lf 5704933443) (lf 1135032458745249882) (lf 5704933443) (lf 5704933443)) (node (lf 141304224522429) (lf 6124994650483552600078) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 81604190059559036492267526) (lf 1144016568994218042) (lf 17181425744) (lf 81604190059559036492267526)) (node (lf 417827) (lf 1026938369496236076) (lf 417827) (lf 417827)) (node (lf 52232641437727) (lf 101165405331482) (lf 52232641437727) (lf 52232641437727)) (node (lf 3440925) (lf 846761402273316884) (lf 3440925) (lf 3440925))) (node (node (lf 118207768879251) (lf 1144052852877934716) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015911243935) (lf 9371783757939645825076) (lf 105015911243935) (lf 105015911243935)) (node (lf 909421) (lf 127558584041576) (lf 909421) (lf 909421)) (node (lf 3490125) (lf 990879889018322966) (lf 3490125) (lf 3490125))) (node (node (lf 88521357615247) (lf 963883575726948380) (lf 88521357615247) (lf 88521357615247)) (node (lf 5973352521) (lf 9298086866831360507980) (lf 5973352521) (lf 5973352521)) (node (lf 140753462198448) (lf 990873291277369356) (lf 140753462198448) (lf 140753462198448)) (node (lf 3449251) (lf 6494001599448057430048) (lf 3449251) (lf 3449251)))) (node (node (node (lf 598057) (lf 138547391594540) (lf 118759873773656) (lf 598057)) (node (lf 11745452195) (lf 1134993975838195742) (lf 11745452195) (lf 11745452195)) (node (lf 48934106587159) (lf 1022424876948422668) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445881521099734106302) (lf 828750301896114190) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 3288473615) (lf 1135020364721520718) (lf 972886377472131142) (lf 3288473615)) (node (lf 103916265447589) (lf 9297969756748374245422) (lf 103916265447589) (lf 103916265447589)) (node (lf 843875) (lf 124806919094304) (lf 843875) (lf 843875)) (node (lf 3375405) (lf 1153011674492731412) (lf 3375405) (lf 3375405))) (node (node (lf 10805780631) (lf 102258474057756) (lf 10805780631) (lf 10805780631)) (node (lf 97322144410151951708749891) (lf 963869282344288308) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1958115) (lf 17181728956) (lf 1958115) (lf 1958115)) (node (lf 3424599) (lf 104463671738390) (lf 3424599) (lf 3424599))) (node (node (lf 2214830105) (lf 125351037190172) (lf 2214830105) (lf 2214830105)) (node (lf 13758980291) (lf 9298185946023162839116) (lf 13758980291) (lf 13758980291)) (node (lf 2023651) (lf 855771899526119436) (lf 2023651) (lf 2023651)) (node (lf 3441023) (lf 103364831084576) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1646761) (lf 1035923580733145134) (lf 108863999950918) (lf 1646761)) (node (lf 11142328842871013457934) (lf 98962086723628) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1108004270019068102) (lf 124804099866638) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3547567) (lf 103366442205198) (lf 3547567) (lf 3547567))) (node (node (lf 1543675923) (lf 1035945568885194757) (lf 1543675923) (lf 1543675923)) (node (lf 170427658059798) (lf 9298077843139431333934) (lf 170427658059798) (lf 170427658059798)) (node (lf 9003074085041039229092) (lf 1022424878559035428) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3359031) (lf 120958896734228) (lf 3359031) (lf 3359031))) (node (node (lf 50031738740763) (lf 95663551791132) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840344261) (lf 9371864826031473524794) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941733) (lf 1022435875957178438) (lf 1941733) (lf 1941733)) (node (lf 3318163) (lf 7969714100451206758426) (lf 3318163) (lf 3318163))) (node (node (lf 55528894341157) (lf 1026907583170314270) (lf 55528894341157) (lf 55528894341157)) (node (lf 121509793800333) (lf 1026933971449757774) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389566549) (lf 101164465651724) (lf 8389566549) (lf 8389566549)) (node (lf 9060384796) (lf 972865486751203360) (lf 9060384796) (lf 9060384796))))) (node (node (node (node (lf 1204363) (lf 86870344761374) (lf 120959031099430) (lf 1204363)) (node (lf 1035923583082487942) (lf 8412553054010376405022) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130855776862350) (lf 1144040757645852756) (lf 130855776862350) (lf 130855776862350)) (node (lf 1007675) (lf 1044956069225103372) (lf 1007675) (lf 1007675))) (node (node (lf 42334217674763) (lf 918836587491065914) (lf 17181409360) (lf 42334217674763)) (node (lf 3288719377) (lf 963883575726948396) (lf 3288719377) (lf 3288719377)) (node (lf 12765696389844702937114) (lf 1022401787874983958) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326229) (lf 140747018469390) (lf 3326229) (lf 3326229))) (node (node (lf 46732801187861) (lf 1144039658738401380) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 1026916379263713326) (lf 105015911211163) (lf 105015911211163)) (node (lf 7047274569) (lf 140754334122032) (lf 7047274569) (lf 7047274569)) (node (lf 3195205) (lf 7231817313704694988822) (lf 3195205) (lf 3195205))) (node (node (lf 18144022454295) (lf 1026922976333217820) (lf 18144022454295) (lf 18144022454295)) (node (lf 7896134315035445444742) (lf 1035930175722438714) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17114718415) (lf 140753059471464) (lf 17114718415) (lf 17114718415)) (node (lf 3285391) (lf 104463940059162) (lf 3285391) (lf 3285391)))) (node (node (node (lf 122887) (lf 113258623778860) (lf 1153030368069730352) (lf 122887)) (node (lf 12416589993) (lf 9371873817837565493278) (lf 12416589993) (lf 12416589993)) (node (lf 14430134467) (lf 1144052852273938522) (lf 14430134467) (lf 14430134467)) (node (lf 9445872513900345131196) (lf 7231799294908138962958) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 113810124972175) (lf 1144026463994478597) (lf 17181425758) (lf 113810124972175)) (node (lf 12148170899) (lf 125351037190188) (lf 12148170899) (lf 12148170899)) (node (lf 12913288357382309134366) (lf 138001461231642) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3408159) (lf 693635712783958036) (lf 3408159) (lf 3408159))) (node (node (lf 7895918115861830975622) (lf 837756396002066460) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015844126878) (lf 918833286070501428) (lf 105015844126878) (lf 105015844126878)) (node (lf 909411) (lf 12752224355) (lf 909411) (lf 909411)) (node (lf 3178833) (lf 1153018271696814102) (lf 3178833) (lf 3178833))) (node (node (lf 105014166282383) (lf 1135020364117164060) (lf 105014166282383) (lf 105014166282383)) (node (lf 14564270279) (lf 1026932871938080844) (lf 14564270279) (lf 14564270279)) (node (lf 958547) (lf 7969669056758351577100) (lf 958547) (lf 958547)) (node (lf 3187075) (lf 792721500716531744) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1253511) (lf 837765192095219717) (lf 17181409464) (lf 1253511)) (node (lf 12550758539) (lf 9371972897029367824414) (lf 12550758539) (lf 12550758539)) (node (lf 52232641470487) (lf 124809334849548) (lf 52232641470487) (lf 52232641470487)) (node (lf 17249067261) (lf 7305631307199385174030) (lf 17249067261) (lf 17249067261))) (node (node (lf 5435957261) (lf 8926216276) (lf 118753564754000) (lf 5435957261)) (node (lf 134702591025301) (lf 837765193840148526) (lf 134702591025301) (lf 134702591025301)) (node (lf 1892579) (lf 138001461280800) (lf 1892579) (lf 1892579)) (node (lf 3522861) (lf 990888684977258516) (lf 3522861) (lf 3522861))) (node (node (lf 12416393365) (lf 117653515894812) (lf 12416393365) (lf 12416393365)) (node (lf 14161600707) (lf 1035926877187555380) (lf 14161600707) (lf 14161600707)) (node (lf 1859755) (lf 15235268688) (lf 1859755) (lf 1859755)) (node (lf 3211609) (lf 891795195900248086) (lf 3211609) (lf 3211609))) (node (node (lf 10805829777) (lf 1035953265466703900) (lf 10805829777) (lf 10805829777)) (node (lf 927853687049044106) (lf 9372081008709192351820) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 720652912501719052) (lf 2056403) (lf 2056403)) (node (lf 95666437472263) (lf 140750106132512) (lf 95666437472263) (lf 95666437472263)))) (node (node (node (lf 1812045835) (lf 1135002771930857479) (lf 17181376592) (lf 1812045835)) (node (lf 97318524510351) (lf 927843783054671916) (lf 97318524510351) (lf 97318524510351)) (node (lf 1108004270018969750) (lf 1044959917650018318) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3227913) (lf 120958628249614) (lf 3227913) (lf 3227913))) (node (node (lf 10134659219) (lf 1135024762902249558) (lf 10134659219) (lf 10134659219)) (node (lf 12416614568) (lf 927837186790375470) (lf 12416614568) (lf 12416614568)) (node (lf 1892455) (lf 103365233893414) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 104463537405972) (lf 3522871) (lf 3522871))) (node (node (lf 102815008776331) (lf 1144009971319816220) (lf 102815008776331) (lf 102815008776331)) (node (lf 1026932878448541828) (lf 8412643141396086767674) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906676941) (lf 140752723689542) (lf 15906676941) (lf 15906676941)) (node (lf 3424613) (lf 990883187821690906) (lf 3424613) (lf 3424613))) (node (node (lf 125906229469349) (lf 6862972508620426952734) (lf 125906229469349) (lf 125906229469349)) (node (lf 990904631520952460) (lf 9298185947122674466894) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852433461) (lf 140749837533196) (lf 7852433461) (lf 7852433461)) (node (lf 125353251864604) (lf 828753601907441700) (lf 125353251864604) (lf 125353251864604)))))) (node (node (node (node (node (lf 286731) (lf 138547391594524) (lf 120958896865316) (lf 286731)) (node (lf 1026919682362613892) (lf 8486285987109820284958) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 52232238784583) (lf 117653784674388) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114783959) (lf 140750105968652) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476770955) (lf 927840488210939956) (lf 127558114279528) (lf 11476770955)) (node (lf 131403519221903) (lf 1035930175722176556) (lf 131403519221903) (lf 131403519221903)) (node (lf 5973401625) (lf 124807187431444) (lf 5973401625) (lf 5973401625)) (node (lf 3244301) (lf 103363623239694) (lf 3244301) (lf 3244301))) (node (node (lf 12013723795) (lf 138547391594586) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 963865983540953134) (lf 1531963) (lf 1531963)) (node (lf 131407277777095) (lf 124809335062566) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522875) (lf 891794096388620308) (lf 3522875) (lf 3522875))) (node (node (lf 102264984453258) (lf 963869282075574300) (lf 102264984453258) (lf 102264984453258)) (node (lf 98530627489893313900199942) (lf 102260621869114) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449927727) (lf 17181728848) (lf 7449927727) (lf 7449927727)) (node (lf 3408231) (lf 103366442303514) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597603) (lf 1035914782559158277) (lf 120958628528176) (lf 1597603)) (node (lf 7046766631) (lf 918821191039942686) (lf 7046766631) (lf 7046766631)) (node (lf 12396576851988690042896) (lf 1144031961552732246) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1711436586065756268) (lf 5903624714399380570126) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 81000833945388945089052676) (lf 102263641817146) (lf 17181409374) (lf 81000833945388945089052676)) (node (lf 11879702673) (lf 117653516222508) (lf 11879702673) (lf 11879702673)) (node (lf 52232909938767) (lf 1022424877619511318) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326231) (lf 5682272796012252938260) (lf 3326231) (lf 3326231))) (node (node (lf 83572884127876) (lf 1144040757645852677) (lf 83572884127876) (lf 83572884127876)) (node (lf 9224218816401005428890) (lf 9298185929530488422446) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15638257893) (lf 124807724597316) (lf 15638257893) (lf 15638257893)) (node (lf 3211591) (lf 6125039690877872898070) (lf 3211591) (lf 3211591))) (node (node (lf 52229017165839) (lf 963882476215304220) (lf 52229017165839) (lf 52229017165839)) (node (lf 1646665) (lf 9371972912422530613306) (lf 1646665) (lf 1646665)) (node (lf 17248936113) (lf 990869992742436876) (lf 17248936113) (lf 17248936113)) (node (lf 3473779) (lf 972862188216320026) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1237127) (lf 8926216236) (lf 140752253747248) (lf 1237127)) (node (lf 3020251171) (lf 1134993975838146590) (lf 3020251171) (lf 3020251171)) (node (lf 48933972254741) (lf 1022398488668962828) (lf 48933972254741) (lf 48933972254741)) (node (lf 210015244730478) (lf 828747003361181710) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 7600770206283894702214) (lf 113255335444487) (lf 107758448410692) (lf 7600770206283894702214)) (node (lf 1387172460461703204) (lf 1135032458745249836) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 17181671640) (lf 124809334964250) (lf 17181671640) (lf 17181671640)) (node (lf 3277089) (lf 855771900062990356) (lf 3277089) (lf 3277089))) (node (node (lf 1677910037) (lf 86867458637852) (lf 1677910037) (lf 1677910037)) (node (lf 2621488) (lf 8412643138097551884340) (lf 2621488) (lf 2621488)) (node (lf 1007659) (lf 118759873077336) (lf 1007659) (lf 1007659)) (node (lf 3375445) (lf 120958628315158) (lf 3375445) (lf 3375445))) (node (node (lf 720663361889681550) (lf 126450682986524) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1663051) (lf 8486466156383682871372) (lf 1663051) (lf 1663051)) (node (lf 13651140117477859147826) (lf 7969687071156861091852) (lf 13651140117477859147826) (lf 13651140117477859147826)) (node (lf 3441021) (lf 104465953980448) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1384581) (lf 95666437783598) (lf 12752191582) (lf 1384581)) (node (lf 11068532859376786292772) (lf 963865983540641836) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 119311441748167) (lf 1022399588314824718) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 828752500919402510) (lf 3195139) (lf 3195139))) (node (node (lf 10805715087) (lf 139646433132549) (lf 17180639312) (lf 10805715087)) (node (lf 9002857885867424759972) (lf 9297996778346138517550) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 107598678076773038304280644) (lf 124809335013408) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260721) (lf 101165002522644) (lf 3260721) (lf 3260721))) (node (node (lf 1269787) (lf 139646432804892) (lf 1269787) (lf 1269787)) (node (lf 55530505183301) (lf 7600977394952135344186) (lf 55530505183301) (lf 55530505183301)) (node (lf 1941613) (lf 124807723745348) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 140747555454998) (lf 3391835) (lf 3391835))) (node (node (lf 11476967587) (lf 1144052852273938460) (lf 11476967587) (lf 11476967587)) (node (lf 12249124497688531386436) (lf 1135020364117213262) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9224480056518695862450) (lf 855780695619272716) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 95666437472284) (lf 140750240350240) (lf 95666437472284) (lf 95666437472284))))) (node (node (node (node (lf 1204357) (lf 139647037456412) (lf 882806693175001126) (lf 1204357)) (node (lf 6912598055) (lf 810734800385507358) (lf 6912598055) (lf 6912598055)) (node (lf 52232104501263) (lf 125351037190228) (lf 52232104501263) (lf 52232104501263)) (node (lf 25233883240) (lf 104463000649740) (lf 25233883240) (lf 25233883240))) (node (node (lf 13624270987) (lf 1026919680013271092) (lf 12752224336) (lf 13624270987)) (node (lf 8781442908838841073806) (lf 112155823800364) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564384969) (lf 1022435872601735188) (lf 14564384969) (lf 14564384969)) (node (lf 3244303) (lf 7305793436785970806798) (lf 3244303) (lf 3244303))) (node (node (lf 7748434236364146507923) (lf 139646433181703) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414197357163397146) (lf 1135002771931168814) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 9076870068535266394310) (lf 103365904982064) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440961) (lf 120956211937300) (lf 3440961) (lf 3440961))) (node (node (lf 18143888187405) (lf 1135006070465789980) (lf 18143888187405) (lf 18143888187405)) (node (lf 118211393167559) (lf 1144016568389894202) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958119) (lf 1044959922616074328) (lf 1958119) (lf 1958119)) (node (lf 3539303) (lf 140749837647898) (lf 3539303) (lf 3539303)))) (node (node (node (lf 172037) (lf 1144001175831429150) (lf 120958896963632) (lf 172037)) (node (lf 11342766245) (lf 9371864810638310735902) (lf 11342766245) (lf 11342766245)) (node (lf 1728595) (lf 9371981935014948159574) (lf 1728595) (lf 1728595)) (node (lf 1711436586065756268) (lf 666610816484802574) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 112159850864772) (lf 1135009369605242938) (lf 140750643249220) (lf 112159850864772)) (node (lf 3959857203) (lf 138546787287084) (lf 3959857203) (lf 3959857203)) (node (lf 52232909873183) (lf 124809334931478) (lf 52232909873183) (lf 52232909873183)) (node (lf 3277083) (lf 1153003977911222292) (lf 3277083) (lf 3277083))) (node (node (lf 1237015) (lf 1144052852273938437) (lf 1237015) (lf 1237015)) (node (lf 138551150198964) (lf 9372080992216517935150) (lf 138551150198964) (lf 138551150198964)) (node (lf 15638241481) (lf 14765457507) (lf 15638241481) (lf 15638241481)) (node (lf 3375437) (lf 855771900197208086) (lf 3375437) (lf 3375437))) (node (node (lf 52228882882575) (lf 1135019264605519900) (lf 52228882882575) (lf 52228882882575)) (node (lf 5436416069) (lf 927853679062138956) (lf 5436416069) (lf 5436416069)) (node (lf 140753462198504) (lf 846758103201513484) (lf 140753462198504) (lf 140753462198504)) (node (lf 3375481) (lf 6125057710773940551712) (lf 3375481) (lf 3375481)))) (node (node (node (lf 598033) (lf 126450682658821) (lf 107764757495876) (lf 598033)) (node (lf 3959775267) (lf 9298122870339612098590) (lf 3959775267) (lf 3959775267)) (node (lf 12544308434414017740820) (lf 124806918930444) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 141304358887615) (lf 990876589946519566) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1187857) (lf 113255738097669) (lf 140750642462788) (lf 1187857)) (node (lf 103916265447603) (lf 1144052852273938476) (lf 103916265447603) (lf 103916265447603)) (node (lf 17181638816) (lf 1022408385615937568) (lf 17181638816) (lf 17181638816)) (node (lf 3309861) (lf 1153009475469443092) (lf 3309861) (lf 3309861))) (node (node (lf 5972893717) (lf 1144001175226662940) (lf 5972893717) (lf 5972893717)) (node (lf 21475229728) (lf 98962086985780) (lf 21475229728) (lf 21475229728)) (node (lf 1941731) (lf 12617277534) (lf 1941731) (lf 1941731)) (node (lf 3490133) (lf 103364160110614) (lf 3490133) (lf 3490133))) (node (node (lf 855771350710796430) (lf 1026938369496236060) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 6107553867) (lf 1135019264605634636) (lf 6107553867) (lf 6107553867)) (node (lf 2007251) (lf 6493974566855176880140) (lf 2007251) (lf 2007251)) (node (lf 3359103) (lf 101165807943712) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1646737) (lf 95663551791109) (lf 108863999836230) (lf 1646737)) (node (lf 1433647) (lf 1144009971319816236) (lf 1433647) (lf 1433647)) (node (lf 135804250415255) (lf 103363623280654) (lf 135804250415255) (lf 135804250415255)) (node (lf 3416479) (lf 792711605111881742) (lf 3416479) (lf 3416479))) (node (node (lf 11879587985) (lf 117653784674311) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424645268) (lf 7896125293534955274286) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 130307766132901) (lf 1022408385884373028) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424565) (lf 140749837598740) (lf 3424565) (lf 3424565))) (node (node (lf 50029725442067) (lf 927837185984806940) (lf 50029725442067) (lf 50029725442067)) (node (lf 97926681115941660810297348) (lf 8412634134196832010298) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8389501005) (lf 1044959921273897028) (lf 8389501005) (lf 8389501005)) (node (lf 3539291) (lf 846764701210902554) (lf 3539291) (lf 3539291))) (node (node (lf 55528894275619) (lf 86867056099358) (lf 55528894275619) (lf 55528894275619)) (node (lf 112713566560397) (lf 8486466157483194499150) (lf 112713566560397) (lf 112713566560397)) (node (lf 958549) (lf 103366442188812) (lf 958549) (lf 958549)) (node (lf 102258473926663) (lf 1153030366995988512) (lf 102258473926663) (lf 102258473926663))))) (node (node (node (node (lf 1204359) (lf 837756401169678366) (lf 891816091453014054) (lf 1204359)) (node (lf 783718705347707014) (lf 837756397747126302) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 130855776895174) (lf 1135032458745249876) (lf 130855776895174) (lf 130855776895174)) (node (lf 1024123) (lf 120955674951692) (lf 1024123) (lf 1024123))) (node (node (lf 1155085) (lf 1144013269854748677) (lf 17181425852) (lf 1155085)) (node (lf 1450033) (lf 1135019264605519916) (lf 1450033) (lf 1450033)) (node (lf 50033349713947) (lf 1044959918052671508) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195157) (lf 891790797853736974) (lf 3195157) (lf 3195157))) (node (node (lf 46732801122323) (lf 1144039658134208517) (lf 46732801122323) (lf 46732801122323)) (node (lf 103916399648923) (lf 8486466139891008454702) (lf 103916399648923) (lf 103916399648923)) (node (lf 1908841) (lf 1044959919931719728) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 828747003898052630) (lf 3547567) (lf 3547567))) (node (node (lf 1279038238836817932) (lf 102260219002908) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 127007486173379) (lf 9298122885732774887482) (lf 127007486173379) (lf 127007486173379)) (node (lf 17114718439) (lf 127558584336488) (lf 17114718439) (lf 17114718439)) (node (lf 3391851) (lf 120958896783386) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1220741) (lf 102263507337260) (lf 104465416568880) (lf 1220741)) (node (lf 11879653541) (lf 8412643126002923978782) (lf 11879653541) (lf 11879653541)) (node (lf 5704933395) (lf 1144039658134208602) (lf 5704933395) (lf 5704933395)) (node (lf 139104664395965) (lf 828744804337893390) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 81605370651179753903570950) (lf 112159112200268) (lf 140751985426520) (lf 81605370651179753903570950)) (node (lf 417811) (lf 1035945568885194796) (lf 417811) (lf 417811)) (node (lf 69825364418591) (lf 124806919045146) (lf 69825364418591) (lf 69825364418591)) (node (lf 3473693) (lf 855768601528057876) (lf 3473693) (lf 3473693))) (node (node (lf 118208171548823) (lf 86864371630108) (lf 118208171548823) (lf 118208171548823)) (node (lf 140200551866543) (lf 7600977391653600460852) (lf 140200551866543) (lf 140200551866543)) (node (lf 893027) (lf 17181376611) (lf 893027) (lf 893027)) (node (lf 3539277) (lf 720658410059857942) (lf 3539277) (lf 3539277))) (node (node (lf 105014166282395) (lf 113255738097692) (lf 105014166282395) (lf 105014166282395)) (node (lf 7047094345) (lf 9371873843126332932172) (lf 7047094345) (lf 7047094345)) (node (lf 140753462165680) (lf 666609716973174796) (lf 140753462165680) (lf 140753462165680)) (node (lf 3473785) (lf 1153012774809681952) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79791760605869320014184452) (lf 138547525812268) (lf 14765490360) (lf 79791760605869320014184452)) (node (lf 12550791339) (lf 1144001175227154462) (lf 12550791339) (lf 12550791339)) (node (lf 52232775721031) (lf 1022425976460066828) (lf 52232775721031) (lf 52232775721031)) (node (lf 1153061709118619838) (lf 846764700405596174) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 5435957263) (lf 1135020364855738446) (lf 120959567380550) (lf 5435957263)) (node (lf 103916265447573) (lf 9371756733043346669614) (lf 103916265447573) (lf 103916265447573)) (node (lf 811075) (lf 103364831240224) (lf 811075) (lf 811075)) (node (lf 3391789) (lf 990883187419037716) (lf 3391789) (lf 3391789))) (node (node (lf 12416393367) (lf 112155286667292) (lf 12416393367) (lf 12416393367)) (node (lf 13356277955) (lf 9298122882434240004148) (lf 13356277955) (lf 13356277955)) (node (lf 1958091) (lf 17181409403) (lf 1958091) (lf 1958091)) (node (lf 3473751) (lf 140750240268310) (lf 3473751) (lf 3473751))) (node (node (lf 2214830097) (lf 126450683035676) (lf 2214830097) (lf 2214830097)) (node (lf 13758980235) (lf 9371972922318135263308) (lf 13758980235) (lf 13758980235)) (node (lf 2023635) (lf 720652911562194956) (lf 2023635) (lf 2023635)) (node (lf 3473791) (lf 972880884343177248) (lf 3473791) (lf 3473791)))) (node (node (node (lf 7379454317793767374980) (lf 1035923578652311559) (lf 140750777417798) (lf 7379454317793767374980)) (node (lf 11142328842871013425166) (lf 1026919677798285356) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 972895731106496662) (lf 1022435872199081998) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3383707) (lf 104465953832974) (lf 3383707) (lf 3383707))) (node (node (lf 1812111379) (lf 1035945571099918422) (lf 1812111379) (lf 1812111379)) (node (lf 20804059158) (lf 9371864819434403758126) (lf 20804059158) (lf 20804059158)) (node (lf 8707908163813707907236) (lf 1044959919126413348) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3408183) (lf 103364025892884) (lf 3408183) (lf 3408183))) (node (node (lf 85231410240267290920763402) (lf 1026916379263352860) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 918844288368394372) (lf 927843783457488954) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 2072813) (lf 124809335324742) (lf 2072813) (lf 2072813)) (node (lf 3514795) (lf 990879889286758426) (lf 3514795) (lf 3514795))) (node (node (lf 88253503491431971867082756) (lf 1134993975837818910) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130305886822541) (lf 1135020364117262414) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389566517) (lf 972878683977744396) (lf 8389566517) (lf 8389566517)) (node (lf 117656804573212) (lf 120957017243680) (lf 117656804573212) (lf 117656804573212))))) (node (node (node (node (lf 1335435) (lf 86870478979102) (lf 1153030367398641702) (lf 1335435)) (node (lf 1035923583015338118) (lf 8486340030305348829214) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071970524325265550) (lf 1144052852273938516) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2072827) (lf 140752253452300) (lf 2072827) (lf 2072827))) (node (node (lf 42333143965709) (lf 927843786880041018) (lf 120960776110168) (lf 42333143965709)) (node (lf 3288703017) (lf 113255738097708) (lf 3288703017) (lf 3288703017)) (node (lf 12765696388194831515674) (lf 1022405086409916438) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162391) (lf 972855591146553358) (lf 3162391) (lf 3162391))) (node (node (lf 83417800140907063963435012) (lf 1135033558256893957) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816351084699) (lf 1035923578652672046) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274537) (lf 12617973859) (lf 7047274537) (lf 7047274537)) (node (lf 3227973) (lf 7969687076654419230742) (lf 3227973) (lf 3227973))) (node (node (lf 18144022454287) (lf 1035930175722176540) (lf 18144022454287) (lf 18144022454287)) (node (lf 8486430125394151096454) (lf 1135009369000984634) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114718383) (lf 5903597691702104670220) (lf 17114718383) (lf 17114718383)) (node (lf 3482023) (lf 120959031001114) (lf 3482023) (lf 3482023)))) (node (node (node (lf 188423) (lf 5637505029) (lf 120958090870832) (lf 188423)) (node (lf 15637815465) (lf 963857187447930910) (lf 15637815465) (lf 15637815465)) (node (lf 14430134419) (lf 9371981942711529554020) (lf 14430134419) (lf 14430134419)) (node (lf 9445872513899808129212) (lf 990874390923231246) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 113811198713999) (lf 1144026464464650316) (lf 891820483728162884) (lf 113811198713999)) (node (lf 12550824099) (lf 126450683035692) (lf 12550824099) (lf 12550824099)) (node (lf 17248788697) (lf 1022424877887946778) (lf 17248788697) (lf 17248788697)) (node (lf 3522847) (lf 1153006176934510612) (lf 3522847) (lf 3522847))) (node (node (lf 963853893275631750) (lf 918821190502694940) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 139650796044462) (lf 9371864822732938641460) (lf 139650796044462) (lf 139650796044462)) (node (lf 909387) (lf 107764756799556) (lf 909387) (lf 909387)) (node (lf 3211601) (lf 103366442270742) (lf 3211601) (lf 3211601))) (node (node (lf 87421577519247) (lf 1144027563506122780) (lf 87421577519247) (lf 87421577519247)) (node (lf 15638012103) (lf 1035940071327039564) (lf 15638012103) (lf 15638012103)) (node (lf 958515) (lf 990874390789013516) (lf 958515) (lf 958515)) (node (lf 3219847) (lf 990888685782564896) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1384583) (lf 837765197128482862) (lf 108864403341382) (lf 1384583)) (node (lf 26941055131685) (lf 9298194927933650157598) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641372183) (lf 138003474382860) (lf 52232641372183) (lf 52232641372183)) (node (lf 17249067261) (lf 720654011073822734) (lf 17249067261) (lf 17249067261))) (node (node (lf 3288604689) (lf 125353251864660) (lf 1044953867785797712) (lf 3288604689)) (node (lf 103915996881045) (lf 7896044228741662457902) (lf 103915996881045) (lf 103915996881045)) (node (lf 1859779) (lf 1022424878290599968) (lf 1859779) (lf 1859779)) (node (lf 3408175) (lf 1153018271562596372) (lf 3408175) (lf 3408175))) (node (node (lf 14563877013) (lf 6040158236) (lf 14563877013) (lf 14563877013)) (node (lf 8338874188302428700867) (lf 1144013269855060020) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056395) (lf 14765506659) (lf 2056395) (lf 2056395)) (node (lf 3227993) (lf 120956346040342) (lf 3227993) (lf 3227993))) (node (node (lf 88521290481808) (lf 1135032458745249820) (lf 88521290481808) (lf 88521290481808)) (node (lf 1679437) (lf 963883575726997582) (lf 1679437) (lf 1679437)) (node (lf 2056371) (lf 1153009474932572172) (lf 2056371) (lf 2056371)) (node (lf 126452897726469) (lf 891817190561988640) (lf 126452897726469) (lf 126452897726469)))) (node (node (node (lf 2885787659) (lf 1135002772669693998) (lf 120960776077400) (lf 2885787659)) (node (lf 105015240155303) (lf 102260219002924) (lf 105015240155303) (lf 105015240155303)) (node (lf 1108003719927611542) (lf 1022401787740766228) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260681) (lf 101164599984142) (lf 3260681) (lf 3260681))) (node (node (lf 10403094675) (lf 1144031961552699399) (lf 10403094675) (lf 10403094675)) (node (lf 12416614552) (lf 8412643134799017001006) (lf 12416614552) (lf 12416614552)) (node (lf 57731273252903) (lf 124807187578918) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359035) (lf 120959030951956) (lf 3359035) (lf 3359035))) (node (node (lf 837756402512576650) (lf 837768490630152220) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1026932878649892996) (lf 8486430117691059191866) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 16980484301) (lf 124809065988176) (lf 16980484301) (lf 16980484301)) (node (lf 3457381) (lf 1153012774407028762) (lf 3457381) (lf 3457381))) (node (node (lf 810740302977712260) (lf 7600842271570151194654) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1062962225558880396) (lf 9371972923417646891086) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980549861) (lf 104466222252044) (lf 16980549861) (lf 16980549861)) (node (lf 125353386082332) (lf 828759099465662500) (lf 125353386082332) (lf 125353386082332)))))))
set_option maxRecDepth 524288 in
private def p31466 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x491e0c68ddea48b3b3c6ef818d1ef5490e2c985b4a48310e4254849aa2d718a43e7d16b0f9d1ce63cf8738a47f12a43224dd3a47e374c0c68f6ea47f06240c78dc2a47b1f3491dc675068d119e23385e6a46f07d491b477d83ea1df291cd1e7246148de2b684d30bf60ab427482c70eff1dfc3cf86f0a46b09248b8477d8bf6134c2b68299048a13a4133877d0f6a1b62919c6eb058d488e14c9222a4630ab4178522f8ab216d2916c2231a11484e9098056a45709f41418328a01f164c2d74807823a201a7fec03900763ff480984e5201d48a62c78510a44f423480284e520d94896896870aa447091413952218f3e1dfa1a1c6210c460a0c1a1521f8b06140233ec7ad0cfa015a364c74503b21c24364521d885647e68fc8056a4371df43da87c6a43311b40e652178eb61a7e3de869ea42b1e2c3b551ff82c247fa3d1c7c50f46171a905c1d924161a8a34bc7bf0d2d484e901867aa42303d409951458c424512342c1590275040e08186848df31ed437c520f8bf61e963da87a50b8d1bb63e286eca41b1b04345c7bd0d15482e3d686c4a3eb482c8fa8c24a41712a42598bf6a41311848ba8500a40f03a48a452058e7e480e3df8684a403058c8ffc0ef00ed47f634287bf0d4147ee3a3844c8cff015c33f8760a3f347e433e475f8ebe47e63d68740923b011414a46cd8f5a1b3248cc919123a01da8fbd0f3068d06160b280768307061400e8182a3eb12b45f851f38b2a0a42317d0f90bea18ba8f8c30f0e0e12828f7c22903ed47b62b8862ca33b18842cf919c8e0f1c1c38b876ea3d7187432447558f6a1d5239dc7770e7544e630e8173227147a638b8706a3cf1bec3c5c79f0f15479614c82748f9f1f3c8c151e3a25a1f028b8c61d22e144de30e817521ee0c342a49136a2ef13548bb51e18b0619128efc297069547761c28500a27744ec8da51db847a0c128ecc0a323af0da41f551d585320d2a8e9c3c300ed474628b85ae8d531ef435451cf8d8e473633f8056a39710e423151c98c460cdc32c46778cee1b528e3c5790b5d47160c58268a38716542da47998f32152a8e0c5910ca546fe2ca828ca37b181c32947c38c2e1922337c66f0f8546ee12b8564a373030c20d51b78c46095c19b859f0642176432d47658fa21d928dac61b093a46ce29f8644a363164432c51af8f861f14386513b8c2e1f3c3e986770cde1f043b3913aa35b04140a151ab8aee15928d4c6230672196a8d3c0bd055111f611f82a888ef11f42eb8476a34b162c8c151a38b26105a8d0c3db07b200a2313c6190c4e45e4323c6190b06191a282c4d50a09467e26e85990736182428a46318ade17d4318519d866e19528cdc235045e13d28ccc4dd09c208628cbc2ff0c891e5633b87950a951db62a587c10fa21e52339c6730ed946562b79193895a18648c886270f8219dc3e7911ca32312b41e785890c3216f4322912b0931463e3e28766a31b0f5c1ea8028a3171914895d12b0ecd462601281808f131e243ea518789be1384014518589661912399c79f0e6518fe251857f0c7d460e30c8646a303136c2ff857b09e945fe7f38f03031e38428bec0c304ae0cd4148517b84ae0a428bcd16b0f9d192e30c82450c951e263da8788a2ef0e1428251758f161e7c3ab464b8532192c8b48272a2e7152c3b5879f0f3145c6159830a8c8b1864322516f89320fa43b287d10e5d45b63b2916b8fa21f02370c79f0dc145a6370879f0fad459e02482170b3644f233fc79d0cfd0bbe1ab839e85cb0b942e882ee84ff0124118827f042d459634b81038f7e1b0a080c1030202179a7f8c2b9064102a62ca80af015215e404482590ac93fb62ec85e508e93fae7f58fed07523fc27f5c3ab076a3faa8a6c50b077e45328b1c4dd0a1a15928b0c1e5040207fc30182e8a2bf0794100515d85d20b94301823b0a65456e025835b07a60e728accce10752338a8abc3bb07f545560b283c5229d454e2cc915187a61592000c0090002111c1b54faf844a08a47d7514d809245328a7c049046601da8a6c21b004e0e828a5c16103bd452602583bf00ed451e1c8839316f145163118340a2870c540bf514181d6077a89fc03501511b2e3df86ca8e4b0124392513d845e01240f2821a8e4b086c00880768e031ef439246bd8e021f1435e513b893612742de862f8a7218ba89cc311226f171424f513583ea19c2899c61f0af617fc31e5131a26218bc3e086770dfe1e8418585450b8d44c629b853b0e63171c18587a50f6a1c0a338c3690bf2028c26984eb0efa19c436c8731221615241f5512f8b42107a896c7d10dfd44ae33787d2a2530e54014512781463842885c5732215442626985fb0ada4422892c2b905d9448e0e48283038d13ce26d84f2a2431a8c3d6868ea23f07b414b8266a23b18642c48644a23718640b4911984920c3a38ac7db069619d633a8714a22f04c40d851158c5a14ec185511386e600a2888c5f70ae218a2887c7d3221b1f14380510b814609aa884c1f509d5441e30c87650ece19dc33787c10fa6189c29a8644a20b1a2c3de873ca20718642c582450f2f191c17fc54b0fa61f143cb42fd85fe01c417e51018bd615bc31450ff85660c4287ec2bf043543ee2f88610a1f3186c2198498a1ef186c0ba830ea1eb0a642c583470c8e43ce38590f18fa21f3a877c0a30329) (ReplayFast.packedGroup 6 0x18ea969c7430f5d0dd62be837509e54b463d187d2a59f095c14a52cd8ce61b4a952c57b25494b2e1b49210a593022c06252c78cde1ec2962c23906054b0e082815702754b062f6878d8a32183a3acc74b0ed11cee1e784390f0e1e348c7873b0eb2128420881a908c94afe23092bd8eaa1da295dc25706414ae604580cca56f146495ac56b23dd484690890f8a567128c26652b18fa64abe8c790f8a55b15c431452ab86d24332317d18f0cde18ba954c6670d194a9e34f866aa54b17fc27952a38afe18ea950c08b018d4a7e1e98416a53b167c8de529b8b3e196294cc4e7252f112c3a78780a52b15bc31452938bd64a462b79285251f45b4314528d8e721daa945c59d23794a1621c9241879a1262915c237040d487e1e78498a423112c904c7230ed147fe082813aa3e30f3424e51ef86d2139a8f6c59d0ca545be3aa8460a2c303a40655139848a1e4288cc35707414456332866aa1ff120c30650f9879a43e287ac61d23e11f4630d916e8f8b185c88a47bf808a4a123dec4d524111ed61e691388c5f185c31740a9806a02a23d9c03922c11eb630c90f48c97162c32546718ae619c23d5c4ad2239140e26a85028f53188c91547a7807e48423d0c4d5243d1e7e11e91fe8f3b1864920479b8c3a44623ccc03123dd1e4e30b91ec80030ec40004785810a450a273c4d309cd047e017811e8a03135428041f9806207e20fbc03103ed0db6019836c86d700cc1b5436f80660dba052c02d0149029e01680a6826700fc0994123805e048a05ac03d016902de01e80b6817300f405c4211808208421b8c03306e1048601781208ef7187487f438980860e221c5c04307150e1e0218386871b010c1c646498c32192236bc7c50dad1ace3e286b28e931f143a447778f8a1dea340c7d10d011d0e3e887848deb1f4437a400b8f3a002a390c79d0e411a263ce86888dcf1e7437346918f3a1a42395c79d0e851ca63ce872a8cd31eb4334471f8f5a1c7a351c7ad0d451a663d686988e2f1eb439446fd8e2e1bf2379c7170de51b7638b86dc8d7f1c5c35f46bb8e2e1aea3acc7770eb11d3e3bb874e8e6b1ddc39a46b98eee1ae23c8c79f0f310d563cf83548e971ed43d946ef8f6a1bba391c7b50e951c2638487228eeb1c243c947638e121d8a3a2c7090e891cb6384872c8e3b1dd43c846e98eea1ba2367c7750d9d199e3df86668e331efc38e46ab8f7e1aaa332c7bd0cc91b463de86d08b8f1eac2e346d38f52171a341c7a70b8d1a063d085c68a971e6c2a543558e320d52129c6d304a5015e34180568cf71a0402b46798cf6015a335c67900ad002e335800a8cdb19b400546698cd2002a333c66700150c3e2588175061a171430c830f0a92150432287678fa61f143b384a086171874185430d8c3a0c32188c61d062118b630b862ca203185c880449d8c361272250c61b0941126630d84988937186c24d449f8c36127a274c4d309d113ae26984eaa26b15cc89a527b809649ea93cc04524f149a626f92688d0b011c342522989ba48a2944c5792485494e2bc9252a36318848d851c18c4247028e4c59f239146f631091bca2cf08bc8b3528781da44fa8cdc4db23350bbe02582eea2fb16848be51ad808e46b231fc61f0c7d46162c491849fe3188c7f8515f845e457a8a6c2352299085e02482168433012410c421b8092086a10fc049043d0e8602583a0874b012c1d2439f80960e7a1cec04b07390e8e02583a28caf188432b46558c42195232cc6210cb1194e31086528cb7188432d421d80920872100c039040143f602490fc8653188c19440ad806a02b2055c035015507ae27081ea86bf137c1af412b806e04aa093c037024d032602280c8819b0114066451589ba145209ec047027904fe023813e8287011c0a14141808e0502065c0450195031602280c4818f011406340af806a02ba094c037025104ee023813a825b00dc09644f589b613d227cc4db09f1144e26e85128a231374288450f89ba143a0ffc03903fd081e01c8206840700e41014205807208121bcc03b06f10dde01d837686fb00ec1be437b80760dea1bfc03b06fd0c8631183208647188c19143258c460c92193c623064d444630b911089ef136c27b44fb89b613ea320c61f0c8118f630f863c8c77187c31d52758c2e49d28ccc04923311996332800aa50b0314046808f811e1592941c057023e1a5c33d435d8742137c1ae85e6a503179c0878094a4ff157412e825b0bce49f621e843f005102562ae855b012a461a1eec025003a0f72281c5830a0549ee1ad839ea4f3023c06352778ada07d413352758c36186461e5273809611da938cf85031637b2937ceef03123e3a936c58b0b062caa935ce0d1dfe063c7f15269877a0f041af52678312063c6e4526582ca0bea7b9c5931e170f4c20d4f079e1638bc2048f069e633f7c72c84091fc1396e72d8f3103523dca931cf771e6a06a47305261802a005c0c0525fa1e21de292ec4d50b0e083c281525b8b1645ae30b916a8dff0a5c2dc46778cee1bfa92cc5f30ad218a630b8628a4af145c14b85b0a4ab1bc436dc79f0db5494e01a803b080549461e790f8a49f3204624924d831a32ca80fc385203d3b06760818d1b9d10762c9841ca49743cc1a44ffd855a134c2c3820f1ffa0bc428b86fd0a061c5c3c75249849a45c2315c6170c55)) (q (ReplayFast.packedGroup 6 0x15cc12486ff12ee14644bc930512fa16243cb46ff879a10cca2b84f309ea0d840f686ff0e9a1dac2258499090612b44b991bd12f91bfe2b986db0dfe099a9e0c51712e210cc30d85770c7a515c195895112d20bf49e08d3728c54f060f681f509ea25da876c5270b1e16ba309d2a312da15dc4b8897528da25dc1e684330c26126433987d9278225cc8de897d21da47842938978a7834a8c4b6857712ea0f344b8843328da25dc30984990ed21d54a2b8483242211841b0838109f613cc11d852712f20e144b7924327821072309c4330c36515ca38897d23624c148de897912e61354255848312720ce44b582b327d6184aa38c7e70fd212b425484b112de25cc49c9243201e08fc293852f12f251bc03b80e9083a0e049e6546f83b61244267546d879a10cca2b856b06d2139c3bc87810f061d943a786750932112c2408483099e25cc0e891bd12fa12b44b791df248546f62c891bca8d71e5436a54698f221a0aa33d3c5230551960ee84cea8c74fdc1569336a8c348843b5545f8e6a1e02a2ec3c306fd516e1568680a8b3198c95154578bde25c2a2ac65d0c75489691a9225068d514e124830aa8a3055ca27c24106051c560e987152305513615c912505ce0574093544b8c1e51263bb87b0a88f43c432253698c464da209ac023003a04d49e753ab87420e748ad93aaa88b042408385e6a887020c072913ea883095410a859b051950fe01181b9264950f607381b503bd50ee07a8122880715342ab83fe87fb100c2a883fc87f30fe41f885648d9303843648424a8730afc12d8326a86f056c093543582ae08cc180515186f60ddc2be9150a86700b406e866a8a0f141c20a839ea863154c2b18400a85f008c00f8186a85b058407391d280030004053542b85b604a2a14c533284e13ea276c3c30af213b2a13c5750a65509625f85b48e5b180c27d46a78e5a1a9a374c5970cb519ee33d86e90545508e2ce8f0aa843167c19d8658a83f15342ab8400a83b44b4a0dc70b069150660b28302a82f04143425415875a19f2a09c10b010a0c5c0c344ed89da0de2a08c10b0bcd503e07a8120a81b08bc10b540b88da04faa04c0ff024d501e04280aaa80b02440c0540380f602dc0539401a4061a329d6c11f275a04ca356c0f902f204cc35186aca7ff020c07280c68f2f18743cb93fd8b864fee8c1910f061544a693e93cf08ea04e489453f9847208029fbc2ad058d4fd60d1814927ca03e434786a30265474e01d91d2a7e70ed4070921ca7e312a498153ef8bda183c3db87af244243c427393ed8a6a460a9f5c6810f5d4fa690d84e6a7cf03540698fbca7cb020405b442981c2035c72944238846013c21453e3876a36129f0c15d05d90d0e074828306861efa9efccab08b2360a9eec07300ea0c0a9e5c06d27954f6e036806b06094f6621c843118294f5e2f5860f0f6e1ec43c5866f0a0214d431453d582ae0c0a9e9c5ef0be22d4a9e8d2c70c554f3e93e8478a79b191c3c487a08bcb17642f28478a79701ac18153c980e60c0a88cc3bb22314f1e32392c1278b1d2c3ea53c385064f0607482a8a77f00ec01a83fea77b0ae498bc327262e0c8a9ddc15f02594ee68bc862ca76f0b0419353b5a2f218aa9d9c0eb015d4ec60aa8140a75f039c06553ad8d2e1a829d5c5990ac94ea60d48e58a74f1bbc16453a58c020cac15c863d0aa60c9a9d1c5fd27430ab49cfc11d05914e7611591cca33b0cdc12b919d0bb20ca29cdc5eb0c55118e2188462a73317d4956536b8ad64daa9cbc25706514e561e683eaa727047422753918eca1ac2691c2fd1a454e3e082813ca71b0ab4179538b848a4d0a9c4c55906514e1e12690f4a70b07b4166538380d6049a9c0c0a307d54dfe2cc86090736143a9bec1f50bf613a29bdc2ad0f494de62c58644a6ef17d431553758c0218f29b9c53b0c514dc60fa82c6a6df10cc24d536d8b3e0cdc32d536b86d213aa9b4c2b924fe3fc29b3c5eb0c214d963149363a2f219229b0c7490fa54c1e1e98599260d4d7e30184f2a6bb020c014535b8bee18a2231c1310906118a9acc48308954d5e098838508c94d56883913aa6a7054c09d535185720c9a9a7c20f04e54d363c4925ca697182428851e7841e49748f382f0a69313543d2534785720c8a89cc58d22714d162fb862aa68702cc2c68274a6831a043e0533f8262472a99ec2b306194cee0ac8140a6731afc3b753378de6171a99ac23304394cce0378378a6630a641a3532fa2da1272996c16106054cae15c82e8a6530c540c1532789724472992c15502754b5e21892d6a64714e431453218b42159298fc74b0e054c76218844aa6370c541a053198572179a98bc25706894c563a58610884f47e421353138ce61f643245311811a0332987c087227d4c3621991b2a6171f2c984c6b903294c1e1cd8416a60b18142cb8652a60717ac980d107093214e429f92ff8c5245e432251b38bea18bc88384990fa646ca97ec24306214bee38b8740a5f343c48d98498a5ef145c1c0850ea5eb120c30852f3a0ee116c7a552f181663a32977c51725db1204306471d8cf61c7429252eba2f218a2974c62925cf1d3c3e552e586ae0e72971c62925c3478c18652df8bda10e424192caa547128c95152dd846a085a17dc15d05f54b6e8c78498a5b30e0420b52d78906118296ac57b0bfe) (ReplayFast.packedGroup 6 0x9f43dfc0e90f7d55e69ad82ad26812946abc8a51147a129c52b5579aaf22fcc2578c26aaf312d42558bf88527056c0ef428b8526156414555778aa61902abac0e7254155ce0759571810a44fa86ec579047e474c1fd50d58bd64bfa74fce9f21ba102486a556f8b1e143aab6c58f0b651ef61c285190f7955ae1d78353080e547aa07c147281d55a61bb953106b2105a8a8d2e506ae4542ab3c57509e950462ba84f6821b0434a08556380f6558aab2c0d11bc9558e06880a6aac315f427a555f86a654aaaaec4072a55556e038806d03bd556601983af2399040e08180a6aaa70ef403b550581025412a9bc15f2a6d05e60c5807d005a03840a4819d007e19ac33c95530d3e1aa4901813302f205dca7580a7087248d43839240aaaf0f7c21255558336077aaa9c0e1007e0694aa8d1cd2a9f1b1c0ec554d831206740ec554b8d4e0e2aaa4c4f10a65551e2ba84f2aa8b007489f549da93a1232285c50b04355266a4c81d8aa870634a96554187860deaa9fc3bf074154f6075953b87ea02aaa9cc1652a6f0f14249553581d602aaa99c0eb227d54c61ab83bb06ed54be06e83e3014d54b603e80a6aa570ea41c3520b829206749058132aa5303441f1840d28054e3e0d9938eaa4f01ec06880b6aa4b041409f5523810603940555521837e53faa8fc45f070d540e11d9148905f4484a81482d905e20b403b551d8b3a1962a8dc3af0849546607f94f6a82b010ca0a5517801e005c03b5515801a005403b41018202049aa89c3a9080e1092a88c7410e7e1a64901811f000a029aa87c3f506ed5436120853285bb04a416882dd0bcd542e04380890ac9542620681a7016d541e07080d71ca9522e117948aaa0b102405b550383524f92a80c1c3259153fe0ac938ea9fb25044a384ad129d53ee01a80eb00ed53e62ce865a882b47dc8c144138aea403a143c413082a159213ec27d050e1592136c45b02650996132853b04d94e76018814b007e0ee49ce47638ec60482a7bc15f024d53d6035806f09250236046827d019145960ec9165024108661408219003e0322a79c03307624732a78c08101691dde3bb8786a9cb022c8c353f581a64fd2916c0d318e933dea728d6f075e3612677ccef245a33daa77c151029a323aa76c0e501060312a75c0d900fa0292a74c0e301aa31d2a73c15301fa049a9e4c4dd09b609049e48532a94f0d4ca5353e185fa4f841814cef8456089c67754e5876e0ecc6b34c87990e062465d53c5a78a191aa71c0d901c23162a70c15d0605537e1fa837ca9bb005402d80aa84070b6c10154db82ba345e11e83029a13020c0644cf999f2345c1128d0899f308b41138cf8a9b31a9409954d780e601d418254d582aa06ec0ef54d382b604b2a68c30d03261ae438254cf977e14645de54cd8296116490bc133242e1232a53c457294d5326a648d38a99703fc09554a382a6528a081c10303b1532631a8d308407136c2708202a98f18d46cb54c5a25a1baaa61c01d015553060a48132a97f0f1429954bd817a106aa5dc4dd09c2086aa5cc3110a92127a94cc56b06d24a626c9cd71088e364aa5bc4db09be0dea91cd25d041e48e2a5ac7e70fd201daa55c037295552ce0ae812ca9631f4c886830ca95f31740c78c928da31b4433542038472080aa56cd791b1a116c65842b182260ac416443cb8ad60d941e583eaa95703fc0429186a95319748e0549b807e526c721467f8cfe1232a53c3b5080e0e1c97d8424a8170564a0554a5804a04faa51c0fd025152860ac846d08e51d8e34e87630919527e1ab837aa93b1c843b04473877a124a238c47108e6179aa4dc0411cd6526c9ea8e80a93708cc74054998d861a5c08f54978466086aa4ac0fd02a604faa45c1e503fd0c8615f825b064151d628a92dd0a1d47be27d823b09e525f607683fe92ef039c96446f1808e01140e7415782ae25f44b8861312f651d44a886f092db192449cd3150fa9055e4a889730cc246c419c89390262055c255897492a325444bb896c92a3184c4bd91ef0ae225428f7d48b12de524c4be930712f2184c4bd94570c4d25dea49897d291625bc309897b28ae15bc31487c9244225dc313897892ef515c9bf85170a4e25dc8f78970a91b058418251b3886612b48d9548ba92625f4309897b291a1f04878948aa5df4dfc9779476a88f511c3d754938cc246f2a48c70d0cde18aaa47c02304055236a2b862aa9171eac4ba54898aee4dd61959374a90f1ebc3085463894219cc3ec91848b7307d4a3145b78b7215342db51dd89aa4772a42d16d093d520e314916d243d52062ce91a8a8ff4b1c306547d87364dfca3b847f0a2a1a1411a8023042d055e7b3908b02ae0502a3dd2c70c2151e63a187c0a8ef0e6c3048474a8eb4c344ba5473810a0c928a9c4dd22a551c60ba8f249b3747a43ed918292d3197431e46f192e612a44ba46338dda1ec2309c6630c2617fc4bb89710c6618fc4b683690ad6134c300896928ae25d430d84330de213aca2d87788de307d44a846338c2618cc31b85ff0c0225a44b8897712a207d42b69457055a134c16386f10dd61bcc91087bb09d618442208d9b0d0151b68c1854106154fae377874b0f4a0b249e0c4430c21184e33186128dff182428743098a8a0c243d146138aee184c28b900f12de4a8c4b68975079a25c49e0896b12a2))) (q (q (ReplayFast.packedGroup 6 0x461c2198deb2b0a30141e7849f0ed61b842c6903304ea103481b4deb959e37ac4f34f6b8cc2198c567829920413b6e17282e9046e180c1004de5857219843318b2f1bca279c7b583290646097416b8edb047a0aa494380ef01d23e040e58a609f03074c7b88ec7031a375276dc2b906460b5c194825d0cc2198c4f38acf05324f2c89f8edb1f0206346f34f6b8cc619846f28b2f1ed640fe11e93cb05513efe77a8e03031e3f6272cc62303a6336c7e98dd51cb20c6405180b30aca2f741e98c049bd72f742528dea9ed758cc330866313ce2b3c14c93cb2ae23dac76d818f1bcd3ee60e98f6a9ce315d43964de59bca19843318b2f159e0a644f383470e1e1d2c15c85ef068a4f2c307963b0a2e3ee416b82d905aa58fc7df81bd2b2a30148228e71081a40fab1fc5170cc2198cb1f84f50b6631042c78519188558fe2bc84a49f730c9c76cc5530ab216ca6f2c6630cc22b3c4f38b2f05320c54b198345279606dcab8963b1bca3ee40c78ed8ac7b15cc3c8563b847a0aa2b1cce571e5a06bc7ed56078bfa0474b035587894a4192743ce871e9e069c71c4e87834a068c7434fcfab0e3f3c79581af1ca9561eac38f49034e38dab1bcfc52c6b130c82b563382ba5022771cee320ca063c2618fc6ac6310cc257962f879e12827c1c4af21f13b768a5806d265937ae05180ad1bd50fde76e8f83031a37aa1f7c3ef07ee15929cbc337272d58b626a820f2b3958ae620961d8bf20da4b0e96298866588a6facf891bea062c7e456279f163f340c58df8ac4b0b0409582fd1dc1588e1e6849eac43542c055561f8dea1ebab0ed46109d5586e1e991b89d833b044f3561981da02ba760d5ed14c2074c76056178a9a155c1fd47838f061bcc9fb561586b20df2abbd577064d584e3d886ed0591444e2be84f3222613d2b05c1fb005157eeaf995fb06ed462601091889f830d641bb4fbb866a57927b5cfbb098640d2794c49f078e1592760ca6113ce582c2618fc11ed606ac0d68f291ca6539ca218ec0ac172984b058c3cac230ed421344f989ea13e41dd83570afa0ddab07c06f2c1b01cc0ef560b82d63e0ab04c51703da13d27dfcfbf1dba06247c1560783a60b241a486ed0e1958167758f8b031a37e21ccc04b073200a2840c075092541c607781de9e8b42047a2845f20e141ae83f8eeb088e41aab01c433093d58060238045039914a6294823709e957fe342847eabfb0afcad78328abf757cc03a83c303fe13d2ab0c0252ac157e630d84330f4557de18182eaabeb01c4119812705d5444e0fd9112abe713ec8f781feabe31e2c28247c3896e1f0aaf7c5790b260f4c7b984172886527c1ff51b98b4246e2af6c257066a0ca2af5c3d30af23dcca2184008a970f342a5879123d21dac3da52dba47e10e425492db0fa557a67038f9b2bcf0214056464189461902892c2b92bce03fc89293f905d1579e15c944d040201c411c812705d11bee12682b3041e09ce17882730dc21beaaf2c2571fe1578e05e841c827b03f409e55e1a1e244b48c1854122e1577e3bd85412305577630795db868e576628b82970b6d575e2b485f309d157562b691c4aba71f6c33a87d50df20d240a482f2aba317ac386870b2b9f19bc87893eda7da18a28e2c299238a4752ae6c03900ce00dc032830305c94cbe1e6932f24b1572e3088349090257260e884c8a27712c40b5913aab8f56bca1c55c58532091493b55c3849a49648f19170ab83146492e55bf8c521f0489691710a8245aaadec4b10c9156be00f8023030151ce056808728e5514e1579452ab231864ad7549d876252728b2c14d22c945461dd915085bb057416e53f382a24fca39dc4af0e7549fe311927e86bb012c1ae47d1879a1f42aa6c3b52b214c762fa931ca41703e4905417981f205e29a9c1492a9904d603281348a8f03f49a943098a8e0c229fec53d27f948462199210a59717e496547b3845e1ecaa82c0d72a09542606b950884db052c136421981d20862a01c0d1280550b6120942cab770f04249435589ae0d52acfc1592b3d552611d95488a1708d4285550f8782543aadcc60726d953ae0c594eaa8570574a154507877e141a8eec58523b943b62ba90ecab6f08dc10053e781ae4f9a214c0e308511e9e0a387a692d7055c4b555b582b65022a4dc03d2935527e1dd949e9a13039468455b3878252da374c6050dd14b961dd92e4a2cf07948b342ef87760bba8afc03922bd56c62d080c30529366e6cd9170ab5f135417f8646ab0f068c0d28e7e857b0af4ac355ad831e3b82ad5c7050ce6127a3b1c14f0ec556a68f487cd0c550dd62978374ab4f074c1a455a5aa62143aad1c4ad093914d629a853b27f51ce6059858d097219143eb86e10e7209e42a48410830b08f40c255a1846e07faacfc46f027d56763d186f705e155861bb956106f5566e1da80e30cd519062bf8640aa930f0caa45599807e052c33e559783fe4d7c100408f80ea01bc2ca82a8811b03a4064808d011d56562c985b32b27154420d5591881a1092ac7c0ed2ae1563607492c8ab17034403d840d2a1256268828424a9e309c4a784093833e53c2048c093012215928cdd19b0435561e15d8028a81b0794a0655858b260f4cac1c5790ac956062b783cd07cd5276a4e836aa633188c98c557fa4b24b1e96392c0aafb15e41e98f732af7) (ReplayFast.packedGroup 6 0x57ac3088349068e05b40a58133044e075c373c2a30dce1a92b2ec58d0f21596e0f68266acb344b43b2843302e65892b2bc7c1226e1f3433a85f52b4e094289bd12d0eca44da356c04900961452128c7cd0cea1f0489687c70e961be4159933d22e257ac1a4861105e60944245819d0d5959563e3862aaca712bc9285491a922569ab28c2ad1e51593e061841cac9b180c98c419383a605ac0c95649abd6292a368c479041204bc17b421185e60bdc15a80410da208423b8c7730ee259248e6564b89021842b24d59900820bda081c07d01b2062c081564781ee047aa4cc0f7029a5262b22c02f0066113ab21c7410e3e0db2b20cadb15be4dfc572563182e64cf2184c18b07d1095612c8255005104563318661125e24cc08a96310612093c4f34d4d849a1dea1bac60306e90c261848661022a3534b1840f1817603c2b19d235263e183a6a6c2970af217bc1599633165e16542d985170c1e1ec488691710a8a57e461e43098cc63532127c5ef05660d1c387870d0df21d2c88682f30c2257ac8b8933d0916093c128816902da0c2409984352c7f002c3524d4d894a3532b19c299159d517ea2f9394a4770934b1f4d4d8cc604543308d4d2c660cbc4f3811d247535363318d4cac7f05cca1c8d5f8e0e1dea6a6c66117ba279c08a96311abe2b3c19880a31a9a352c82b8e03279602a2760c1d70cf5357e159861d0bde0cfc5978d5f2126419412682d722e23bfc381874b1d8158ce3318b64ac63198c5d650ff8bde43fab09c11d2c2657aab15d18f221a589624f96078a921deaaf5c5ef25e94d662189358a04b17bc812558d810a061aa1cc1732c5150c600e8126a83b06dc0ef53eb8b42105a9e0c10d030d4d0e36d8268a477415ca598ef4a3af1d9424f5153a67a3dac88ac703093e150c3d2505b82e6295a814c18d089d409626a95f8a0474fcc1f350218b2e18142884f81890611327b5c61d0ed21dbc3d291e90a8a0c427b4c54522e13ca62f793ea9db70f041bb4ec1a7821e9239dc3850e76477270ec433079e127a6fac1d3283a4cf26f2c25503d708540f547b382d205d44ec45b9886605d41e695ab21ed0b5639684f507860dda0fdc3d308010456331866103f60b5419a811516ca279c199811d2c4a4aea1b1c4d30b7104563308663126a0b5449881fb066a30f4219859504ae188c15c8329159e059c0be817b230e379414b85ab0b5a563c2b283c7093e1da43b7874b0cea04548c685ef069e18440e88481090630c426483ed048e310c960935f1881091e10a8710822b30f44f381670866127c3b786bb0ed61b6c399892f12662f7425287b3014615cc1258247032a065c1f483eb04ca38740eb81d5022a0edc1b1822b2229379612b833505720ca40be8c3d02ce10cc2ca85ef22fa30141e7849f0ed21d2c6f285b31bd7145c3074de5987a10cc24f876b0e662b3c2b385790aea37945ee8deb1882098c8eb42d58cc619840fd82d50b560a5c530859504ae188c1a3870d231e30f44f3816b0866127cb149631078e2f746028f6b0ac90b56330866314c2279c16a8b650d670ab4b0342d58cc2198c61e86610cc629844f381d302d60b543598f8b09863db2359c6630cc207ec4f38a6103a60b542ca82572c6e0c5414894430116060407f8ee31be10b56330866313ce29840b582b903a607ec12b8df51d820c9c9e58acf05aa452c1a48f690e1a098c35981949beb279c530816b0866165412b86231bea3b6c18a8291051a510c11996332b5e279c9e5821b265a4a8426e926b2b0a129276dc9e714c205ac0e982570c464f2c1a4914b0e1a33648c78f289beb2b3c21985670af215d46f28bdd18820f341b4849f0ed61dbc399867507d6098c1a34de58af215d4b158bdc8deb54c427b41fb8cc2198c0fd8b65165e279c08e85ef055a0b2437586f30dea1eec918860f0c22082410785170906310c61887118c1248a20fdc6610cc62cbc31182b91bca279c0fd8acf053240842d585a70b5a3ee476d902317ba3e0438883290aba097494394310986072c074808d055257bc11b860309e91c46330866313ce2b3c12282990bde188c18983470e221c3c38686e10e96463c3088481187a40942618df520523014822cf6b2b0940a62c69251081a09d26facd2b07f237d2812c4c92bd641e484281bd180a103473e4f818b5a169c2d586610cc6279c56782450532188c530907103a63e0438886e126863014812855d2af940961e9856522a6136c6768c430a323102811c245053240ca7c0c1d306953b6e2d586610cc6279c56782b90bde0c9ca1c856304ba3b6c94381111f022f741ff8361187a10cc227923b0ea140863308663159e091414c9021208a408c3118313068e1c4437090251a1a5614602858d04ea1034814504593ce2b3c5ee90339cb21b6c38883469ed7136caf74e59814615cc13441fb8cc2198c6f28b2f126a24c431181671ed60a5c2d585a7159e563c7dc81fb062a0c6472c817d02f630f48c384330aca0f1c24f923b0edd39664f38b2f14c256348388e588f67059c051857304d21b543b29629187907ee3308663165e37947b58fb9281216b42d382b905ca0ba476d87b303f617242888c411886146482d4fb980e201ac1544f81814637ba7b5c1670cc2198c4f389351262188c7b5831506322b3c14c82451f7229840be817b187a)) (q (ReplayFast.packedGroup 6 0x39629fdc58b049a4fea8fdc5ef0862120c34091faadc3162cb6fc4b12d8148262269209093151a630c84d50b0651a23dfc7bf08315b7629385b0acbb0f3cb2e516fa2de1f52b6dc7c70e461132a36d0f1225a51b2b6cc5830a094c8e8c7866f2646580ab6bc7cb26894bde947925088c3120c21887550e96118497b90fe843308c410c56d5aa6211dab69d6190b695b4689080b6a8ab15dca2a56c98ae65b22b67c5892d395b2612496c8a38b473c8e2534f848a0a649a756cda1e21b52b65c0a31bfd5b262c483c90f2d054e8d79330827b054c09e56c7873618242cc9474a5634ac432456c5ab7a12c49585651aca21f1a9c5c299271556962c795a4ad871644b3656c1a31643e2b5fc52726fd5af625492deab4b149cad284f2ad77030c14556b982ea12c4b5bd31309355ad6a2e85aea0530da481456b3847a4cb2b58d12b2d555abe834863520c95ab61c0820f0a095aae2569250ad1f1d2c33a9680ab7f164c2d9559d886618642f795f92b3a1ec4104968f0c1d171e30c85c68a6b14d4adf569988625a62b48c5ef08665a426fac1691be95a66b4c96838c3a4434b4156a989524c32b53c4a926261e7276aced50c6a3b4a9fed12b243d3ca630c82af0a8a3ca4969c70325a5171e2a285c70f4a47a4969c7d528d915162a293fc8a07146496092d30a055a9625895bd02d644ac9b756a38b165a869da9182a37716548dd569fa14242642238ef8ad3b15c48b5557d89624c3221ed57d2511095623c84770bba178421f843d00960952b4dc6210b3e46eab4cc7b12bd55a5e08e908929663c42b4acff91e22063c70f56939e521f1ab48c17322a55a3e28b9228ad1b08fc2d7568ba14e3a240d78f50ac1710c4241960aad0b0c642b256839ed21e8ab37c5270b6559b630391a884ab09542b2563f8af207eab1bc3d307fd51eea3d862aac1717bc08e844d2b971d3c3dc8610aa2319d41a452a7a54e04caa7cc33b29f14576195915ca2a718741599152a63f4c7c99e53c181224f02a78c2ad27434cdc9d0531fa63e1842a4cc61128b61ebaa02c5970a1d4efe1e0837ea6bf58fc09953438c0e196a965c5ff0af613ea2dcc2490b71473e01d803909f54716b0582d4a2bb0cdcaf2465b8b3e0cec32d511f88664b2a7c0c4311f01444e0c4949886e715c49568299048a4d0c3e44115822a17d41b991130c56597c1b981150bea18ac3e0912d2491444e08a85f506e610cc8984f9d89aa16141e787909dc7447c27a4e2b890643fcb37844a921b17d430b84d30f490dce33081152d0a0dcc48685f52cda244631586f30f9924365d08623121a24442bc85f505722b0c95687c70f9a1d2c33a860f2bd6145c61389db1c56572c9988b230b2a095caf6817b02fa461c2b283ed231a091c61d92c126be30da715d5a714ad0dd62ca834486e70dccb4281150cc217d431587cd0cea1f1c3a5857906ea2e0c2c9968086eb17d44d1862b0f8e1d2c54587cd0cea1f043b287c90db638741ba842315d10dd62b891c486e75a141b9866105fa04542fa862b0f821d943e3872307be185c312833320ae58dc8298d1f097e038482c9055076a0544216873f240638ac1ba8e1d2ca610340818e75288637ba715d05301c210cc2bc83df07a63dcca2183ff1bde0d842279543031e127c1e880a686eb59445a54373822a17d4b42862b0f9a19d43e3874b0af20dd41b984238b2a5a021b9c1150bea18ac3e686750f8e1d2c312837308465a0cb3a4423822a17d4219862b0f8e1c8cb2287cd0cea1d2c37c857907be19841a2819b0c1e0d241a386110a2e0ee411681d101be0a5c8e781510b6606242ab844f06c20ffca2181c7025e539c17b804100ae19f43a2868f085a53c471543738af204542fa862b0f821d94219849f078e4efc70e87cd0cea1f1c39182b90586188c330915d0b2657bc20b8f7309b6180c0259443050e0ffc12d825d06c20dcc014844b089e04440a78423017a3b8c88c85270b6614a41544ee3809649f4238810e884704447b983df0cc20d140628f9d1b8a033c9e584231dc654421bac1150bea10cc31587c70e4659143e686750f821d943a586f90c4615e43308167093e4dbc70e83c706ea165412b856509ba136caf78bff2582300a1bac661022a17d4b45837502fa05ec2bc93bf0c461984ae584c32c02461c8ae95ef1ee6561430194430632444ca2683ff0a4e55228aecaa526622c121bac2b90c4615e4b4685932bde105c7b984db2afa0dd4143808b018a16cc18c94052796149c07f915cad1b26fcad38a3cad170d140cd81c31ee626fc582860f06920d1c30895eb0772075c0ea829b0ee212f2b44c24505323962b43d50b015940a63e087652c5210cc3e387230f921ccc8149394a39f037caf5860f0c22482c1dc822d09160bdc0ec8041239d5a1608a8625094a17d431587cd0cea1f1c3a595caa38b09148e256838ab2154cb40c60f068e145cb3fc2970b6544c630b82b3226159f62198173093d59ee0b4933cacf305d40b489daacef3f6c851c4c3214559b6b3689daaceb0ca419282b9066559ce272836cace3074c88b4ddb831a376ab37c51706c213cab36d3a116bd59ae1db8424acd3095c19a8324accf0ae4af6566582ce3872b31c3c90f2159860d48ea0acbf1f3433a87c1225a1f1c3a586f90bea0acc12896570c1e48d499e82f305e2) (ReplayFast.packedGroup 6 0x320c99b5683822a0bf4b4156919dde4eeca6984cead0717bc61e92752cdf18ac69b9650acbf0bf408a905cacaf02b4af3825d064d593e2d3950a8017002c3578176ac9b44440fa96f90f8d58ce2559290abaf164c8e3532184ae4c82a75c439094e487a98fd5d724364962909d21329d5454e0b8816d13965934b198c1e8a7b4f4c60a853d02e610e48a9453d9bea0acc0b8963102e61c0c98f86ef0df21d2c15882f30a7a4d7ab26c16d02e223ac47382b30bd64dccabc86f70e1a1ec417982f106920d1c3078149044a075c1dc867f08aa44c2b19c16d02e22ac491285770cc60a5c14c91c3162157f625392909dc715d4b6e85271dc5574e2bc85b4ab4b0f343c8559d887244c2abcc5eb0c221ec49b9d10d0cde4dcc8b8554da7e60d228ddc6232375512612d95fca85b035caa6413580ba04d2a0fc5752cdd501626d964ca6d717e49b553fb8af258da95ac5f925694df62b6937ca75b0114a165257a29201dc8f3c0450839473e2fb9578a25f15b428c937d28924b023bbca2d14b6297c3bb8a08a22b0accad29248a1bb1724a545081886644526c8c60528092f9620083fd283e0f54aa091c6955f15e42d790dd0b69243e24184310bde57ac3d887a31a6e36440b290810601242e30092a291db10cc2188c26886f15ec8e7443581462a92128c52709ed093e061912e82e34fec1598be502e205b408a91bd049e17bc61296f10e1a1ec4aee424fa7f60acc5f281710cba15dc2c891bd260a273455788ef11da308c127925723cd083607a93ac82e356749fd82b317ca17bc0b68c3d121e242c898862b2de24b8421b84352cae0944b2f86f70f6205c4106559d8aee4fec0b681150bde567414b95d3053258cc59185172e4d574e9fd816d158556769fd816d244a2b0a185c24d06154fee21996910bde0acc5f296830dee1c341798349068e037c9059152a5c34b843154be58bde5a62557cb13139a50846fa8a4a907f1824b86416d82da20fc2e3c5770cc618f430082fd20b914f61dc921682db5c6c55785ef02da460c2c4853d0c8e47ac15993fb17ca10cc2e353fb97ee47d460086092b392f960b691eb230616048d282b3158248d4381912d0df21c2c179970f0692069452a4aafae3605b48f591830b12469432386e79836304c5878be7095212c46058a4705f30e6cb27416d907e0acc3ea87d30df21d2c88682f9246a0bcc178812f04122abc2f78f292bd6183c3088517090205b44a9895d17ca18042bd84f30c825b520b6c7d50df20acc178874b155e17bc30782272bd60bcc3e9910d246a1f6c33a8df527f64cf41a3834902da1b9a5f2c5ef0c1e145caf5896112ba134c28c87112bf2275a557c7d3221a48d45f2485385fa198c82e42f9ae360acc3ea86f905f21f6c33a87d3221a1d2c91a82f110a62abc9fd83472ba60d242f7822501be183c30883b90cf55cae1ab8378ae53302c0988a46ae4f16542d8572585fa422ab91c5892c7959be2c7966eab9f1ec4ae787aea42f052c90b42f9808200fc17c56638ade598ab90cc1b2b822c3a9afc5f10c1d083617882f30c2208340a5935ea2070f3488155e982ce57a2b8fc33f03954ff63d584ad27f95c5e2d09716a21f0c3c88795bcae3b12dc612570f85662c8491280c305e20a5c20d82092e3957861c087a0a5a747a43ed87050ce610e425486450a7e12826cdc595051d20fe41f970f2e362abcaf0870b068e0a5c1a482b325a61be4178820905e620fcb8793fb2e362c3c2ca8249246a366c8f485890fb62f9c32481a5148e46e4061971d8ac60a3ab8dc5eb2e155c6616b9626ae2f030c147483f907e5784b8a870b2e270a5c1a3483f907e5c3c54d858923061f4c8868be5a67a256c0b98aa8907f5c3c41f85ed244a0a5c1248d9b0b12160c2c0971317ca5c562bb866324852f965f2852717c55c4e2bb8ec18cc616c2373d4c101be1b9a421c48128ed20fe41f9235225a1c2c1248d9b0b0215dc15992d30e965a0241fc2b325a61d2c37c93fb2e1e256c41f88432bc2184430782f305e21c2c1dc822702960d1c7608348a7030f342b99380ae2305ccb11570f860e0cc42bb85ef0566198caf085c727f61c2c3d78433068e183c14b85170b6216042ca8d9b049229a2b86c39b08fd5c1e2c59706ae170acc29a5309a6121c12b84c6090b361442b83c5891605144e2c78512ae0b163c8e357038a5618242c783930a1d5c0624084ce940f27fc9bf8a06adff136415a86809c5717bc71552afa67e12ac9578752adfb05acb1451c58aea180c8e253ed88664fb2b73c16b09624dba37fc59b0dfd52e68bc92588eef57043bb92b6a67f120c255933ea22b0acc30d81752dce4454a5c56dd8b1e5b729f6d3ed0a6e14f48b556fb84120bc2b7cc6ef058d11862c784609f0317bc7c056f78eca580ab7ad4b319214d06269934124b14e9e9d387c6ade705cc24d55f18492366aad2c20f0e061be417854798aee17fcad24757abe21d5a92ed47924b95bc6886866f26e60c2ab77c5750b5d5b762ba96dcaddb34dca2d56eb86563fc42a99374a57b04c4255816b23964af424d56e98c3a0924b1ec3c92c794ade2f792b6a7db185c3d187a50fa61f1c9f656e7856605d47b5479d8f3a44ac91f53698c020cac9b44e2b886238aab72c0852a695316157824903ea0c44a6282caadc7488436d92b52bb2)))) (q (q (q (ReplayFast.packedGroup 6 0x4eaa592cb9d0c062c942c185e92d412eae5ce85e90c552e763018601182e2e743008603182e277c5d58c4125565a9461a52ab8c0618045d58c4113be305c2e88a5b25562c9caf68fbb02ce05f416c8c35158e4cfc33987d90f562ff48be961b250e12945ea93ab814637e299fce1d2c522ff4b0d8bd4a557180c3008bab18821eb45634bab8c02180c60b8ba98b92190c08a91c0974b0ce432b4b9d82e22e925cac17116dd2e2e0b88ba696e305c44cd4a1f84c20faa4cfcb71143e18bc5d487530cc6267a5bfd0f928c24daa4cfcb9d133e060c785475396fe4aac5b88753143d2dfe5b88a1f16fe2eac3a9c4b1173918be8198b9516e2287c9d58b9d171640cc5ca862f0ea62e2c5b8933f143d40ce8198b7127e2287aae5c3bd074154469258648a7e32e74ade87d3231e44ec4cf4b7f96e2287c9f88b7f095e2e729f8cb71143e4a2c5ca93ab89562e72908c4b11e1705ac7d64ba39d4a068c7b34b718a822e2a3dcc3cd25b515065ce8f0b0f722dc42518541172a2e8c5d5865f254643ac2e484a723da2dfa5d1c541172a3c2c3dc8b71094612a433190ea8f7315045ca84311e16120c2f787b9173a112c1b08369174615ec2ff92a51c561ec48c790f929d612a45bf8bab0cbe4eaa3dcc74f0f7217bc2a092f517291f462b980a30fa13c2e5d4921103a23c2c5b8856f0c5a462ea8887cc9e174e6c7858b7f0a822e543e0876529d62e72785d21123162eac2ce8f0b037a4fc432c5211a3162eac3309210a7e3462c955c6611755491e21c84a7290548462f584cf090251ea903c4a92521462e2a08b95173a45e621c93f08e930f3c2c492da8a832e745c5874929262eac256854123165aaa572c5770c752abe3e9866f273522ae14b82748e932e2c3a48b7f2c362b94a498bab11562ea4456c5f52d4522ae7b980bd0b260f4c45684a31156198c0ed8aae8e9340cc5c58b710a82460c3e9866f0c622ea43318b711716150495587489157198c9594749915613343a484ce9157198c5d4918322f218c23a4cb8b092222ac25f949317561d245b8857909462e745d491b316fe0f4c2c9900f24863dcc20b823f240d1d26a498bab097e1304247848107be484450f8541173a1d245c5843329262eac2f78ba90ade464c3148b7f0f8e1d2cae5860d06d2145c2098ba2a423524c5d58b8b091e12445ce85ef090222ac45684332dc212c45729303223e48442ca8ba917460d842bb85ff23de491ca12561f895a5b023a4cb8b0866267c2f78b712d8212b45bf961f2b960da45d192a50a2e5c54b0c8748ab9717bcae5844aac3f2e2c1b09569089616843a38ae52c2743c48d252abac261304955833121494aae260848f16e22e2c96a8ba306fe4aaab09cb710a82584c5bf8b9d29262eac25696c11715584e26381dd28de22ac4569609071e01dc25285930aee5a34b8a560988ee06e420e55958cbe4a8a2a0c54115ca162c819d49317551506b04942f0a812a1eae895cf2d011506aca821b26862eac2c48b7f01863dcc5b885810a82106c2b19717052e267c8198a86ab2b4d0c5d5858916fe1604aca5609a6862eac2c48b7f0b025824acac2a50186106caca8563046a5c5ab04d343175616245bf80c3115a22acb0481c7083a0e3cb0981dd00ed584e06181db038d58269a18bab0b122dfc061841d027204dc0979343175616245bf80c3115a22ac2c0838f00ee106c153855f0ac6156c8d095952e2e145c10481e908e217a4307961f05ed491e15380768e9317bc219860d0f62463c3a49629089a062492353aba362149c2c993ab2b43107420d83d92a7d4eae2ba92430a624f0a8a8c07b016942361ef9530a10f0f0401d804501d2061283bd0431dbe111c81d50258be21bbc3a593f72c124d7a7a3c3cd0ae6028c1f483af27290c261dc856f0c521f3433a87c10eca1f243998349068e07540eb822d0cfe10e4afe849f27e60c2269dc1ab1e8d2796235841c921f15e42d944f385fa17bcb2f890f13ca13cc28b860f0f6e488469d81152007128c8444d3b932229e459f80a3256a2d842bd85ff1a7602b4010801f2bf534ee6fe86351bf132d695a836928bd13ce4f2890f2cbe454c59a82fd09e6423431a908689e7264465a8cd31a7617fc2bd84f32916187c8018b63204a54c408a901509fe41da812c5ff022a4a8a801c4db2916163c388851322a2096cad0941e9a77522c53c861f16c214643388b63167e15dc26e8207040a01d43888513004e096c9d54cd3a00a18d48014cb583da46045b0851909ca2d8c2bb858f022a41b48e396b493cb243c2f782fd055a279428b8cb5273e4fdc4b381ed03ea46044f04cb5855a17bc37586f30f76184408a8d3b1a6e1a04221969093cb17bc30787b10dda4fdc0f682ad273e259c91b89e10af617fc27a852713ca40944ed4c838c3610cc641868129a604b409594cb196a334c035801d031602ac626490f8bde0454b379683055a243cb0989e6921f114430b890ead0717bc5b293d12bd559be08a85ef05fa59bc5b2889711362d644c8862b21121f1c3e087cb0f9a1d2c3b286b90cea183c308848909162d7c25296831dde064c096946f14215a0e1ef844720da0fd46fe907d031e063406e834f1c3a08b4213566fad060ab408a85ef05fa186c219966f13ce4e7cb7686eaacdf186c2f7966e990710cc30d811d273e) (ReplayFast.packedGroup 6 0xc2631786e70ad21b442f48489175e23144638be1079a573c4d9860f06121842373c4610c022eac3008c1b148e2be413784610c5e10140b68b8d04ae0cd437395b10412140a60dc4610c0212c46094af98c02118457c8bab97ce12b46094af98c022c3c8d287d50e961f5c609878b0c0218bc23084a918162e2cb9046d188c218bc30086d1182612b42548be718160f4c9838c1b0a324f341c091a29247180caf746d18bd2118431785690da2248a4b6d4b92305248e92d916b0c4e2c242c48b0d09522be49838b068da317a42bc8595150d12262c4916a84cf09ac06d826688c32eac36883df08c2186431786010bd2173c2e493ab02da25b432484810912122c24187d70faa1d2c960860f0a464ed44cf8c2d1872248c48f843308f24fc483d9067038a06eca8393fd084d4fc63008c390c5e134c30182d91f762cac56595ef0ada0914b2e8c00a76b19243ea874b0fb619d4368858f25554eae32486d10c5e18043ed86752756145c28c8c1b0b1e5c4c48753ab8faa4cfe3a593238bd2183a98ac16d173d4be63b292f8a4bf497c95b46d197561b4431786010bd2172432487d50fa61be43a5918f0c1e4b0428b8c1b2452082417885c51782490460946d1975618bc30085e90b9e17244b686490902120c3ea86f90e96183c960851725de4ac45ec86d117914bbe2e785c918723094368c6d124512f4e0b68b80943f15b489c446197562f4c31786010b9a11842198a1f0c921f5c3e987db0db6463c33a936f21f212642a483c725de27dc516857923762534aea8a08a5df11845e986490fa6463c9b7925121f22eac301860102d626f4af789ae943f11845d5816d17a6180451086490fa6463c9b7816b134111865d5862f0c0217a432487d50e9611843c68c3888c318045d586490fb619d43ea874b0fae48845e986190c5e134c2e4858f08c230945c58bf725562f3c2b5836926d6287c56052ab8bd240662bc968099332c0c58c930716551ce62c787110a1e082439c4bd3975619243ea87d30df21d2c8c786010c5e17a42e4860f2582145c60d922904120bc417b85c52e524dfc5f3921f18252eae31785e90ad24d9239cc3810e71281e5038a00973b40bc742827120312e2625284c6943f1ccc1e48a1f2e452c2e2a48a1e95ff191c4cf4a438cc24702227c43306d2113a4cec36928be4daa3abc5cf0b9257fc23a44658eae1192398c61905661cc248dd2b5243618a2421c61709a659743e492588e3b10cc2b494828c5f180c31785e9173a1c745858aab02a7054c956471d8c0618bc60786030c5e1c745218843183212c432487db0cea569c4e248438ba2180c317871d1486210c2e48bab0f8244b49b6933d1711210e0b38175272e2e2238ec62f173a180c2e4871d0cb6306238ec16d1712574455583470ae20a5c8c9917d17c518be5d587c121e21f1c3a588430e3a2e74317860312364c348d984a9133a2e2c8d28b1492372eac3e090f110861c74301891a933b469457f491ba34a2c72421cbab0c062e74317871d12361f1c3a587c10eca43c44ce8843171617a497a8c20971717a42e792ee90874c3425884a917a617a42e885cf2bda18444218a4c933b180c5ce871d12361f0487887650ba226745c591b3096228dc61ad5ed17a7059cb01853f23052e2e38e87c121e22e2c5cac58923052e2e3018bf4933b4c34322858917e9246e38e8b9d0c06246c95591b31339246e5ce871d0c062e2c48d8bd30f8e1f5431887c3172a586c61a4bd3890617a498a4b8b973a18bc30185e90b9e4c1ca3b937f172a120428b947f0c611c76317871d16df0454982499d82e22e6a48dc1711725245e2cc947c8e3b180c5c58b6f122e246c31784fd173a17a44ce8335165218ac3e387cd0e9619d43078611068e1224245829d05361c724cecb9d0c0617a44ce4ba9ac5245b43184b6f973a180c2f4899d0c062e2c5ce86030c0217a42e885cd0b962b2495687c10eca04545b782e3175257b412b8167186e58a470e8bd72b0a2ffa5d4cac9255a1f043b287c90ae2185c59483730db627845648b292d122f5c1228c372bde2ffc70e965d031a32625b7c323214a059c2528c371c3a57bc5ff45a98b521592502c3af243918be3178a05173a17a4b5147cf8f9e4dda502cba90c0618bc61f8b9d0bd218ac3e4878b140a12042418c2b0b0e173c2e496ad08e928162f4947b1739195608a85c9238118be301862f0caa2ca408a86030b922e742f4817115c62e94502949112d52c968d795a693bb15e48dd465593ba18bc5ce86030c0217a42e8865517164aec56482d9022a4e643e390890e9616543078517238e129232ac62f0b92167c08a865493bb17a43018b9d0c5e277431786031716167c2e48b8b14b3045432949dd866e0cd44ceca5d29222782317cb2516de2e7430185e913ba2674991862f26ee1f04878965917a526760b8899c93bb2e7430185e9066a29644ee85832d3a258252cc5e914b24c8e9da864694b32964619c1d317f757441a44b6f964a2e7430185e916de18ac3e090f117a7191c6194b6f82e22e7498684b10c0617a45b78a590c4e15c44fa4b6f973a4c3425686030bd217445e986470c4e1f4c2b7932302ce57b45b7961b16f92f4e5ce86030ba22fec317961b257657b45e98ac52bce0b644ee80a31be14aae0b88b7c986b05c450e4c17894a)) (q (ReplayFast.packedGroup 6 0x49643e486db0ad21804af6832906462bdc12182e3094a26c414c81151e223eac0c6826887e7497c32342538e6648842b484d306d20f24b3192b526d60fac0f08b0b0a4601fc0fb86cd04a50c260b6899e85b314643d041eb83d6122c2c5846105b212e425886010bd20c2425d8bf686130fcc0f5848b234a1f4c33787d50e96118416c84b709620c2430186011716309431895ef17890fce0f5848b08c20b64258862f0da212220f5c46105b212e425b84b103d618bc30085e907e62fdc61287570b35122e23082d9097212dc25881eb0c5e17a42e785c915fa2c4c48b8541163d0fce317856905b211842588309097217a447c86ff0a7e0fcc46788d117660da431893ef0f92573cae883490a461ccc811861087e711840f582d9096212dc25c83090bd223e437f85830a7e18bc2b483f306d218c43e495cf24421ccc9b592b507d60f9c01885210a4603743a1875711de122a3a1c9050917487424586108dff460c3e9866f0c625a7454944bbad3a2a7a1f9cbc50eae2f3216cc1eb0c0217a416c8a5507e6280c25d89f284ef120c13b44bb8c5e18040f58a550ad20c242f492ad2d3a189c3e3858914a61d2c51a87572c910fce0a989f285b307ac18484610c5e180c30085cf0b9212b425482d904de162c4b68a3b149e245caf7877685b3118425484ad03d618bc30085e905b228ec5278a090eae150452f42d98c5e17a40b6830908c212a425681eb0c86180c30085d10ad249644b686272b9e1f043e6853f0b02183c30887650cea580c28b848102ce281c1f98a33142a28e437f9317293e4aac16c43f38c5e0c2492c87c10eca25b429f960302ce17a4ae785690c4e118425484ad03d612ec410892307e628a225dc1eb0612190c30186010ba2173c2e48b8b206611d498b949f12460b6616c82e3094a41aa244c1eb08c218bc30085e90b9e172452a8c39096e469428c848918490fce21992590f8e1c8cb2287cd0cea1f24399856906d2246cac0844b0a46553213bc3690c624b9c98e41eb82da18042e8827709760fcc5cf8b211f7657b416c8ac113b207ac5e795e7182d07ae1f984bb0c022e7c13b8b211f761744af6817b05c218bc2f481eb0b3730e42a0c5190a234f1430741eb8c02095c48489070ba217342e5859b03d64634ac143f3897609dc2308601095a12a42a087430a220fcc64c8af487e7118425484ad0c0217442e785cd0b963eecaf68257066a0b64170817b02fa1e34b0d88d717e2300446a859b03d600a41cc918d06be15941f990648f1b2ed45e482f917b1144613b84bb0a821184256860107be14444628b028a231e3418483df0e8609dc25d8541086618bc3008511118a2caa3c6c3df04ee12ec2a08461095218044628b188e874f1c31745418612118425484ad086618bc30085e90b9e17245738b81172e586c5b985110a82146495b92990ef212043a195e108e914462f485cf26fe51dc28b8481253112ee13b83090c5e174425d92590f821d94878878d186a066c43b862f15f2148c2908517061217a421992590f8e1c8cb2287cd0cea1d2c37c86192682118425485cf0b92184415b896d0902122c2c0851104120bdc097803f026611e43528a67239a0a841a348778c5e2be42918519061217a421992590f8e1c8cb2287cd0cea1d2c3e4873308c212b42b48603160221dc308896d2bde14fc57983692a9a0f9a57cc62f148b496499f87c68f1b18bc18492590f8e1d2c23084a9095a17a45228adb15be2e2c3c68540948b18bc18492590f8e1d2c99185190a8217242cd86ad0c5e0c2492c87c70bd210cc39196450f821d943a586f90c324d0423084a9095a066c2e785170a42148c28785110c220adc8a38209042625b4240848b05ee14fc097803f0266580c23c86a502ce2de445291cd0186033c0e381db00ed12ee18485e9097618ac3e387c10e9643c430791830c8e57ac28b85890a822e449bf8b7a8ee3486c31844bb8c5e15a413b819b061211842f488f9148a0da431887c924424ad49b585210a4600c431887c121e21f1c3a586f90f921ccc30891832bd6122c29f858907ce0fac25d80dd0ee1291630088c515e123e637387c70e961b9c3e686750f8243c447c48fb8b025a0247cc5e90c1e460c1a385170b020a5c48746e7a4b218ba13bc62f0da21b9c23084a9095a0c24219858b0336186431784d30c0618042f485cf0b9246943eb87d50fb61b843c586f90e961e9433a860f0c22570415b85170a42148c240848b148a11e447c88fb185a48a410482f702661a948e6829d069a034c13b4a45825e0bdc10492291802134caf78acb17b215b488146e7861217a48d287d50e964bd48d287d50e961be43eb878b0c5e18042f4860f0c22570428b848125dd122657c93cc86130c24244862f0dce11842f492590f8e1f043a590f1234a2c242548b0717161e3458646d1a9724692244ca450dce1b4431785690bd22eac2448a30975729143738461097230cc4d94a458da2118431785e90b9e17244638757148a14649e6864715f30e043ea84750e964bb2522cc11096229123abc5a10b9e1724a3b839b26fe123c24885150eae08d4a8b80bf0839231e4638a41095228fa463c4b1096e301a3a9c1d321dd1b460b683090c5e1b9c2b484610bd21b445c384a9170a573c3138b8b0ea51b463688601118b3eec19a82d92b0d) (ReplayFast.packedGroup 6 0x22c0e6462f801600e401b82ea8c03002c0338039006e0194afb45cb82e228522cdc171143108be11795f48a8316143de450f82e22b82272c17114350e4e2c891c686ab2ddca758b8485eb4cf4170c2b305e606741a441eb8b8a12820f1d2ad235e4752005c00b01f71724521400b801607ac30082f5183d02ee2c79474810f134c50f400b8176021c00581eb0c5e49643e487c724421d2c95a82e125822f6a05dc60103d617a4317800b010e2f74a2592b4810f002c0f5862f0c0217a40438c3d0ad2078c0f580fb0ac615642bc8361022a1ddc2da408781f6158c2bc800b03d618bc2f480bb07260d541b083ff022a021a1c9c1eb0c020e4c60243558ad2078e9f4925881770d5407d85630ab202ec0f584e5022a15e430185cd0b96078c2da949f0f7d1396300825706610d56272835501f6156405d81eb0b9a172c08a843c89cb180493a80fb017607ac31785e909ca1c741c9c1eb0c0218bc1c985790ab218040f581150b6a02ec53092750ac6090c287876b2ca5143e2bc800b03d618bc26986010bd24884b2e84e7165e0d84153875689cb0f3c12184d3095e29842b492590f921e44205811521390d5600581eb0c5e18045228c0481f718bc1aa925901f61f1a1aac60103d602ec53085cd0b96561460283550ed203ee3a580fa872715b45674355aca630f217ac5e90c5e002c92c82e38f8e1d2c30740878ab215e404392870b69078e2e685cb2b0a4fec9448087250d03c63b892b4817705c400581eb0c5e18042e880fb0f6e1ec43dd92210f16463c3378675256a02ec0f186e7022a30f40788b2f2b82310c130c58f2e26574a0f1d259175903ee005932281e3586caf69665180902ee92c8bdc801707ac2f482c30c5e1504171878d10860b8441088e9079a17242c785170a1e1ab491485690c2e134c92c87c90f821d9400595fd181a0e4c41f8a490176025c37f86e90b36084c03b81dd01e102ee171878d0bd218bc0f5854110860b841e6856924b21f2439983e90586208400585c90b1e145c28795fd181a0e4c0f184e511d21ab4914861709a6180c2e886e91562457c89c86551622059c109932f060601dc20680bb1ccd002e317878d0bd207ac2a082e310860b8492c87cd0cea1f1c3a587c90e660b0c41088eb11ce0f342b4852317d2002c1f4954d04c1002e171878d0bd218bc0f5854110860b841e692590f821d9416188210a2e4dfc60693d9093e185c9a080fb252212ac0f183650f8e1d2c47588e70a46148403e8261090e0accb7f800b013f199404f866a84c317a430841e38a8217a431792590f8e1d2c308862f0a8215a4171878d0bd207ac42182e124b21f2439983cd07d6560406e87c70df20b0c41088eb11ce17242c785170a1e0e0491482090a4614840f185c527b219fc0a582f483c715a492c87c90e660f341f5958101ba488427587c10eca185c26983550932127c9a0807d01f6078c33686690d9e1d040fb8261085520862b486170a46148428b84d308660da4318827717521f243e387c12052488439987230eca4dac4869581272a113c225964521f203ec06e807d029e208408f88ff0d364dfc34488d9014a098620582612c79210e29185190a420b0c5ed892b124e3074410c369086615a43188ba90f921f1c81487330e462434ac09395089e112c07d80dd029e4a0a171c62f0a3207ac61d88210f1a0b8c170482183d630523c6c62f0a32145c0f58821182a30ec2c7878c904315e431785190a2e07ac30185c9104230742c7850f293e16cc4218be907a61dda421c3cf0af2145c317851903d6208460e858f0b66150492c87c90f821d94a758c0d0dfe292441fc4af093a05ac4e548218c5e150428c81eb1042164c2c7859518062cb42b48843048a2b32410c51703d61e3608a91c68eef25f43abc5cd0b960ffc3a1d50b227d1bfe0f588e90b92145c91482310b1e1ab4287862f0a8215a430b84d326fe0e4c5f483cf0dd201dc153859a8dd3173c2e48491026e11e232ac3cf0caa454c5c74655abda166e5589139162115260b88bac8a8307ac300862f0a32310c2c78517183e04548e382e317b9122e0da957485c718bc1b481eb0c0204541ef86030b9e1294866961506fa0dfc93484c685c307ac1718bc305c211860b88b7485c70b8431782e308c2122c5b48a270dd20cecae18aec897705c4509448ba60a07ac08a446185c21184245817116d9122e23082e305c207ac31785c924b21f043b29653226e2d9c244c11523d911865dd84890f8e1f043a58461095612bc5dc8b8b175d1226317925905c511861708b690c5e0b8c2b485e9225a1d940ba90f70a9212842e292e285c70b843008bc102e22dca170c1eb0c0217241708bdd1782165c52c42e188c207ac1708a2f0bd252444d842e185c207ac23085e9066a2bdc0a98a9885c307ac2308bc30c022a642448bcb091626c425282e32732579c3e387cd21263834391867505c23e04805818f04c60d2a245c46103d628bc0f5846109162a62244c1eb08c222fc46185cf0b9212245db937f0b320e6ca3b883f078a14540ac823500ee578c3ab8916891307ac2308bc30c5e2f441e78489095e28bc92c82e30f82059cb7b448b936207ac2308bc3164a4e62244c1eb178618bc2b485e925ed118623081eb0ca911862f486e9066e2bb40a98a8e85c7174431781eb1532))) (q (q (ReplayFast.packedGroup 6 0x19ec60b803501ca020c0148c3f0189305e33d924d192e340c3628d11044a010467b802f18aa305c619467b8d8a344464b8d03005e010469c8225249a337c0a68d6719ee356c049827118e609bc33e874103864ae4202842a812733dc33e868f0ab6153c33d8c171ae2350462a944318e6024c65f95e7062a0fec31a8330a49b35ac8f2c4c31ae135f60b0941c99eb039c8a54c1789b6138413193f919e91b1664b8d031a7233dc01791e518e6493462a86c519be356c6b58e67182e33d41378223234e066c0dd84c122a2329c6b495990d1d1b168f28c73249a315464b8d031a72010467b802f029a399c0c78cf5044619f436281d91ab6066c6be819f194e4b0c65f524da3ca31cc11e8c971a0634e40208cf7005e15542ae84db09c21734adb80ed19ea088c6a0958f055232fc13782950102493466f814d033e19f434780b4a49b05840ef93b3066a51641984cff81ee33fa8f2c23d2786356a8d3c16120e134e66b380e301ae037469c8d1099ef0e9c26d84dd19ed43de1da8d6699ef543467b505b88a2137426f845908be35a4ae58d649afb066c6be8c7301d20a0ca808cbf033a452c66f4d7d835e35b26b7c041044e19e269ccc7318aa3496041928699ff053408f4cfba4be06740cf8c6696c701140248294925b06f40ef488399fe220c49681150b5a35f469a492989ba1384118821a923b33ec02485550aba0cd448e8cfa9107220c82d855d0aaa24b449484db09c234d45b18821051e510c49690f723c933ee2f18d6e925333ec69c8b65110624a4496924d234e0c5469251a7959e279c49685550aba178c26d84dd09c21734af68a6103a6469c175913d04020a3c03680712886077c92751a785be151c9349443234e49d60738292a4d315542ae84dd09c20a3c10d806d00e2077c65b925f993e06a4635524d99f60cc4494505b8a2e438269cc2c319f60ccc4944d01806e138426f808b01fe00a2596c315065d2ca6b3c905b129d220e4418cfb14de136c59484dd1659229e0c488a699ff24b469c4cfb925224b4a644c3f838a043a5b1c4dd09c22b3611a821a925324b4690488384de220c19f892d1a49220e441924d0bc615741938e6719f6083c26e84db187e24b4566892916c60cac26e84db041e30fc62185f302a62b32494c1f519e1220e26e84e104de087c4418d01062a33fa441c26f125a1374441820f1252497a926d24d19f5497e8f683451a4949364968d0d09ba083c14c8acc99f71374270826f043e24b467d45498a92307a37dc5870df524b649693dd296d485626d84df0b9a4a8c1be506ba2a6268a6c9cd9319c136766ce83b9076e35fa6ced3e31b1d364e66784ff19d9342e6858d9c992f13742709496925b24b464b81151af9325e64b892d279215542a785b11a2e057464d8d7d89b613748358c18992f4f240b285550a9e325a685cd0b09fe35f2496d3c90aaa153c4968165192f345c2d9492d992e24b26b7d1ed2bd9325e2aa854f279208f42d9492da9c24f244968d8f1b3a35bc64b84471b26307a496d3c91b3a178c26d84e10b9a0804a6393e0910724b41078882a4270b5ca5951ed82f605f48c3446188c22f0a8d1c3c523d531fe8d1818f031631fa8f5c23f10ed479e3379258a36b136c26e82412369479626d84dd159255fc5664d9389b6137408a8d92a36b0f0c2994d93983255fc60e4c9b9b26326a596c56d165e2cb4963862ca34f31246688263199932763708a3898d3327463481a31965468e9268c80a2ef08c48cc514780ce018c1545103822a307a87bcd0d19e2098c62748c3879e230a870c5550a9e16ca86bc4dd09be11b41d050d382aa077a835c519183940ce91e92588183030420d50239ae635941f18c56a01717542f085e30bb617340dd81b725013a766068be9094e3052733c4db09c256da64cc2af0bf609240fa927724aa0b1a61ac55b09b6153c26f840106f930ce66f8c55197e03640a6921298370414a724c1781de58ea46cc8d90fa5300e2f596a28daf1b5c36f4bb386660c8a5d5c54d2b2522d61e19568914f4e9c314489f80ba018424988a31752227c45a88a69753012c8f348b5a92622d45c5d6b10f552c368708ea10812435a580ce9d081e434a57cd0e721b610247524af7a3c2267a2cbc5970c0a1ab2579c3cf25b529668dc91a694a700e4a814a45877a502c2368025073928e612291e4943f15c49dc91a4940f011c025847e940714649eb49118bee24449cf497da55202da4b6c45708b63d9a495c40d2805248e02595529237083c37f8787221a492248bc0a326121e6a486c1c1282d241e90a86fe832704740c949058b0609242b9959091ff58ac3e948f98c3610cc2fe93a091df19bc9a24411879e53ac946841091b3463c37348d5831e37fa468c4392c5d0f6e1ed80c1083d2316254843902e612849699606918712bc24e476d89a615a43b6925890ef137426d85329087584c3e0483f8ce61f648f54821847608023dfc2bf04b60ca23ded50b250d1c761e6871c8f774c2c88847b787aa27721acc575064246ec95d83590ba257ca3c8c00b05da0ba411c932c8f1b3d440d18e888eef39d40d18f3e8ee30bf4b5747578eca43c48da471d893a4e4487746ff8b0a45da374c43909524c02373c3cf2b451b3e09594cb276d19b604280288cd34c4c24e45358b8a16f429a46558392) (ReplayFast.packedGroup 6 0x1604995b30126305c0028c33192e33e464b8e6719dd057607486c4800b30cc0498c4b1b3a0a3c26d84df040635fc00294df02ba316ca048cc502f2539c65640058406313c6ba8c3318e60a3c0498c4b1afe03846c78d9d09b6137ca778c8f005e505433c86870d2e0df41ef83f5000a316a101c09309b6137c63082028d271a4c3a2842a8407024c625828f192a312c6ce8c33189e31cc1478151195230d41018c590cf2015c9018745188e32340ae842d194d32362168c8c98b331cc14781510406015c3a28c58986b30d40494ca99896024c6ce8c33189e31cc147815109b6137c017867900ae480c34b8745000a537c62cc42d18b10016619828f0126063c0538005023e0b0ca6b94b6988f062ca964203805e00c40168203188d31ce64b8c72992b033c49494e3010654ea627cc95012530ce0498c4b195230cc26d84df06fa0fd46274ca989b613841108d35045608046784c339a6a024c695828f01b200b46198d9d192a34a4a0a874109b6137c69c837c994f3234a048cc2992b136ca4f4c8b8482474a625d5c9051d080e6258203189d32264e089c7070a26ca3afc3b5084a1d7c2464c8180be21da63fc151029232b2639c0430082341228dc51b1aed30ce0a88d2c92530384916428f812624a41478c7321c2345c6984c1b82da2662147c28f0986306a494cc1701250a3e147809318d624a48da8cd49253438449494db19a924a66768ce3076e32044948c4901ba4384619814f19aa421c6724c33986633341188ccf008233b4115803109b6137c33c920318fe32cc630954298ff03a43628cda98c30f7c1be49299252548a619ce6721c1306e0498c331835315e27084df008a020c01485e10bc606e40da810e98670f0c2aa854f1865306e2aa854f0b5d0a3e1478c1b012531562a785550b5e30ce8f585b492df36142048d7a8ec305b43f8420d828e08321bccd0b11ed0a3e1bc8761051d24a61fa8ce6851f02c404985550ab61374619855b0aaa02c420c84db012624a41e184dd0a6602c42aa855d047e08d46898d05051e09c44b74929816215542ad8ca9083235ec26d84dd137614644dc476187020de405885550ab610643b080930702136c26f954109ba26ec2aa854f1b2624a42d947618ab60e042aa80b108320de4049876118aa56cc6ca83810baa17846c5847508ae26d23b0c09306f2156c1c085550162106462b95b30baa178423a8bed0ec1315e04983810ab6155405884190baa178426d84df06fa56cc4d983df08ea26d42418cc51b1a316c0d694028ec32fbc4da451b9b16116c65743798126146c1bc876119ce30d626d84df29bd1d866248c7f19b2484c66a43798a3602c404985550ab60de461a95b3195210646458c5729ce2fbc3ad876098af024c0588c351952329c645855b0aaa106462b80932b6632540c68c5b18b232246304c95812656cc6468c95191e32262048c88991732a4ad985d50bc211d262bcc57031a322a654c5550ab613746194ca7812630d466180b119821024660855b0126155420c95b3198a17542f084751996322622b876098e701cca5b43798162024c2aa855b09ba0de4619c41b05dd0de628d80931866136c26f8c7319120f041bc83df198e06b46bb8d8101ae541434987452a25322626d84df06fa0f7c6c58cc7035a35dc6c0942d220a5412639c09318ab03ac61fc3f5015d30ce26d84df29be365260dc4dd080a0bbc3ad451b8162024c2aa855b09ba146c20d82ef0eb61754619866d0bc2137404985550ab602c420d82ef08fe306c61f8d951aee117c6574c3f8aaa156c058841b1b2a32bc0d78a33036e3582619c093186a02c404985550ab6137420d82ef18661d6e3ad8d83081235e2619c0932b66137417785e10baa11d45f68bef0ec3024c26192150ec12fbea568bef08ae11646544bef9aea117c6564bed82aa4e3a3b0c55509b6153c5f68bf10ad217cc31487c924424744273451b8ec200f405880930baa15542ad85e109b613746758c81005e106c67182ef01ae1034670915919ce56cc6728475029e115c5f68bef099e336431a8bf10ad217cc92c87c92442139c28d921c9837136c26f808507ea4ccca9d466d808e04143364c1789b6137caa04761812603fca5b8073024d1d6e206840f1ae5024e0498d6a827b500405240c1877a435a049cc170126322461f8cbf2a3235a487b8d670126322461f8cbf2a3230cc6b8813d0126322466f8c731ada103460d85550ab6106c6b480ff0182034c2ea85e109b61374097847911922fb44668bef0eb652ac2468c55022a0fccac5475b807a1374270875b0ec21a2c34f91cd02660884002821b016a082c6814c3f81263224a738d6d1a4e35a40d08c33194e30fc352872b1ae2359c1da80e11a8218d42528d3987be10b2619c09318663222693c4bf1ae111ee2ea85e1008e012c23d4d11808a4d72680d431227d33de00e943699bf01146804c3f81f2416c0994c33829204f6a738ca6818335b40498c89006e15542ad84dd09be114482d8457194e3594023813d074a03048c34c1b8126322401b81a5034e329c63980471835024e0498d26982f479466f466d89c2137c01a866c846308c414091988d8b0a0ca80467b82c2476a049c111005e17842f184e109be325c68180411a721b146888225249a337c0a68d5b012609bc1388c73008a)) (q (ReplayFast.packedGroup 6 0xae015825110aa15dc12985250bda451c8d287d50e96183c960851710a2163c760425184a60944ae688310056094c43d8251228e0cac42f95f10056094c43d85892e2a21921f4c17310e10946129885b005621ec01b83e910ce198c1288ef887d3094c42d802b10f60194031806700d220c4a5a886704a610dc43981f5006e00e444e4251823a1f9a02cc11d1f0100ae128856f0afa094c015862f24b6219a015c25107be00ac006c059001e003400991c480570944129802b0c621f7441888730fce49643e686750f921ccc05185f30ade5a7481983490a7e1624150829f03aa0fa450283ea8c6318c43d6884a8c63162c128856f0be645aa317c5f7111109462be87ed0da2094445b4415852e1052128c62f04a600e401d86310ad2219c46f84f704a2145c471872da69a191a318c03500764fec318888723262232318c5f725d618c2368c7ed04a600e401d862f0e5a1fe443186d111711fe601c803b0c5e1cb401a803b27f6315c41e9193108d1fb62be82530f5a219a3bac57504a118c61298035007646948c188630b124fec4324251807200ec128462f8af220ea2bec57d0c5e223415689110ff118be2fa825327da0ab4b51885a8afb17d4129857d191e5a8c42f457d8bea5c2a292c855086e212a27dc039007615f427d44418ad217d48144301a222486c88442778ae64762129c7ed060217ac1298277088205b44508c8f18ea2222220c27706021fb492c87c70e96186412984d30a4a17ac30792c10c2257ac28b84410f4a0aac318862f1126222c9bf888d2366221a318c06500ce0c0a220c065006e00ec033844308820c0c7724525aca24442222c8df02e222a213bc7ed0602094c2f592ad0f9a19d43e3874b0df215c4137802b0c1e18441a3862706920ee40a8822d054214941088775007e015a129c7ed060217ac01c803b04a609dc42584f70a2e149c288885084ef0c042b484d310821fb42f5861902e220dc6478833055a5a4c314425390821fb4180861904de15d42bc884b107618c413b80f10f921f1c42285170a321be4428937f2e1220f410481710b1248c4129430186021114442806700ca0c1441d8445100e1fb401a803b108e4fec41e84ad0cc6422a442c807088a1fb4ae6832b02da20da403c855088b1fb440388e5088a22bc7948c6b112911164038445191e2252222c80711ca019403382c3060a0ccc2f787ed0c3200dc01d8444900f0c04403806700ca2214161830503ea00e4800803919a5227608e8ed4910b2274ae688850afe316a44ec7ed18b22214195816d113931662bf8c5918b71fb42f68035007616549fd88870b12460c3ea968f0fb531660059458900f10dc18088df1172201c44795cd06563162403c4370fda237c2f7861900ca00dc01d806705860c1440384459a3e413c2228ee0900f10dc01b803500761ff408e8eef0c6a0ff2180c807060210dc03280670606316c62c8c8f111e212c3fe8037006a028c08e8dac98b70c041b4806700ca0c0c01d866320d90c0621b87ed00ca00e403388df02da2284647888906022104626c1f519a64002403c8e50bde1fb430c8065006e00d401d806718b6323c44a8301100e37cc6d68c4d088b11142239498900f239462d8c8f00ce01941808895192a0f8c01b88071dcd325601b803b100e3b92647c2b90c0132360fa931e98eb0ab4b264c7389a6483a636c57509f531ae19895cc98c73b246ec818d1ee931860d681a91e6d313e73181ab1c650b8615985eb2de24b8437b870d05c12376743963891673dc49d48f2e914b3b2c6ed8f76903b05cca6247ed989e1fb445948159b5e3b140c58eb48fdb313c3f6800f001a061a3f6cc4f0cc21fb44508065001e4a74a10813f11b62074098947111b91fb60328069253a124ca10817100ca003c09f8037006a229440a848302623ab46de8f1f031a1fb262dc171115d31660b888a9086e22ba627cc4f066e4a6c32e936d236e1764300833298af15a42b8884a989f23a462784f2916723a40b888b2989f18048a982b91165312e1b49108886f17fc21b4c49809201142b18557052914361dd972a843305ec16095ec811b0a0414382190a1a023261ac0d72ab130ce9dd800b020129360388075025a049c00595608d8b2664b54899a86fb1ef4ae940c5818a431c20490c0818b103c20690be809f0df402780cf0d8a30cc0628161149a00d462b914a949b345c5264c33800a0d842ad854f07f6548c6c080d718f103161be804f27661b142f184db09c2173406295b705d6128c1998d2084ab00141b08c9a818b1b141be804f006a033c526808318ae4ffc06285d50aaa156c2a784dd09be130412a84172c1a0e8260bd545286d1b161be86c5286d2936a748c6d01ae3452494c5f52b9e183a362c0cf2a8a013a1bec04f02f2338c06b80e318d63494668428f806a138426f8d10809f0df402780dd02f2338c2628d86809f17542f084790d8a0df406880dd02f200141b085550ab6153c1ff8ce3195631d46bf828f1b06105c027428f837a3572027c04f019e0a3c9508cc28d8b0df406e81790baa178c2ed84dd09be1734a9f835d19c601d42aa854f0b5e130c9968d3086fb05e46248c6309863172147c459000a136c07c81ab242e29341b48a2882f305e4a714203aa961e9a0bcc1791a4a24a20bcc0e101be3452049c3ad2399) (q (ReplayFast.packedGroup 6 0x56921afc3d506bd200605680af003a4e0a3efc02d006200cc0178ed31b560fd476847c5a3061f4c886866f0c5616fc3e24771806200bc47144eb867246c224ac1db03ba01da192c90310020c9446d891f109e15cc2b688bb122617fca2c4325864a17bc4704325805a00bc19281970d6a1c8c47084332c890c9646d891f02ce05ac0b98827133e0c944698495124e520419c85d906460cac3b84495864a234c0b9899f11b6247c0168031006612543eb87d524421ccc37784eb272a4fdc48988bb112217fc1958640892b236c48f802d0062192424a971511c20a5cb22884f0e9a1b6c1324325864a249c9fe843311c10c960b9899f02d6209c0b388db123e1f7c19c88e929d623d4303966d114215643b8832491d3236c48f802d006200cc3b592210e6613ac9ca8913117617fcaca48e58c5a45b4a7548e38e461bbcb2285c50595237e2de862a91b7240c47085f5086659143919654917f087410f8075004e0e7a006c00d123922e600691ec916f003480548af801a248a454c00d24ad22860069368873300341cc42bd801a0af20c2c00d030922760069128913300349e74895801a49f2449c00d24fd223e0069280812b003404a488d801a48023cfc00d0f3d222e00691a0911300348c64887801a453a442c00d22a922060069148805300340144077801a01da3c4c96b0532255a392c3e31b7d0e3e57782991521093e107824e86eb16441ba4291a6be201c3d7424f8dfe1e248c241378b26093c8dc80c30ac60a4414a841d054a0a9c1c7872503b604dc0e6487b89a617ec15687a28dfb1bf417b41fd949a01c403a8127025a00940fe837a90eb17d4a48408d8462023240ec5fb103921ce0af8c328823129c208476d8c2e1db2438c53b161521ae2fa9080845f002c11748678c464c82432c03d1869218e2f7935890bf190c5b7444f8bf2113a39dc5850e75216e2b58cb490b315ac4ce48558ad658723f6c1470fd921460c48cfe8f6f137c3db484b81a24542423c00b26552116005931885cf002c17342ed80160bb2174c00b05d1210e0da8976908317e4b71483d8016449241dc617239d20de2bc8be4906717d49f6483188724af2403c5f128b5180e2f8937a85ab180c16a47fd801651323fcc00d078a08fc90045b1aa1248342d847ed81ea047a292c3e30a490e1e0d7814701ea117c1c394d88fcf210c94a47dd833e38fa3c2c1510c211dd687c9461256910f6aeb9289047e164c1e98417087a0efc43b46d186620ccc18b82eb80160baa317c00518a60f8c6ae460188be482a063c0e92592031c1e9827c8be7067409943878d221ca405b8009070d08e611c82db291e50aa2d8c1a703b114561ef835106ed11fe08281c10f090f6e06185a1066a4b3a127c00d0b4218241cd8515049e0f6c10a91a124fa04e423f457d896612e4525452581b2311a27dc3af076e430a27bc02f005a36a2222c27120390fa660c81f507d21bac896945287d330642fd93f686b70ab421b430b9df2063c7034305804200940c342e387620daa162c14b20fd094e0e092c280d3052c0994067a08e586470f40658e0a47a433987cd093e14e43164063ac621c1cb11403b86b654fa01ad0b11c1a0f8c855402b8bea4a3cb01400f8b1e14ac2d7400d84a6003c006803510e500360158253001e217c159800d0ad217cc97183e90fcd003e007802b007620da007c00d001e17ac30082ab2b520c2a01dc299001a00e62b8923d0c5900d601c803b1ce2003a015cc8f001d00360078c8f006a22bc129887b049a018c0158931001e003448a91710e0617b42924063806a00ac4988661006a00ac498800f001613ec03480670fba00d401589310af2094c2c891470b6100de1f190ac8023158c1ff400f806a003c44a85eb00220b8c00780350c562252008c00f0a2e00dc447802b1132094c00880670a321114449400f8056094c032806300ce01a4182800f11020b1428b8037123215f442c44538872127a162c035005624c42fb802b006a24c49e8860e806f00e401d9410801f019c032830509ee019c034800f09c618bc007803900761984913400f807200ec0079411001e17dc30b8591006e00e43309493238e401469b8eef11e222e416291010f8e1d2c3d290fb08a6422a007c06700d21984a49800f0c5f14cc009c6051485003e01b8eef007641b4032800f002601a43ba84930742420c223813f25e6236a27bc03504a600e401d887b0c5e24542ba877509ee248428b92388c5f019c03283050c5d14963a58035258224846f585248c5f198401a825310f6004403382171ffa4c14490457d84a600e414c81f5228e3ffa292c2530022019c222c217204110de2fd9370818b03147488e93080e3a3a01ac4370c4a00ac032806300ce01a4331862f12321ff42be94931172237c4788493090600d40518524806b10dc46f8037006a36cc08e888f29121112317c62f04a600ac44088710bda15f4a49886310ce21aca5484330906181494c851910e918be12991470cc610dc03380690c5e0a642bb86d10a66163c2da454b8c36152a368c02b0b62164442c46318cc64c12317c663086e019c034862f094618c42bb86d10b2216c43eed3050a651b4601588bf06d223a2318c663007640ea317c66300ca019c2bb863b00160c14813457d8946494a128c18d1f0900ae01587ad04a1) (ReplayFast.packedGroup 6 0x3a6a6b0cf25034a3eb2688cd11031606246d64d5f9f563c440c68e1e9abb08f4932478d8f1a3f726adc18f1bd90afe0be82bf005134d669a8fe09a9b3fcc70c818f1e19344e4a18171127933ee0c48f9a98d333ec6344c5b81be316a639c18f1b9910a62148c72999f0a0c8b04c7d8bb2043a4cece5b199e067c0ce8e3c914b31f445247dd9a2626743ee9262888b111481a4d41acea0cc269ccedf03123e1269bcfa9033a3d8a69ace0b031e3bf2008c553002134be7ec8e0303163e5a0f4d13d03d20baa32ac655030e0722696c54f0ab60fea695c25d0051336618a8330990f321c66c4d29857a0ba2693c3210051345603a8d149a470aec1754d1580e2124a689c99d1e4133b667690e298fb499c75d818b1b6925be4b78c7c9a2337040c78eb29a1708fc4914445888a3a2a682cef303123e4a681c0772a2e49848d4818699ff0ce40e64cf9877a0e8a677d525039933b61d983ad217d336e0ac952481b3036466d4ce1844208746274cdf808200fc79340d981be036266dc0d901c6036c6eb4c75807e31d266ac41d077a331227dc3a909f5334e070803f02925564aa7465b81ca020c32d93fe996700fc6594ccf9c9a068c78e4ccd834e38c2662c59d1987106c660c41d07b20e8265fc40f20dd10a606f842898e731cc2144cb5833a06947d04c7381c631ca659c041007a38d263ac03d1c7d30d661a8c74995b2aac7744ca981ba03846ef4923808a248a653cf851bda149481d4c35986a067c0ce8e22986b3aa40d48e26916722cc61a42e5846e08f41724c979ce6541481e40d9992e03640708de8992f373c06e8fbc9907320c72980d11b9d325602280e500ed10a69f384291cdd323e11b823d05d5320e06c80d31b4131660a68c5898eb389475881a31d4d31ce06a8e5e98d7012c1dd807698c303e40d594cc98b7035406d8d9e827b04f4a93465b8cb6032262cc14f028e3cca62bc14902a23ab2049c0430125314e2a7855b07fd313e627822d044a404a627d00d044e40aa623c16d13411a9e0ac88ae84db116c13686a7071920566e98814986b3c6c7b881a31c9522ce459819f033a38ea619c18b031236e253bcbe514ee06740d08e40870f103c1c34be597ca29dc6274be59c8a3c540d78f7896df06f49d74b638752101c1c34b0ba1ca387c1f190cc95932be420684071d3109461288dec85570aac2ec8a4322a50b3e0b889b285570ae458589a105860aac2e894590cc615dc56489930c7a265c4d182d3059e17bc7778d37133657e495896c50dee12a410682f296170ae456489a30556265c419899a959319842ec91c0958f10e495f94ea958b17f49c9449b887212ac24d4abd8752547a55ac1e703fd2aae0a781511d852a861dc81510cfd2a561fa9406950b0ebcb218424918b20fc4624a77833e3182535c43126ad26b695189ac949b3adc7b8818f1b89281625490f893eb3f8c77f81891f3d07a60f4821a933b04bc931819d0346393a4bbc54f0c7525865948a229263578c4544927831a062c763492381d201da490ce1b1f520634787491f887210cc553491d8bf217f45b04915a9fa12c425c89b68f1f12a425689b48ef71e3c7e946778cee1dea489ce051dee063c7ed477f886e1dfc88443e996a62ac41f48b8e8a9b154c2a68b62920700cc018802d1bc123560b986e690935454a8b8186903b3c8c0d18e508a9709242b9854a8dfb083c57146cf89320f3424d899302d6284a17bc11d103904ee55e86cf158e212454282f702761bf456446cf90922a1448988d502ce258455586cf09462af454a89152c511b3e4b08aab023a0b0c4248a8505ee235418e83150d9e3bd246ac96111aa2b1c4248a851206244e47a8a7692072354563890309462af455582c30bfa0ab49d186eb05fa320a481cabd155610cc09d8ac911aa2b1c4248a850c32244c53b811d12065bd4697491380160ae4195957691ab04ec5648abd10922a1417b86fd955617d4abe91b313ea2a8419a95ef0df921360e99510909304ec0b68ac88f1f235477846fd94d61f9c54a44fda35a3d5a17bcabd12c22aac17b8a77055a348c47c42f792c20bdc09d8ac91092213447a8ac709fa17acae883470692075406f8abd0dd2573c30789130c2113f62f7813b15921f3c43a96a32ba20d1c2c489f514d60a5c8be8aa085ef04ec564816d150904ee33082f6819b09bc27e820f266a39ac95c80cd01963dfc00e806b01ce04ec7db819d1e750bde17b8a85260a2b148d886fd13ea0cec88a8a6a8dfb37d44b042f7a39229ac32186fd15424a2c17b8abc8dfb472453586fd09d627d237ed305158a083c8de8ab50dfe04c437e878e92334be43a349158ed2119637793a285ef2ad456486610b3a10e49828659158a0ce42c3820f13ea12ac098846505ee0e0437b929f231e4a1454a491387722446116867e920717f4a7848f58cc652223abc4b1032605ac3ab86b091e30ab430d84390f4704c43d186f7271923a61b4929726d5238e8af80b522791e6611d824105d51b9697c87c08dc70abc63940b58a4e551a003c0d50dca1b8c366868b0f32001c05a48e18aee164432e85ae91bf00b406d91cc91b70374aa142e7846e0b9a469c1730f350c362e2830c9177357c70e48a19ee653b4b1f406582e60192448c61f0b1e46aa032cd4d23d201943e688de909f4484a9348278c36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4425247879fba381c0c58f9a8a9315bc0b685488adf15bc33085eb0c561f1c3e6874b0cea577237ec661260a46c42638c73099900466cf8f732b0a4464a2180108cef05c45dc456f8cee454c03285930dfa2ba4061961b17562dd42b785eb0c521f1cb4787cc8dfb19dc8a9939b0f9a19d49988a8a8cef01942c9816d0dfa030c5d586768dfb17ac37e96a315bd1bf637496a315c119de2f58a868a0b17ac30641eb849219dc72c406583d61984a10930500ca1bf45cb8b8115ce267c2c28385041e141446887868dfb1bf458c911518591bf664191151d810196330930528421bf40328adf0bd6054c54040658bd6019488a8b1302e63b22032cc2300ca2c5a37ec661260a50842c8883f08aa267c46294eb0b0a0e143b586730f161f2c28291dd24b21bf428b96ee918b2b6c37f91c71a224e6a41fc45515c217ac0a98a828dff2b6c5b385870dae29f222ac5eb08a907ae76a81eb1d8630c20f5d31503d62e5c3a48b8088230e1426a8439243e104475b876b0162090c3c586ff052907ae98a817323ea23145f88589079e20fc0f58db0918b47d44624ed5a2a63b9c77291791da93b9e5d08b991d8a2e0a772cb9116f63b662598aae8b8717042e18f6b093d3b566eb8b789da70da4420874d10c53b460b88bc2955f2abc88e4ecb82e22fa2760cb211d822c0a641cc01190630e4595843902e6129c9c34ec985664b82483c20f120d115615984552af13b1e48d8b089d8b53ac33987cb27353b0e6028bad187a3b0637b876f23d258c2468d18f29d62e7a37bc4a711a11156898937308aa1bdc1794ebf8b0e1b5a75dd3fb2232367a186c173061a589241dc439094e487c33996d68a8717dc314883b0f82150c8eb4eb7879e45cca754eb5801a086419a89dd064231244444eb381ae56249f24eada2564902753d0a11ea2116485346d7ad121b5c9a748d182e62342688c51724b9084624284590421229e45383488dff082437f4cef9a2233ba1f7c0af227e0fe41f7857901120fea743ce8718653a662f5947f27353a4e12b82a89d2308544454e8f855a58b267dcef919f63f72743c8a50c6a20526eacee103123e1a6e8d2711f8536c6a588644949b4de4b669688924f29344938dd5031236c2677cec31ba206347b641cb99de072a2abc5510aae16ba6ffcf911de206346ff4e719db247ca737cf6f03563cb2726ce4d1fc939ae7298f709ccb15dc1a14e6398ae31647644c53800a0d846294e5f8a6214bc03b4e5d8aa2155c2d94e5b87720ed48714cb197de17cc6584e4d9c9a32d665a8f1a823f053c08f4e5383563cba728c043007a3972726c19d1ea904f603d813c9c9750bc1004e47a2f2306a722c3cf28c53906a458ab52b61166e2cd8a3e9c7b593c9434e3b8bd64d9271ad4470c1d1b8e2f6860e8c3b18743714e33942e28741b48a12993b32743eb4e31846e565a3b3c3cf0ece1eaa716c9490a32252a711c5510aae16d270fc16d144110662c9841925113876a2180ad0112106a674d153174133267898e21031e3fea62fccc919d2062c62f4e0d9f5a38840c68f129bbb3bfc7cf818d1c1936de92591a48177182405d4d879b0e3b346ee818d1ef1361e6c38ebd031636da6c3c18f0312372a4f2c9e51b0d34ae08787bf1a560ca270ccf632cc23ea270acf171c8e068c7b64e0b878a16ca676d315187913ee27d8cec9c0b0f142db4df58a5a4dfa6edc5791bb51066abd841890670ab44194df38866482245dc173117524161e689049bd30a9415380769bc3073418a81c69bbf15e4adf4ddb880616d26ecc3951b3d375e8c8862b0f8243c43d54dd3849251a26e7c2eb0665356e6ad8eee9b8b0f5c064428584f60a142b242038752080a6dfcf031c2206347d1425184a23b7a6dec9bf02da26522d8c0810b61356e0c78dfc999b356c76f4be583123b9a53bc88b27d5207653b8be5103a06946664db587a649e26cece13031e3c126b4cf09031e38522f9c0f90be534e690c841c99bb367466e4ba39ad234e45d14daf929e05b449e45b181c216c245bc1bd116d0afe0bd82be995b05346564a7782ce29da6d6c61b1f39122632184889b57164ca5e47718bfa1dc22f9c1490be515f6256857c9b43051ca1d4d6d81d635b262bc14d18ad224626e88909b3f164c94f48a78bee229a1acc4db06b11ce630487389b3b358c0d08cbc9b27062c62e4d8f839a5804082802892ef17344bb4d8d8c5a17d4b6d495582da2552427ce1f1e223a8c7b2884f0f4d361e20e84671b0b156c2aa841a917311bc0e643178c460c5c45c85e69b0743947888ea321b2411c7b290eb01aa2d8a3b0c761101d35ee8a98a8a8f1f35ec3c789b7096627326bdc9d313b6129c4df4d79808e071c3f04d759dea3f640c48f969ae738b46d3818d1c9d34de6b98d37034206947904d739eee3cd40d58ff69ac335847bd8f3903563fea6b0cd61033a06847b34d719ff2387c0c58faa9adb530ca1b440f881e434269cc1a7034a390a580cac912812be669c8fc295932b245808af89ad7035c0718e729ad33ce47fd81af1cc9333e667929b22c1359e06d80dd2081195e6b3865686170c2c7ee4cd599aa05941744cd585d24b141764c73837a3352619d245186631cc75f4ba586722e946b3c6590bb24e2255ec4071579320e60083cf1871316e62d8c829acb0c1c0bb440f881e) (ReplayFast.packedGroup 6 0x2f2c87782bf83a2592c26742b1857257b40b3800d1d8a0ac433987cb0f690ac621c8542805700448bc8dd7057257b40b38a9d0ae2142429f802b17bd09a60088097051a0ccc15f409784c20a34158800b0da6025c1e7826916362aec2c682450ae21e4c3b687c918561b6c6d68ee3185d09a67628097954a1e4c5828bf3154a091414c85710f921f1c36d87230e9609a424480970bd615e441d8deb0aad20ee1ff836110c62fa23dac79315491b4e8bc8dd715f6287c54e42b184c21b4c3da8b590bee066c9cd87c70dde1be43a582b12746241a3dac7b51d8a2d2a3dac83b268a1f1c3a595eb17d11b4e13091791bae2d0c3da8afa86b31f2c2fb935b0a6e1b4a130c28d00220d6461e8bf7184a233c15c8261066a57b40be88d90b2a574c14b91f7230923665608bcf015a449a467cc3d23ea098419a83332129098661e8c2517ee47d459093790fb619d41278c39119e09845e748cf987a2934560435986b22b0c60a93990f8e1d2c2fa92f5184d10062bc840091972ac42fa92f48dcb1d2c97a443b86663ad215fc335212d0a3600882bf051a10ec37291028f3b129c30d858508211b968fa86e50e921e72464c8d923ea19223cec5890c8a1f4c8c796ab18151b968fa82b917e22a8c2a585bfabda059c5f8843923ea5ada2a5c4392e0e2c0c91f824505321f5c3e987db0db6463c33a834b093214e4134818b0f3910ee146843b022a1a9c7628c0c8a87114cb1183c713ba2eda21dc28d00220afc15c819b1bae45e454e85710f261f1c3e086f90e961d9450f8afb2bda059c2f585090a7e127c01585c508761844480860e8a13375c8bc848715390a3615f80110a1230f45fb8c25230a1f543ed86f90e9619d42a18257066a16542a58579068e5a0414b85bf2df60a322a5c2b92bda0cd456091f5179e579c0518e0e8a872b043d68b208a1323141acc3591db2162455984878bd65a721accbeb153e287c3c985eb0f8e1f043e686f90e9643c433a8359119e0d1c308864905420a7c243821086b32a7c1a7c5eb0ae2189a15fc0110a12186c19982bf069e30c45b28c0508720ab417e85f11a3e4b34a75434f922647d4164833315461eb447e8b02857f0ccc0088509069e0afc53c8b4b16b215c447242bf869e17dc9a287c70f821bbc3b2854329d6152c55d82ad02a610dc58d8c2b066a59a495d8359057d150e2fb8aa517e615c421c854302a6059cb348b04869f375c1a78a7316861e4c21c84a90dc90d3e6eb85f7268a1ba43e387c10f961f3446588c9153a1bbc3a587650d7219d42b882ad10665a74453853f069d244e5ab874916910b261e782ad0c9254443ea87d30dde463c24c85bd059206243734907855a4d7c30889018772485c179434f893e17149af90fb058e0b241dc822b023219fc0eb819501b60d3a284c3330a122b0461e87ad11fa2c82284c8c5120216244838a7516aa15c428449078b1217dc47791852d3a2aca477c8ef0fa5240654f8a1f15fa23f619a88d185fa4132462c11518291ed62fb96a28d4f04545f445a1890637ca2a5c8cd11fa375c480450989664352008c01100c615bc1bec7b500c60044468837d0b42004403187b511a20df42848a8116d6028c2bb9715201e2e1428b823f016a2e44154885b018646e42a58b928b432e845c78a8b16ea028c2bb9715201e145c11f80b510b60aa45d380c32372152e876852f19811426468801100c61ed430f837d0a96030c2d08e1d0aee5c54807841d175246e46c282a7054a00ec1df84950a12133c26688730d4e448c9e0800b0c6e2314254891291a3198c00848c59666582c5c347b580c600442b791528dff05c4603456f8cbe50842a5c5772e2a403c05a847c8a83092472c86d50eca44b43da437d92160cb431f4065879a01942a54355a26a30da05ad4f528c9018e0088063016a197ca109305133e1504a5485c92b2a0d5437f858506fa2b7c5b586d715010d565c28b7715ba241c1aa45418cbe4c144cf942116f62b842c294a90b9256545b686d715050df61c284a709062b1a05ac06300220df45c18b99171e198c5d084a724a21da439187551f02218c96b811d06c20e1459a899f0016242c05a8b7525be2e9a1bec06300220df42a0856f17162de22ddc5bb2d55217e2ff938518d915be008806306fa15043a486190cc6217c251890b16620474156856e90bf15dc254843316ce5af49208b7d0a921da22a0c37d170a1d245bb437d97222dec30f84b3170e10c42bb866310be128c96a8977106e2e6c2418541133e163c1be485f88622db42f78483230a1f54391874b089618341b083690a2e4a945cd46f7879e0f345b340638022454c32f942100c605c437b483fa8d65a2237bd305107e05cc99e87050ce61bdc58391151811018e0b88bdf17c252a421c817300c61724aca8bae907f2c24603891b182118ee2bb86630c75170e25685bb8ce61f6488e456f890647ec64893bb1b111526391874b0bfe38aa244caa52d122eda032c5bb0b850046032856f0a9220fc3108b8d0912217c008483f8ade15240328bad107e586c5b98b97173e10e425492410ce61f645cb8b9f0952192241fc56f0a922e5c5d6806515ce2e34218883f1b3e2e7c1c08483095245bc8d2483f95ce2eb45cb8b8d0b162dcc5cf84a92d811bf60b980628a93152403286210026290c008c6fd0baa)) (q (ReplayFast.packedGroup 6 0xf34502876b0ed21ccc391874b04ee120c71590fb168d114e5d7844181460bf46fe443b951a2a6c5398a9d079a17c4241811d095237ca210cb4517c2582c5f5441189e62fa21ecca912d822a9a1e5c3cf0c363a745e18c0d183a15cc2c2819116220cd42ca8410874355c4a7a84c6815b02b405796192da6008400f806f00da16dc2c795fb0a650e5e331802a87234b941fd83d722b601bc89f43559dd63f340c78df8816b2b0c5af8bd106aa305201cc0110056198c01c80b503ba0dce2bb85932e2a11f42d740b5802200ac33180390056198c2bb85932e2a16bc26780b51f7208fc1e288a886b337bcad68fc485ff13cc60a42bf914a0c54935402b801a00ac15ac011051b0ce4134c6612a3908461e681918ae613541228587107d04468d2916924450036008802b0496003415c800b175200d41468269056a084415f8219018645f41ed82a52bda00e48dc841d17560a5c2d6820902ce0f64445821503ca0e8427a80730396345c0e881e902220bfc0c88bd90a062f520c8c0a303221ae4389834685ff2ae456084a92a210afe58c8a6d15ea2c8405184a91c1d0ad65678bdd01460ad4597910300710ad613782991bce40fc6f8426980160a3419a826904222c6457a8b21095210e47568648851b00d42c983d30af2367c75d93fb072e0e441bd941f0a520d62108c58b0f5a08445604269866a30c45978acf26621c3c3a595eb183d084655c87b9152d00d62c994431ee63872006c02b0022003401a8039042209a41469179162a17acae790332bb21b8a146ca690bd61e4cae887c706921d2c15f4269a34a287c3e991e7027508462c984130aea43b4298852f24860d647dc8d0b198100d6006802b002200d401cc0c307b646e420e914d0aad00d601a8b1b14de17ac3c987c70dca09a201ac00d04d217d4476828d26ee1f1c3a585f5119615c41b981e303a2063c26784811b190036008824b057200ac3118ba90422003410c8335018645f41ed961b054e02a4af691b9083a0a5c0b383c707b2222c10a860b074244644228073085e072c26182ff007200d4549421180560ad42c9821122f2300c434886d14ce17ac3c995cf2ba218443079681068e0d241dc822d0af215d4150838f03aa19fc2208b148423164c1e58a69162621bc2f587932ba20d1c2b886270f8e1f04150829f06921be43a590f103aa184410886488797162c8d287d50fb61d2c33a85eb2d02159c8b542b58022092c15c800b0056220c08a8ba904d20864061917d07b657b48dc841d0b5a059c1e3888b070208540f2860b2ace211421782b505ff52149cd42b59876280c61b42699622065c558424b849600ac00882b504d20bfc58c87ad15710bfe17e82ff0c322b5459085f1055a10e425486491a664b4217fc2fd0f5a2b04254833320b10ad612584f3183d09a65d4821907b60bfc15a424b849609a21acca59083509a617e833320b9092e134802b00220ad4125835922f217ac31596a30f822c5c878864686b30ad42c9835915a62d742f595d10e5a189c1a385170ace59fa1acc2b506b217dc1e588ef0c8d0f2e5e687e7163d0ad619a917d07b60ccc15290fd2575092e015826906b2231415a824b15ae17ac0a98a7884974d143e385f70872185c12582ad2691092e5ed83cd04950d667b994431d7509ce10782ad04e509a60158011175209a410c83db05ff3a448dc4269802200ac17e840504d20ad42f583330c561f1c3e6874b0cea5a8c434886d0c1e18441a39053069208b49f942b796261eb455942b596b22c6c2fb828d82a62aea134c2fd17520ccc82c9057098612fc7e2905508b2115c79f905129460e5c77081891f0e05ec0be81c11a4d098614b8e5c849710e430b85f7055a4d141ac87c70f9a19cc3d2867508a614dc45341f1812e0042015c011012e00aa0cbc5eb02a5025e19c80878cc246c2015c011051a0984015808704320cd404b8c31180a24d421c83cf094e09a415c95ed159e059c0be84a10ed648843c58595032e2f743db91c70052145c8ee8c430a4e379417f8c40832f16546188439180a129c1e784a10ede1aec3b586db0e661da41618933125e186c05185730fa21c747a3879d032e10840ea8c4321da310426992df0bda0f2c3d282b7056a048c34a869b0cca473412581f1221509a619a843b04ae2f7456783332cea028caf440978022021c0158261012e0ae4af6816704d223245f84269810e0044130802b04d2025a17fc1ed0ada17b42744269857257b40b391f50872391415c85be812f00ac1308011010e0cd404b8ab906663ad4a3996cb1791025e21c93fd066a0ccc5518eb528e65b2c5da408780560984146801104d2025c6188c0529d6301459784a7079e186c3b587690eaa2b3c0438c4121da310c1c292d7183d025eb83809717e22c6455c82ff0ada4ff4614842f280a43b43054097ae0e47d4579809684d300ac130826918623014a758769094e10e45b2861b05fa34cc3014269805609841348bf116ae47d416442ff848a0f3c30d93fd0b820bfc3d5426984c200ac1468268856304742d04269ae0e47d457984390c362d2458193790faa1f4c37c9231041e21ec60090ed17f9025e2a58aa2805709841468011012e09a401582b127360ae4af68bf30b2a059c1e787c70f821f2c3a587650d72127c2de84891bd6471a244cabb02ce) (ReplayFast.packedGroup 6 0x16ac2d38663026a188c06c8333190d04d6197813481b303b406c41bf8062528c8918fb902590366158962080e31a8c03440318cc600c201ec12d025601acaa2403985922cba018c33300620bf482b40318cc612940188635066500c601c80310986532c17e8358807300c401e85a30af20f7c01583f107ea02142618039008e04e40df81c10cda0bf4ac684290bd20c841af9571005201bc03683510a66138c82c90531cea413c2068a84807300c4015803d0b4612fc2c28477009601c401c957080e3188c2e9848880730fd42bc806f00da016c43b83f9043a182418f93c0806300f426184bf056e0bf401894a319dd00c63318579066600ac23b83bf05fa03641ef8815007204ac0968609004a008c0388145073e2b3429984052c6e13c41cb839104463ecc0188cdf2c223f5215bc4c30cc60ccc15b94a305fa04d215bd443038d087655a9428807b130c15b8ddf0056087433184bf121e532c2ca858f007a16fc210847703820ccc3bd403d87be0fd468483b305fa459c45f84290a1233843ef8477007a070402b8745085a418218fc31f112508761e48663121e16542c7821d29460ccc40a44219bbe15e4ab682ee8793377c2bc85b30b2a3424214858f07ea0adc1ef84bf038e16ec1d99435281a22fc3ef8ce10a1200f433e8741085a150a15bc4c3093e528c01587111bbe0f7c1e481bf038212fc17e8509189e0adc2df82ef20ce418c83083b509ee14fcac58df0856f198c24f83c9037e528c1ef83f5066612fc1d982fd189e1424214850320a610b415b91f8879315e430b849f29460bf46778663097e127ca5182fd1bbe0f7c0cd83f51a120ecc19984210791127e2bc849f0c2f16542d9449f898600ac3888ddf07be087433184bf299611dc24f82ef0b7e0ecc68484291966073417e8b2d189e414c21687411dc200bc33e421d8af2377c01581c71a12087425f84768c0711dc23c8609073d17a631196848b7f15e472e83fe893f315c24f42239f5e3ed41118fb089ef394462d84f71fd63cc421345bba946532c0e345a1881a48722c6c3b518c10b0621f82c1021d16162e485cf08f1159e06b84f5881a4f9212fce0304be3e5a233c46b08cd103e2078407081a3a5224fcc591cc6052c75443b389ea127c86f83b32189152e2a58db303163ae22a5c18f0312371a27ac3b509e9150e7c48be51f9114fe6d18e29031e3952284ccad15563f2a10ec2ef0a120ffc037927a803f087c10e801f00da032229bc895113a31f401443979fae0e5c7ca45299d962e0a284d6371b8a0ffa281c02f1dc11226042848889eb0ebc1db90ca894350348b3917a893f0ec41dc90c8891350bc44c8139030d0d7e0bd96010642363c44a839906bd10866ea96771cae3dbc2068eb2879334147ea43a19d563c640c68dba872f062c7004391893e3e1a1adcb0f02e22b9a01ec043007a39e215bc041007a39a209acf871dc206247e24039825a04ac9dd8134805700ac01c84eb00210ac6076930f07f1097e0c68ef484970bf47e240b5974a0042015c0390cbe00aa033ceef1f1e06346fe40598d22549a01cc24b072e019c31f837d007244cc02c82b1016901661cb80670c7e44cc1be803900b215dc31e85d12cae097c15b8b4316762d342c4961e856f1d242548b3716824b7c5a3425f856e381a02cc39700ce18fc899837d007215dc31e85d10bd2595c1c8805904be381c1ad80a3095a2ec21adce0701462ec42dd8bb884bf2f1412f835a80b301643a484a9087212241e4405986b610842c484b300b24d84322439187420e4224fc18b1bdd09ce2c3827288fb0abca36941a88a7475487991a4889b2acc0518bc4887705c46084411a4920fae8f1939a87b318642c58245232d0bfe0b68b90859305b457342b7967a028c53a40ad85fa4012033c02b072e02b4008803905fe019c15b8b8b05925a5c5a142c9895243aa15bc2b725aa18ec2f483c9095a1d2416443c98c322d045ef8be308720d8a15bd2d5123e04ec26982b727fa29cc15688f887430f6421d42b78bda2a6c5538589095a38d43dc85170a322a3cb828aac80cf4b541c8835b0792019c95185d1106e0e84af682b7230a0f2e3ea874b2bd5019e1c8835b00ce2f145aa825fa26a3082033d697167a2d6c05186711da6097c03343c986b62fd45a28beb03ea17b408e95eb0c660b321adcb4f180e2f8460784b3223a1f54377835a872329d454f8aa9156617f424184b31272447217fc011005600e41cb80ad25aa066c17f82b107be15fc41b944307220e8417e90731f1641e473e83a908123aca158c2b107962aec5588a990276129c96f42b197fe2d2c5db8aa5226a2fa2056c02b00220e5c01c84a30c7218dc056841105620f242568749223a1f4c8c796ab05930b245a643d9895a16243a483d887930fac22683c9056e2f145aa8219014604740958db88793120c8c287d70faa1ccc391874b1c5643ec59e8b5b079209da226cc07177612cc0518e2087d729d4554960b15650ac620883eb05620f2e279861b27a62d4c60683cb27b243b41b18c1885630f3c9e98abb156229e425382b087d74f4c5618b5f184e2f4460a80b5090604749ec83c9014615cc226874d0ea21ccc37983eb06c2217a208c411084210ec229847d17622d0c051811d1bfa52cc6dc447d886612a423e8b370913047448c8f8088fb))) (q (q (ReplayFast.packedGroup 6 0x383a137c115139508ee08a8a48800b0ebc00241ff847607fa136d4930add04462c5811084ab2ea453b413d8342394a068c0d1027905e6a8a8d02818301146bc40b9875609b204ac4b514d501062fc88e8800b0f8c06e952f240a10b2000c041000a0d840008d97012a34b406040958172131404a40c18082030462e8179008209520bcc0411b1600146498447051e0f8c6c04001808200141b083171a5a02e402080051b160ec40608c5d1b020f8c06e842d0e821cfc38f920302f20004a978c9300fa56d46634179808203040bc82559a96484c69841798082362c0028c930c2e111c0a780410b9a137426d863b09be2efc5de8bc10bda15a431487c90f1605e41c0953f05b2524c44141798082362c05c80051aee0d4ca4e845117da146a060d3b30173010400283611a5a095426e84df19ce36040bc8317099a365405c83bd01820e7c65784051b0a05240d2826f03b2548c2a59519093d09be00283af02f208c6363872b085502e60208d951b2e00146c083af0aaa153c6bb8353080e19842d9842b0912220c3a0873d09fe1c5c3458d072aba45dc11884b704de02e463c43178082136c26e83c52a1a34c2147c4db09ba533a12ac041099102566cc8041812a130404a8041098611ec2c2804b0092011c26e8bef06f102562aa8041008a156c025841f0bc217545038585008e136c26e8095097e2fbc47988f7119a14644b74095808217842ea8a0700ba018424984ce8083010425f85550a9e02548d185ae812b15542a79424808317542aa85e10a9e173402084a306ba130c31e865311061b4c07786e320e2025409694e7065611e41be85af047e22045f78c1a812b153c2e6863d276615542ea86530da61b8c838800506c2178426e84df012a06cc18b81b504aa11e41be8d85134a0e946449022812b4ecc1478155012a1b4c83888b704aa18bc4d2409582aa4ecc2ae85e30da641c445b81b90652025409c8010851f15542ea854f0b9a18f49d985e10bc6176c44780e70da6399c14785af065a08fc3d482a886bb0104176c663099d0a3e2f185a305d5043e0dc854680831b94087804109863552087c04101d6130c2ae8205021e19b40aa81df03763502102c0eb182d043e087958f0da5043e2f085d508f2155432988830cfe00142f184dd09be043c1478d85074a2fbc102875b0c6e31dc6338c65001a03d42238762840b00141b08c9b17bd0106372820529ce0814a5580410bc2175423c85e30aba0c9c26e84df288631a46c281c7074a2fbc4a28a4b143205cc65d42058082081469085e309b61384adb82ed05f9081602090e127923482027c3e30859010637284cf0b5252ac0208d2529ce18ca020d4e7040a484c40085e10baa11e431a86710aaa153c31980410cb64ffc68481c9001a16cc144804e80830f7c2f085d508f218d433886a30cfe001401985550bc6176c26e85cd080a4a7c1ae8075297601043358427196e1a7c6718cab1afe4f7c2f946338bc2175423c84dd09be19122d4c4cf0bc618cc733958f066616a437946338e2615542a786330b651c4e267855509b6153c26e87130b66543403795708e2715542a786f328a216ca379c5e30bc2175426e84df021e11e41478645838e20746c283a517de251451f864502291b9662984a48dc701cc62a46d38aaa153c2da420589b6138416f82048d7303cc09f46a382f2338c0718cd08ce334341148cf08c6b31fc31a404f8bc2156c33f8005006617542aa84dd09be013c23c80412a7e473420b86a50f1e19c233fc005075e0ec46bf464589be13746c283a50c6e19145198beb096233aa338cceb1962332a322c1d3146518de3ad857d18f518d6672814b193d0106020803f194118ce2f184db09c220846e74617998e31740c68c928bd300ac0ef45d3802e017409342b181da0ac405745bf8aee25a22ddc0772e06086a2d4cc8f27aa0baa2d2c23f11c1168e9ee8c548b0b0184640454b99ce364c6634217a81a348c10b45438b220fe2151d0ed07f1001e00382a28a7f151c61945099f463f9c0c58e108a07002c57244f78b4a16a2276c4ed0b6d13c616b9064897b385425e8e5503523caa25ec19f033a38da24fd4af19cd12261d4838908534bec21544218eee3f1220ccfe71e0606247d143f98b6e509c2da43f18b6a16dc1e4c58f0a6508ee11d954704090e5e9fd83d3223210621c8d157073d0d7ea33861086b33c040c78fe48127089c04942b7a7b602ba015c2fd005507ee251857f03f5088eb8a8577201e51bc5d4823f044607743fc88812c11088eb8a8577201e08fc5d4946f2516133c2478923126237a469c846d07360cfc2998de1226508766fd8f8d031a3bb201ec5951bd25092018cd9d1fd100ae018802b08a2066c01e94d3043a06cc0da957306b10876018803d29a6019c01e8031043a400c9d9403d807a00c410e94cb056e4accaf3403d8062088c018803d06410d668458eef1e963a046fe907d0f4e103403d80d72da10c867e88f8f031637f218fc33504ae47ca164c2232b1e0ada10ec33304390ade6ad8fd0844749bc7e8421d8062417202cc4bd00b21dca0dfc54b18c504d62a9922e81b3164c5d585b480630bf406c9057098600c206cc663066500c6331833301b200c41ac40d9a9960362018c0d92b1e00c206cc0d90cc60ccc82b40d9898606fc67781bf0062) (ReplayFast.packedGroup 6 0x40222bec593198511ee528847b14a215f425484b1146519a66088c0717c23b1c5c34637850a16d22e5c5751cbe16ba2cdc6371462129c51f40398072166c25385ca887f134c2fd88f084ab10fc10a82548cb705c45bd4645942e115451f4039895612bc01c4637895612bc5ef4635855e374a319c7ad12bd18be0b68b868c4f0c0c42346178b225b4a2f3c65f239116e62dc89668b87074c48b45c18ce61f64ade42ed85da00a22d4c4b102d619a2232d1892b5e57ea0ccc11d0332119435a455b82d6074cb14876f0d7643bc2ad45a3932643e44cb4565855e0474a68455d89e6272a2a7c32b2b8e44cc2a7455b832629e22a7c83d274914ee0f692ca8a6f05ac0b98a168a6b25ec4b9896b28ae56744ba42cf859e2652280cfa51e46116c7d344f7938205c44cc449fa5922e8a23dc57d08f5125e2588471895a28ea158c16b02e62882000c0010561119e00084f6872f00041cb44238002119a1f7c00107dd0fb60008e6487b3000471e428580020a121c0c0010e850d0e0009686863b00049e040c78002031a186c00110cd0c2600089dc85bb0004439428780021ef213ec0012af509e600091ba81230004048427580025a6a130c0011089096e000827c821b0004086410180020402126c001050d091e00082dc8487000423841578002511209cc001068502a600080a8816300042b2408d8002179a014c4a5005202344ec89c30162190c09c40b19386276c2d493770f8243c40588947234a055cb0d854e81634c9c32387c3136e275c98389cc811b156c01484a5011a279c4e482431342091c4f384332d722534b0d897b049a162c2c98f731b3e469405883810fae1f54370878b0e9609d414b890f0a2e43fc28089d1260e278a121c9c913ce090c123cb8b1379090e000857907a63dcc43380b102ae25942c58c9d2349023601484a5048e096c0468243261a12b46de42439ee6367c0588381261a391c98382432c3617d413088ad12f109862c187c512d6469431393cd0fae14ec28b86e11156377a121c5a30b061f3a046c001094a00a4123825b0bea188c2bc824304c24c3425689151066260c494800b0572145c13c89bb0c12163c388956f108a224c2d99163011a11c421f83ed1bc2238c3fe42798b065a744ac42618f1e4c32121c0010af25aa431185f507a63dccac288670162090c0ab858b04c24c1c8d2969d0fae258c370820f04f109862c5969d12b9096e12d89970a6a5ae46eb89431366586c601897084b709844e085eb04b612b44d99307138e189c2b8895a84b717ac98193550b82125c12d80010af20f4c433815712b615c41ec4261887212a497c87c10f26256a12dcaaf1365091e014826f099d08ee258930282df1bfc5c84139822a133a04ac09522ea4772014c55b005100e65ef886b16f100a6252823b0aba127c01c813919da15e460985ef00522fdc2c491830faa1f6c3a5867502de108c590416f8f5a2b0209cc4a5093e00e42ae823b19da074c0cd8c130bde04e45fb84b9264e1f543ed874b0cea3f9400083450c1e27741a6851704c104e6000930707a630e42c186470fae3dcc4ee86e101622c8451c8ac08073127c2ae823b094a0c74267813900720c343d59153170100e69838d9f070205bcb0d926d23061f5c3c580390612083cb6c416f948e2884319843302e623fa09cc4510052049409c87d50fa61f6c37c874b231e19d41238589095a5aac3739191243e0d7c71a816f0b8a2402123c57917ce17bc12384231605091e3d68aa2827300048d287ab0c8e2c0c6008219066a27741238888824b18bc2e18a3a80530004311930707a6367c6ec958504b60974af7803500524fec30b802b1b5605ec09c8537024a31ac72f81fc8c2f00041e9857910ce297c50489f70223083c088431d833605ac25881d3063a060c7bc431d83a612c40b5831d2626185a18ec0010c463de47f2831d2b090c363e9918f221a0c345c696ab170118ce3238a5e8c5f291cb558a3a8c2f230c9b78be68be7063c7044247848e16b4a20449f894a127c2ae45e389ca29022f0ca1502e228c22eac2b9262e571c41e455d8aba440c267455d8476133c9cd87cd0cea1f1c3a585eb08a2045447388eb0ab9137689b8b8e8477129400684cf0476127c26e8c13184a295424181d3096e3fd226ec4dd148e293c2448433090617bc97c948689bb0d742f0449f8af2127a11dc00d04761374881939b0f821d9446284ab0ba917860b585e118164c4c9b745e1a626126a2edc29703a657441a545d582d64dbc24d8c0c8b9b05ac50845a9ae36266a2d1c94b0962275a1bcc37d06f2253a2c2c5530ab216ba032c17300c915761a3860f0c220d2411681d71541127e2f5862b0f8e1f043e6874b21e219d447d9182825704ac09680250ab90d761ae849e8abb01cc1bb455b8cc2133a2aac16b0f662e7a2a7cb95136d152e4d484b1127d0de61bc89450952251a28dd313093113feb8d8afe89c3183c488861089bf12c42f591072275137608a8c0c89b7454c50d449f986212ac61e4489949e12a452a447b97d612dc51a4479986a111c4ce4427946228dc4f6913514150c261848c42883f5bcc36743a582d625821bec37913a612ac4ed4379896212dc4e6435d89625c721acc16d132d0c5e847840d1d050b6673781a1034a3c6209ece4d027a32d4735428f86b2)) (q (ReplayFast.packedGroup 6 0x1a3c81d867d044231aa02cc00927623cf2027c0091e7a011c24082ed02aa013c0d991fe809f05940048f3d008e120417680b7009e3e146f69041076a41240048f3d02aa120476f814f01ee1d8c22490770886016473980e70372077a02cc0f700fa10340d6892b01a2549c02c83df07c20f94347868d2a621c5c34c86ab207a591c0bb8635071902de7c29041076a4124a218e731ad6103404081ad0d2602da0b2c0091e7a011c24082ed02ca1cb4816420d8d2a40b20b2c0091e7a011c24082ed009e094405cc10503664c92027c00929ce3cf2004d0410172013c00490470ba60bb205cc0b91ce6013c0048fc32a32057c8248f85081a4fd4228845f08e640f205cd443008a013c00490471bda059405c8dd082cb011402780091f8603840a4874303b21b0c90181652a5e029c81d83df2a6240f482484cf0c0254647c241658012411c03e8f8501735464176404f80123f0c070904702921d0c68d8d191dbe03d405c8ded199a07648b286c10d861b1c345869f24061a5c39594c10fda10c415685fd0d021a0c3a381651ce60114176848108960ebc0274165aac6212ca93807b07c20f9489c80a481733b7c07a80091f8603843a18d1b1a3202e48219049041a4d4c88981890d82482c30091650d16117481e82ad0bfa0ef434087470896334c110902d02ca325427a420da0923e14106845108be40f4816816508e5083600490491f8603840a487431a3a1e9c352869f0e561b040ec9031041a40f481c941326520c5401580110016108a106cb6306d6544a05cd701001341040048f8501f2411c2609049208606ac22c83b5242e01a435086a50d561a4405c8edf20ee08346f6953d07ea020ca988c96841b03e403e818d02ee083418382c3065a40c205cd0470982410c824845900123e1407c81ab00d21a94348904102b6174c3898ded1ace02e407384f589ea39ca05cc3b5029600fc22c80690d3e50cc11086a50e5610b41f1903b18d6474c81e904b080e147c05c4713a08e130482180091f0a03e48248459208206aca1b801d00d21a94395953507be50b4a218e7286d739cc1ef95228013411cada8edf001240ec82084c12092410c22c83b506d639cc6b581af070e1e9c81e86a52a621cac1ef942c86d7039c0da914b205900261b095b5001241dc2609046801356d476f814720821d343a88009288637b46b39047098241243899042801341043a8874d075e39cc6b584250e821cf438f868b06d6002405b81af20911d46202848b1ce61034824474d87be0f8cb728dec8e77567c39d47438e863cf40d290488e8707443a1804705da411a3a1c159033641240d091ff1f091cee234808c8e5b03ac8a5869500560b5c818469582c203ac76f872d1f0a03dc82390490982077c8209043033600ac0a783b505861cec0918c610d2a3cf434581b91ce635ac27a473b987e41da396d047288639cc0759049208210346b580852a7a5b941ef8edf229613040d9904320ee3cf40a7871388b21d7a120c24111011c463888e7f20f6102483a47118e2239e42038e7a8e23103465f441988323d1237fd0dd0b7d1bce2bb82788dcf16546f485b48dcb29043158b4e8dc7375c5d742878af2164c143928889a315e4b0b82872ba500a601484d08da73a5c7ae81a91f4903160628f07088e3a7a342c99f170a2e1c50b873b16ed02d601584c3098211dc00880b5274a00320abc1570d09132e17684ca8843011402384208a3b1e141a44383870614749e646cf808e49ca357d2d90f4119deae29255086d18b654b845514f5184e32f942089fb13f48ce45358e561aba1c7ce41291608dcb5d42f58a6a0bd45e4838f11ea2cea1c7c9a7058600ac514838f17962ee43ab8bc48a6b269c1c78bcb16d6004451485350ede47a488d8a908a6b0e3c5e58bc52dce2ee21c7c2f51792197c33b8b6b152214d4577838f048a4c145e3827329122cea29ac2f5179219dc2f38b6a85eb1b3c3098b6b0a6a28a431687c70f821f3437c912d0cea0bd2367c5711521184e3678bcb0bd6184c19b8aef02a62a42309c6cf1796198429a8a290c2641a417e93cb05ae02bc8a5917f134d1b3e4d395d10a6a569c514462b8bee18ac3e387c10f9a1be48788675271a19240d283488a6b189429a800d134d191617684c88a6b025c29a46138336269c0e98fd31dba413229ac011134d0f0ea2c84a32ba617fc41b96170b6e163caa083c3004214cc036913e893f15dc30f94590946574c2ff8287106d116e22d895112e5116e22886130a690b5601282d4834f48fc254843922dd067e0cf8e4f1d420684730419f88b6067c0d38fa888b73fdc0d68f768837106c7668e27035a3ac220dc41b1c5e067c75e441b834e0684712441988b6116483a4403895a42f21d2cb2913460e945d041398b26106a01cc2ed083216443108d15260a1a8c00091b1093e18942528579087a100c09c8cf902be2c0468a94f5007213968e482a88073060c3228d870072139224fc5911a2a4c1435191b126761894252857902722e8a20cc625093e0bb468a941929ea129420c815f1a02100a20cc4190c4610f423d908a8833060c20c449f85da53d499d8625094a35845d1849f030636d41844419868210646d74403ab76124c20183c5238d127e24f8d608d4738142a1467f89522832338d0bd1fce06947ab466d8456) (ReplayFast.packedGroup 6 0x11ca498661083a46c400d8063002e093c05583151746012c02488291046206c4098385041e405a055c04b00920114023881d02f20f8441482791025005e03180c12926012c022841d0cc246c400d80190c4a005c00a804702fe207419d40638182524c0258045083a19848d8847300370ce403140198156006400d8017002a011402380bb02fe207441540bb8032006c06080112926103a055c0190036030402e805b009601140ef8011083a524c05588d68033006c02e805b0096011400c81df083a235c04b80ab80b6030402e81df00960114023800d08ee131456440198156498400d80c10096006402280472c02107467f8909066a235c49a800d017621fc13a84ad0c96215a055c01b008a011c26881c71055006e060805d00b6005c00a801b008a011c0308129048e077c0bf84b30946174c055837709ea205c44f88a308f206fa27ac0c100b601740ef84d1104a207c40c81730866588c3b791e90f362042268c045008e2072259c01702520054123817f00b601740ef861f0182006c030866325aa174c1bd88a509a25372123c0c10056002c123863a8843011c02281c6848f011402d805d00be04a40308849008e071c0c0c0c10096011c05a4129818204a447a802a825304a4195800b0b7e005c00a8181048d04a6930805d002e0304094805b03be005489f8e86881f24d40b688b082f30114023817887d743a44b690da87c3011402381c7103a206a127c337049d0cee415882308aa205a13cc20f203d09d643f820f1249093e624854d04e905e60e3881d104503063fd80c10096011420e82a10fe50306060824f1016012c00d8045008e018426084a3083a1fd42e9847706ee1fcc3fb84a701890306060880f0fca0cec13c805d00be1d8418187ad08421fa419a87e0818309e402e805b008a011c02f806106060f84327864d1f9e05e406043e180be0174181905d06770f841f587f10ec209e42cb833b1006445422d43eb84f20ce419a880f08b61eb43f243e184f2005c00a9143008e1f84022881c84f309e402e805b002e00541f581df030e1bc213cc3e10a9a312413c43e18ff6016c207880f0096011402f845b083a1fcc3f282a9095a0f82207c24f1016197c8d843eb87d658043f043eb808a011c0cd8473081e22ca127c04b008a10743f983eb101e13d42c491830faa1d2c28587f70966093a285c6cf09024d9a27ac045008e1f842399261103911ce02e805b03bd093e1f5880f0b12012c024824f1006144c29387ff0bd615a497f424f87d6203c02e804b00be0e1412787e90ec20c0c19a905e881f066c93043eb80b601741f581df0fc21984022804717450fae33094212362116c19c84110fe10d6e29f8d608543103c5864235897212bc61e40bf8c1216648cf937f0d5a08d41e2849100ee290c20e84172bc602fc0748551284a50641a29064853b149c810426d8cc213d4136429b8cbe18fa136c26d29260a7414d82a108aa0a7c17a42a185360a741508661260a489453686fb15950a8614e829b0b3a53e419d80c30c0a0d6c0e882b3069a1c3c38686f9221a0bcc178812f0412073c14a816725f90a76146829d05420a6c14f435b8186072c039857c854317ac53d815308fe2b6214fc347235e440214ec28d16e62a24330828d260a50844cf8ae70b0e1b5c4d0429b84d209b4146833b06b60a7c150862d08aa11440cd8a63106a20e42f59101053a0a6c23942a1853e0a34150949315010a8614f835b067610440b88a64853f0d6c19d828d05320a7c1f5949315bd0a7e150829f05320d6c19d828d033611441f5886110ba17ac3c984738f8e1f343a586750c22183c28e8349077211ca1f5c3eb24690d6e19d826d0a160a64146835a8a170cec136828d151229b488a8013159513d67b9859d2bae1964944823f278511fe330942088e70ad4aa842bd80160af4046445d8a2e590220dc3431b990f961fa8d6c87c30a6481b438d8b1e0dae331849e8513074c0b4967b0d7a445a128cf4f033a3f6a123c32b2779084640e85470835055e0ab846f267504fe30d821080b303f402c813e841b2454a7e89db095e26fa0b2c2db2915050614481e525b90486169808c820700ac22d40d183ca142a02cc46f08d2091a027cb55096e2d7a004d04700123cf402790430982539c7e1805915f23334818847f20710166068804f208613047e180091e7a539c76f814d208203843a1904903b21b0436387010e560164247846d207a101caaf955d2a26145481d405981a2013c82184c11f861d0c02c894481a3013c82180091e7a0564228814100b3013c82184c12082002479e94e71dbe0164739952115f23f0c0708743029a0764363872b2092040c04180e501a210143c794211a11040e0048f3d009e410c260904129ce3b7c02c8e732a422be47e180e10e863e140a681d90d86480c0ac8ded194e040c1e083df294a0dda068d5232a760f7ca8d903a80b33f0c82480091e7a056402c95251f0902de008800d2dd600aa02cc14d031216c2027c0091e7a011c24082ed2092013c2288457207a52540048f3d17da3e1482083b5209205542408edf005e053c07b80591bda03aca21949b1ce635ac20681ad27ca1a3c34c867d0442083463590770241016601780091e7a2fb47c29049208205546b3818d00b2066c0ee81b9293639cc20693e52a52)))) (q (q (q (ReplayFast.packedGroup 6 0x84c56d8577201e145c5708add21f21dd43398ae30fb2081a109cae117162b72078c45129262ba41098ae324b21f24910878b15ba08ec56d80f10b262b6498383d3133e1464357423b95d216243e74213a9262ba45708add17162b6cb5f899f15d2160c2f5969d14c503c695b845d01e1081eb5f8af682db4dbc24e83cd002504460b68a7e80272a3c0888b69040e2bb40098bbf05321bea088c1110cc2004c5df820715da161c1078a8f0532091491182730dbe2ce433794890f262f02088ca8f0026081c5768bc302222efa103c2071772084c0f1823b178612a44d2802b109a289a11dc2071772078c21c861b04762f041098b3900262efc26a82ad0be21e8c3098a268477084c59c85f7040e2ee40098bbf09aa078c478829a8427081c5dc81e304260ae411d8bc322ba4e5c5e08167151e17ac9cd85710f82491c3b28baf09360a34513423b8426081c5dc81e311ea45e45e0421396d2454c0f182071772084c5e089a50c26289c25582888427081c22a8bb8840f081c5b4816d0565081e0098bbf040e524c5e188f5178217ac2c1969d151d081e1598b390496004c5df8a270c562f042bb85f10a22191c28c87d5177a17fc812401384760af45e182e115da004c109860916720bf41258a270c562f04a3c8bbd167218ac5e08a8f040e3132170c2bd1786004c59c91a50faa1d2c9af851705364dfc39c8bae857b524c009429d8a4e15d414e8d9129161bd2009c0131772092c51384b7109a269214dc24b144d08ee11d8bc1053608ec3188bc085372f0c0b688f516d108ee14d823b057a2f0cb61934316d2104457642bd83c61b8c60182f915d908ee11d8b6905c2289a11dca27053608ec159d493178508ee30481e304c210bc11d401380262f0a14dcbb903c617ac00986e91785092e01589a483c7078c60a8aa902a62e1c15992350e061be41ac949305e629040988c0683c718bc0a9c9c3057a2c240a98c150676054c60a82bd161246943eb86db03c6002c1768aa92d1219045dd415383c6002c17685bf02a5078e176802b14820e5c60a81e31826074c125829b17762aa405182fd276637ba0f1c02b1482074c15e8b09169e17dc0f18aa8872f0af41f08b0885db0af458482ed182a270c1cb83e1805629040e98db6872f0bb460a82bd16120cac19dcc13143e2aa2176c2ed02a7054c60942ed857a2c241958b4f15520a6412282730c6230420a9c1532926301a15ec2bd182a179c17682bd2b723052176cc1302a6301a15ec9c3057a290419a802b1f760cac5548a410c86270c0068c131482018c2f596cf17c10af64e182bd1552066c3728c13169e0ab419d870f0e161bbc87884370c8e198c60790ed18210af6176819b13860cac60982bd181e2c9492c42ed8336190c17688f518260af42ea42ed83361b944298c1282a7054c60a839714821f0c3ed867505d90e5e0a984510c4a00344e1415386b217ac22a8b87072e2c240a98aa8872f29040988451066e198427e43598cc2508413691bd23624c1419c8668867700acad38a4085db569c4e142bd955215c424385830b1230445f096bf118e38ea109c58f0a5a084c9a5427584ea524c4e54275890209d41ac82bd0f5e43c48c18647138e162405f89b2857b43ec282898511ea272213ac4810a2e09d48c182bd0fae1f543e989c90e96443487d8985001623d44cb86630aee516480789a512b63da4b7489b2857b17ac28b827509020d7a13ac5830b12271c9bf89b2817f0e6c05f424f83da109c51241ed857a252c056894d04ea1f24910824f03da53f41bc93072d7e4dfc49f89490a2e4ad44a142bd815a253413a87c121e2093c323894e83db02b44a6824f129e4d8c13a40ad8cc615dc127894f04f224ec05689430bfa251c25189370f5a116c5c585951282403c45a8517246e4d7c4a487b125961bb40f693f6815b09e4331863b25aa172449b893b129207d491b85171c5a48a48af80ac84f324dc127894f04f223d449e8943049215144a384330e610a1e26184bf037d09e62f78942849f093ca498944849f250c241824f129a17d430887b10cde09d63c98936849f19742c88653128e186c4a19493128a10c432e86051a26252c2f794890bce24ec747845a802b005415e4247802a132a0dfc0150c89061600a86e6830300542e5403d802a00f201cc015007105fe00a82ec82f300542dd4137802a1252094c0151cbd030600a8de88177005469540ab802a34a203bc0151915018e00a813680c300543fc405f802a061202ec01529f5016e00a91d28097005444a4049802a2232023c0150f3d011600a888a8053005403b40198cc216442bc85b50b5e08fc00c80ef09c900668de8019236216442bc85af078a16d419b8fb90925006600a94890051005e1438396802b012402e805b002e555400a40178092005c00c86250182017402d804b008e077c26284770019005602f8049002e006431280c1009600540228047083a2b2440d800d036e11440c085d31b064a1c427405f8092017402d81df0092005c00c86250182012c023805f001a11dc262941920d1012602492610092030402e805b008a011c02f80610056174c4248de10c4d012602280470842017402f805b00c2005c024882d060612f2024c42109a20064025804510221e4c3e090f12306162420e881a802f165c060804b008a) (ReplayFast.packedGroup 6 0x10142128d44838b03fc384869d0086328c642940f1b420b0c015914102c2347a0c4cc85031a02040c440ff8e3600cc0218ca3007e136426b943701e603fc33281c51971078638d8043194600fc26c84d701f219940e2c08100fa0626637944318a103de6a484bf1aa5010e02180539a92130c6a9404380a632e40218547190a335c07b869b10a20b0c17e8d1e81ef010c6a284d70e52064c99d845108da353caae8d4280a7010c05c94170325010e02981bf01ee32e402181e081ef243469e4043808602040e2404381ee014c66b8189005e066c6a2805109b2135c08d86c10cca010ca508d4283c3539c64241c598de071469e41958902064e0bf8d48828b0ec40a24149847e016a0a2c4d709a6111c1b7411b81c2076208cc225044e343c0308d5080a3014466b8149194605346428d1f02a2351c0a28c4500b1014668f8051190a0bf40a38ca3029e351c622800b02ae014e0dd8d3c80a3014c62284d709aa0144393811919465254a51845100160b441c582431a8504660a58d47098a354a028c0510d9652cc26c84d305860b6c0fc8cf2814f55440a8814923950296b0c857f250e0f5c01080ed261e119c1fd918106f5027e4f089db00ff13cc5a9807f171e14f44e5407f813e2d4c03f862304ca307c4e58ab10ad24d6c0b58301191a1f041b085170eca230c5f4857927f6377c1ec95d6813f092c524407f813e01fc2fd84e309a6186c08c83e90866029446088bd15322dd42b681f5055e0924290819324ee099c11680a702364cdc16541938866064a053c24903ea15b4219867d0d0e029c13581938c3a1b62053c2f7014e01f41e8828c814b138c08c83e9013e01fc0c99135032a20340524195845a32644d140a598961e043a7844f022e17ec14e856b079a0da439a83e7086607d402083b910b2028442a807d005a1de45bf913509a650cc02b86a90e8a02942154193823201fc27183e90326259a08cc07f0bf604644e589b112ce07d43c18c4a823300ac03f811903262ac41328a490146307c0b581d30f75064e01591350ab627e208cc5fb17862a64517811d03ea064c35a86ef0599044e05f9476813f01fc2fd81e1002615ac04f829b183d027e0f0801300fe09944e5802b14922e3c0b982af0ad6239c47585fb09ba074c3bc86b129a2139c27481950232044c1b3836503de07cc04d809e83c301fc0f089b1005628bc0c986b724424df454c429b8c521f1c3a5935e83c301fc95a87810e9e0da42198ac50ab902963b29629079a186c0f0407f967e2d4c03f92b50ef21d9405241e19f06102c0bb82490f2901fe59f8b5300fe1dac052d629132200ac2e6407f8a2e138c5a9891d0ad60da41e6889711364884399936b07ce4e5411580dd076e0a6c03f887103c21b2c36686790d0e0a74052874700561d94b7e8a1085372d4c1b4856b0e664e541e683e701ba0a6c271891d112e226c26988270b02102c90e81f716ca4ba414ec43306d2113c0a7844a853715ac5a98369079a225c44d84d321f21dd488f8b7f0ed61da4339851704560ee439987230f960f9c9ca844f01ba053c33c86cb03c2209c2c081f724b22d920fbc6630aee16ba0f0c1e110e207da146c43304920abcad5831084e7510ca9981c684cb23d413286632e49099613281e30c3e12c425684a90cc609cc0f68a31006a10f44f78441002509ce331802b1382088c4d9426584e6272c0f1802b149205ac0e98b530aee187c14684af17d2198cb8a8593201e10f455882970a2e22d400990ef01461adc91086db26fa099429d8c18851b272c0158a4902d6074c5a98ab10e3a2f0c33192a3093e0e342ff8595183a306458885190ef909ce0f186ff0cba09cc2ff9595292613ac14e82fd051a07b44c289c1138e17c426a88f084e7524c17e84eb04e60a3627585770b22127c30b8a43239246c42e483150c7604c4141ccef0b6a09de7dc907084e707b44c289c5087e2702125c02b139509161e9830c809f09140278a0e848b12c433f42138bde17c42f68b5082634eeca69817e815b12ac280403b8cc2508401d8130812b15dc1f685b4807715dc10984510b3e18840569305253623842da8637133e145c141803b083a1a14957809516f502b60c182450aee0f7c30b821308a202b4125817f1a2a5064470953719dd092e1098245142e120c056857707be185c2cf84c10b6a27ac15280a3265a37da122c59f28aa1724329423b8bd608ea098c131173e508450d85eb048904c6109843902620f7ca10824b04e628844d082b1083e1dbc35f967084e7084c09894212526092e25384ab142904c623f8213049609cc0c1813084e7092c23f82130bd64a54b1987c7260a1d2c4cf860f0a2e14642098a1c84972e7c2f5847f143609164cd823b964a4a52098c4511342288409882b1095620c479184812762091a109c213253a2e5c5c2929d1722508450c859f0c42060c4cc843302d6588c3b58733079a0f7c54080a304ee2e4c2bd841a842717ac94a929d284228643e686752b4e266208acae1022a2ba40788adf08b600444fe816b2d4d045656e80f115be190c08a845b002227f40c184ab1e15081eaf58759140903c6078949315d103c60788ae7040e084c56d85772e2a198c807823f25aa131c05f94be840f084c56d80f115ce198c57082070962088c4fe420781e22b9c2518ad90cc6)) (q (ReplayFast.packedGroup 6 0x24112822d0452406c85480d12011016e0498fdd008e01647a8802d1df2051c017803f00b63a2484e80710b42429a02dc05b213a01c602880931fba011c02c8f51005a3be40a383a9076e0ebc84d90a921320d5c03881d90d821a7c3d3845100ed01c6049802d0616543c852405b80a2024c7ee804700b23d440168ef9028e00bc01f804d2aa101460498fdd00b23d440d290a6809b00b4a21830a805b4274028802d01323e6c06780e71d12020c85080591ea206a407c90a71d4e10344178068805b020c02c8f5101323e6c07c803f2142052c1da802d009a381ca19869f214e3a9c0d58068809b00b402890a5214201647a8814b01323e6c07c83e52132510c74481a910ca1a947538068805b4294850805102b60884026805b1c0e0f9484c807107be01ec8548881005a426a03dc07b20b901c66b6805080b70884028815b00e20f7c1f190990256417402d82db0cda42a2038c04d21420ed402c8f5101323e6c07c842d214e3a9c3a081ab00e10266ada80508107024c028407b8456089c804816520350146123815f00b23d447ee90a7034a3564023805108a2049ca8c82dd004a03cc7cd846b2982482c84d86a5214a1e1c394950f213a4264203955e80a3429c1238fdd008e057c02c8f511fba06946ac81272a320b7401280f31f36014484d860108be1e1ca6090a50d4a543c84e87292ad64262028c3bd00a2572a03bd53920b9016604d90a1294201ec7ee80470136428404c80770106426c84e83a900b208c40ec4099813201ec7ee90a703360684a7f8f9a80ef026403d8cdb00ed026e03d9700813301ec7ee80991df20534267846d2136427422890a701c2038c04d81a1212e3e6c129905c81c701ec267941700ed038603d8fdd01323be40a684cf08da426c84e84510336026c03b81c1212d026e1d4808300f63f7408d86c90d820f7c380955f2a5642641a88eda813301ec267846f1ab20b7202cc15900f63f746ac814d20ba016477c408380f61014853909d099e101c041407b80f606ec84b407b80f64172049c4c12149020e522909a80f74f54036914a80f305fc8524077a9ce33ea023c0e12139000e84e8e0701ba058407780032152090403b80612136426485083e3005b529c85340038e42427470380dd008e08f4001900900f242849ce93d51ea1000e703909d008e08f40168083000500b639086890d22427470380dd008e0e9c0b0909b005a0f0484c83e306a60db427182391df2550c03d402da13608f40168ef901070b6c17d402da142427470380dd005a053c049901b03ca09fc84b407b9f3601ec838819b036a549c744407b880a10242458e8880071c8406e8ef9074e0ef41dd90a121325a7c0a783e306e20b8c271800329e6457c113901a80f30e9c1de83c1213642641a983e32ce5015e277882080a7079c4104043846e0122019c0331a7e311426a80571a8e0f04021802f064a32140af82dd00a3182424940439a8a014c66b80e100ae351c0198d3f0086328c02884d700f6314404d8d4f00f2321407a818f03b21b0436387010d3e1cac55e94c11a86114404c4079810601e204dc0431946014c66b81a51a9d01ee03c807b006634fc0728a951a9102669729531080a0f7cb35814080f701e40298cd71a8a010c6518c6f0346020c64280f5013201ec6288d491a8a00cc69f804319460fd4a988d430136117c6a7408380ae54646a3407980a6335c6a28043194632e407c819d00f231bc040809880f332e4041807900fa3144072803301ee34fa041c05319ae010c651819d01f235140198d3f007e014426c84d70cce1b0c0718c5101ca020c07bd53b1a91038e0c5811a8137135c26a820280af015c0298cd68133035c0198d3f0086328c01f805109b2135c33380990d42101420481331a861144972409989b2135c4be4057890207440c9403389ae134c01980f71a8e0ec40a2836d190a0f7c6a48d4507c631446b6817e8067026c04c8cd7038a046464280330e1203fc6a38043194600fc028805701c6343c112822d0452347c67e8d5119e6221416d93da81c7010c651803f00a21c240198057044203fc6a38119190a057c38c8d4501c631bc49183c51aa235bc1158cfd19e60a04a0640e381fe351c08c8c8502be026466b871f0d0e1c6c38080330312350c07180ed18a21494a8c8cb88313135c26a81ee823300cc384809919ae046407f8d470e321b0c38d869f0e02010c651803f00a2136426b84d501ea19943d3845103c2015c0ca818918de343c03d8c5101da347c02f8d45077a350c0f7c4090711078604c8cd7038b03846a241958086328c08c87a708a200fc02880570312343c69e815d26a632e20c4c22d0283347ca9c8d508233010c651803f00a206740d18cb918de34f40ae8d0f01be015c112822d045233f46a8814119e503fe0ca80998066026c04c80ff1a8e111c642815b2812078465c40ff81361c2438d80330086328c01f805109b2135c07f80cf01de039c07580571a1e31bc6288119045201ec67e8d1f19e619940b280f5190903fe6a2816301361c6c38080330086328c0718d432ad6353a071c7090086328c01f8051077a22bc110805701c6343c02f8d1e81370ebc6a240998e121a7438c873f0e3600cc0218ca3007e136426b80ff190a03d4a078665031232e40e28c5100f6026c04c8c6f0916) (ReplayFast.packedGroup 6 0x1c2c87891830b120654b8a8994832b0d2438590f12306198c001858108fa035428186390b69062e0c5819382c2074417e932d1a2e0ae4aad82331b6e116c0c7d5ed066a50f4145418b83a22fec62341818b2a198c0c041898662000a0b2c577065a18f20a8c027276604b2017c161005d053e21e82871141052e01580d4825b04b40b084c31bf904b60b08df8825700ac2324027829e04b40a5812b0056077c073960f2ab60174017907103a2388c2db81352e2a22442bb8533030a4b5489984a302a2009c8349329043a05940b584b11b8210d45db416595fa2a7c3d68bf8804f17fc01341518bfe00ac0a880278e220bbc1cf92cb004e07fa0a8c9ff1b6e28f20a7c12d029600acb07955b00ba00bc0338003165a41a20a6c1a91d49052e261802f20ca00ac261812b2c1e556c02e802f029604b4b02414b8056130c98d9056825719840954147880a0e7c15041459c9e06bc7904141a60a4a2c662412b8056583c838955b02474c142a1411f89863832017c02b005d046e85c81af1d1504662cd81e2821f416479f81af1ce904062bc83fe81ff0d742448a6081ef140c6b894cb2d2903b600480ed0f1103d6538829915a203b62bb91c281cb0e1425a86d281c701547be40e182a25542027c0e11496038c613847b06f2039401a81d3184a07ecb8a857705ea113414b81e301da2e449ba8199009d03b60b481ea81cb038c23d80390b260de45258c272ab6583c0728c210bb60a8a072c03903a2462c92c403980721332071c0e305ea292c331835d04760de2071cc2708f60a1c1e988a106120bfa070c0e101c612c425b8ab281c72b0c2558aba81c327e44f984a913e1035e12f95331ae903564c480d7130603544c88b8b1309036e1cd80bf083a11dc028817e81af035406b8287131226442c980db131e15dc25185af130a260428b80e1130e12a450287750ed215244c540e181ae036c4c784a31302261406a828713122644b62822303d9036e070898b01b655fc4c640e181c2261c2f580d501ae0a1c4c896bf0826263428b851081c3262406a91791321035e06a899112a6164c06b898f01b60d3c4c640db930a03544c8898922f255f44c381ed2e0602fc6fa8137037d035e31d85770cc60dac2ff80af2d6a2c2c4c040d58cc20354a49898709d65084982897f08b62634136891b130503564c48621292603544c19305002e26040f68987255e261200bc579002d03564c281ed2926261c25596530ed21d54a498463130d03463308392819f1984ae940a586d648ac04780a4819b01bc03680ef07e102beb0c80af2da616dc037806d0791031ea2e85b68137026c06a9564813739b406d8da4809f190c0274099825e1062049c2bf1f7d020e0168d7280b7173c02d407b8bf20a7200dc2b5003501e60cd80cc80ef022c0634071a61e0fba030c061098d017e85b8f57216a3e8c2c690bc80b3131485d402da88600b2026c55500b100b6026802d00e200ac02f8f9680e3013493a807080bf0b5c7c5402d809a00b469792132c4e00b6016804d01ce056c496403f89e200aa016c02d009a017c005807101ce056c03b9347021e3d3401f80f900f20b4416d914b098a066c008909f08a211dc0a58133289e1a9434f8e5b286e13e49f08d1727ba00941bd8221205e240cacd88df1c2d01e682b8077809a13c402f4071809a017cb8c8d2e80bf017c17e962680bf017c026402d809a35c4016805f05ae422202fc15b01ce17a202dc5d7020101661588a5480ab378c0c68ed6809b01346ee405181ce06e4869404d914a06f4026400784c6001a026c8a501ce452cb024047833600ac6b2832c80670f1402f402fa7b6077a001c003005e3a2406b909c805f510c0018e0701ba4272001c0510066011c85080591ea200b477c80f5028e016c82e802f0442000c24692170eba1a5c09182c3009a52343c6404d80e20132001c02f20ba00cc02d80550e82011c85080591ea200b477c80f52d3e429403b80690d4a05fc853909d00f2000c7444079808e42840168ef900b23d441c3942d211a426a001d3ad288642a4001822d001101de02c8071009a1e32038c05900e23d42017d05d00b6011c85080591ea200b477c80f5028e00bc01f866b0d3e4294034817f00e3429cb4581ab01ce3e6c6be909680b7011c02d90a080ab011c850805b00b23d440168ef9008e428401795990442429482e932d02fd00ce02390a100b23d440168ef901ea00bc6ab803300a201c4224844300aa426c1d580770d32566408f82ad0522201c115923280ef1d0484e80472142015484d83ab214e101c2154055808e42840168ef900a201c4852969f00b23d44a9883df07ea427470383b500ee429c03c8f9b00aa1a1c3a09563084a3a24202848a80ab011c85080591ea200b477c802f00aa566203cc0f50356550c8fe806880ef011c03c4071808e428402c8f51005a3be407a876300b70ed484e405584424cb482e4051808e0164753404780b23d440168ef901ea051c6ab803301263f74023805100b601548b281d90d821b0c34f86970f4e1fb422884310bfa0ab4a2d905d0dd654e4163822b2151015602a807121350156049802d214e4274185805b00aa01447ee804700b23d4477c80f5028e101c22f8b6302663a2435295230e56555a038c02d01260c2c1de807101da017c82e407180b6))) (q (q (ReplayFast.packedGroup 6 0x44dc53787790b2a474495a40c7811e198c2a783a50aee242c30f80c716ea004c12488d311761c145db8673019b5c542c9967d078e09f409c40c780ca05945c7408f8cc6031c2bb890b011a023c2a781e316e2136c057818306b6033414983411b7d031e047808d0cc6078c05280c701b6000a063c0c713b50296331861f0149036e0f185770cc60cb407680db027627543d680e9163903b619685770cc6262453a8a0f03a6114c56980e98b2a0dac03385b481b7036c4af86b313e5036e3d69237225e145c2d7858f0b2a2c7a052c4a30786029441b40c7986e2d7c5e89135158501862668e2300c2155a047c08f19d2023c47a802b13b5023e046808f11ea00ac4c489d5055a257c0f186770efe116c1b4859506d626a2047c08f005604744c4408f818e16242c585830b02023433185031216078c2bb85b5011e2dc4008843b28de003c06d80c115f9031e33180e90a06078c48580c7011a17bc8c187d70faa1f6c910874b0cea15dc078860d090205fc0e8834b052e16d42c7859501da0924229845b163a210457840f18cc6576a076c13b15264adc55f40e9818e078c794814a818f031c015899a818f0234331890b011f266c5418b6d0146078c5cd83690cc615dc0578e132d6a0dfc04780c6811b198c2bd92d5094603b49ba808d01d243b409f9153133e160c0788a8316da044450d801128de060475f850e8223074c38a8453052e470c08a40f181e203a4219813f0cc64b54876857b01da4dd48a9899f0b06128c9fe8111142a5b7c5b341118cc64b54088857b0b2a16bc30f80ed09460d0c9ba80f10306023489985ff116a31b416f83410cc636fa088c66325aa15ec076937501e2060c0748433027e454c0469133094604549fe81512e2a00d413b8fb9022230ca0a8ca152dc22d9a078c0e9086604fc33192d521da15ec076937522a6267c30c808d09460044a378181044603c49fe86f714fa06445b3413f8cc64b54076857b26ea128c2308663011a15ec076937502a20044a37818101d2061487681711742267c09f80f0830315ec331859503020a9c2da41858af64dd46bd41518cc64b54074808d01da15ec9ba84a302a22b0c5458a9913f244dc91d81d30e1629bc2ca91df0b690546331857b01da4dd41d280e9011a05440b2c1651742170c52b41658866588c032876f14461aec3a941518cc64b542bd80ed26ea0e94074808d094617fc5178b7517a2092489b88bb0f361b545db87052e2a403c2c98673052e22d4b3e8c6d0a72596a088c12705be0b52074c08d0cc603b42bd937525aa128c00981e301d22e3c0328ab081d3044487683cd0c3601944cf8583032204542d492db0b2a285c5c285b50b5e51bc153812880cb150403282970b0216d2046c66301da15ec9ba92d5094602344e58013132e078c4ad90ed120a271a046c66301da15ec9ba92d50bfe187c0a8827902ca0aac0c2845b12aa0cfc14c81f31f7207f40ee80e9048e072c0e6846908de02320fecfb9055204a48f781fd191d02f6331861f06e6519405e89e529e9061633180ed02a209e42bd93750bfe187c87685950b5e14c4297859507f204dc0c2824728de0564305831d2245059633180ed0af64dd483541518cc603b42bd937525aa128c0a889a3025626c20a8c66325aa128c076857b26ea05444c9910f13510546331857b0c3e05444af899b21da15cc12489d70b061e5c3d696c9078e116c4db813904b65c520a8c4b121f21dbc33991e90fb20c3c8f090ed133d04ae2dc89da823b078c794899a81db198c2ff816503fe198c96a84a3226615ec13280ed0056087408e8067001216d42ca812b2d8a29d414c8ad2825727a414c89fa823b0874015866325aa099409884a3023a04ac101866322664b5413284a30af6028c4f980671716490c4f6412b8cc64b54132811d043a17fc2bd84a3025604c40e9875702a2028c10884b910990846331913325aa128c54f80672e29054601581510422510c6d4421d8056198c96a82650262128c10e8b3d145604740e98eef005e3b3a10ec66325aa44cc251857b043a019c8e1421d8cc644cc96a8265094615ec0338b8b24860024546829915d503b633192d521da0c1c25185ff043a26b407685830829087633190ed043a18cc4eb845b0b061bcc20a8e22843b099421983cd043a07b4258851a843b198c132821d040e2e2c112c95d0446256210ec66325aa099425185ff0f5a081c5c5845b0de60cd47118557054e14bc0c08fc128de31b41c789b484073bbc15b8db883ff198c899832d01ef13cc132404f833612dc258804e80cf0cac015961901ee03bc017829300ce00ac017932920d103deb0c832b03fe586409880f683ff5a540bf8d5d059107ee25784b10d4d07e60fc823517ee125c60241f994aa11c453041f3850e00220f7c4292a5507ae7ef85f31df5079e237826083c302e4a0b8246813302647a28f4908ae3d0a0d1ce7703463d020ecc1ab035a38fa0e2c2b90f2107067c58d3b210906a640e81c703d903f607e81a88243002c09041a98e7652520d2c49302fd0686025847482d32e9c60c8b6102d215920cecba718322f5c0b984332e221dbc8f4879b027506661cd80bf2d8e107423b943f037d0656286904505dd064e749823d05cd063e0b082fd265a345c15c955b0466063a0c5c1611a2e064c0e8818b0692) (ReplayFast.packedGroup 6 0x27c53389f125e22a7204fc14b25720ca201dc6050c0e059401d801905ea1984275816901ea0a6404f829f01b5027e75f823b013d00ee029803a81eb03d411d845a82d303dc0cb8a0082cb19848e4415f80a6000a0acc1d1015e17ac4b3918b2559053e3118579048a053a020c04103310276561809d02b21f1c3a581e30bea23143e686750062184430793310902145c59182470b2a063c8e38073211105663c9809c82a33d7c3928f58829b3eb40a68f668297095c988414386820c241a2414185b209447cc4009801207e207fc00901fd0136004804c827f00245e9412580120492006c009001904ee0048e1e827300246a0413180123362097c009176504ae00486d0823b00245c44119801259d208bc0091009045600488788227002443e411180120cc2086c009164103ee0048b2a81ef002452740f580122c62078c009147503b60048a0881d300244ec40e58012259206dc00913a1035600489a081a300244e440cf801226f2066c009135d031e0048808818b002452a40c18012291a05fc009161d02f60048a60815f00244f340ad80122882055c00914bd02960048b0281430024597409f801230b204ec009187902560048a2c8123002455c408f801227da046c00914b502160048b2680ff00244ef407b80120cba039c009094901be05f81be80cf1644067823f01a101967d682871f51014e0048332809f169c2d58090808f00b43ee40438c86013a020c113233e0e6c12a403b8cc2000a019c661006300240c4401380120cbc0014011810a55c49e580aa801f068c7e340098012524c007807500e601bc00880090cc615dc2c885b503ee0f140bf81df28420aa2007c0090cc6003c2ce951d002602540a040138ade0022007c0310bfe198c899857b0012004431883a30946003c30f85912362004c2da81ed012a4ca401984f7067a0cb414283dd1f82050c63681a905be010c16784b501ca03144e34033802200242f380328063002400886630aee16442da8013006200ce13b8fb9034900c600486310cc616442bb85b5054a14cc47040138012198c00885770b2216d4a108fb9092605fc2d2813680230044004400f8012003c008c0fb0c75003e007802b0aee198c004859106d6185c09891b10dfe4ca417e832d0bce0a0a007c5770cc600242c8836b0c2e524c28188f50022060c8d88631012a0cf4018800f002617840198bdf02e22de2019c16b095600cc99c816c80270044007803b002614dc08c91f11b961dbc05186bf13de00cc553403b8866010401d82f4808310cc00894eb094e1dbc35f8033097600ee37e803a806705ac0e981b11ef204bcb0784c1074602b2007c1e30bc605bc32d84b5001d00c6ad0900e801f178c007828916d9003e2f18289007500260078009011a0292004c5c7001e0cb4046800f0426023c30d8265086600cc00480d512ae0d8c4d540098066023c1328031001e0234331802b1716019c00480f50eae0102019c08f04ca00c4007808d0cc600cc01596c51716019c020d715049d00ce047826500620234019813b0f5a5b145c5820708b607b44dc89cf066a018a019c00f01aa023c13283cd006215ac1b480330ed61da491087330e461dc488492b507ce4e5403d87e3076e148c06e8b8b243900ce00780d5011e09940188663140a43e4b5584b103da089487c84b103da5aacb1483690ad60f3421981f51896216402087810142027439a874f07ce113c1da8117085614d40234031801e023c046803100fe027c0158a5d03a605a2018c0f7001f198c281890b011e023406380650aee23d401882ab00a616542d785b52da65ad415382a5006605fc0ed800f110213dc25490cf1c42439c1f5800517da01f47d64033854a0a9c2608033078a00f40af815905d6392c89140538cc600c415588f500ca031c005808f08b6014c12380bd015e03045c5827480a7023c03288f50cc600c422d80c703ba0dcc02980ae81831d2427b40af8f5a2562018c6630aee23d403280c70a06023c0468011006205fc00780af00a70cfc201400fa8de16542d785b501820a9400783bf08ee3fb4a7381bb00a2345c17581e900a60a52057c0c70cc6140c018817f03ba15dc485808d015e23d40cd8373067e42d470890b7076a0374215873d0d16549c746848b16de032467b8dbe8063198c063850311ea0044a378577001618f4260848f007a0334047806511ea198c0638503002251bc2bb848f007a242c04693bf09821144057861f2a3203a46a68cc90062036c65484ad075e0d4c0f740e980165284235810d067e195206dcd691fdd0336195971f28860cfc284406580ca23d48354065818e198c485808f011a0194066857711ea0674057801115162e3ca3780a310b6145c2db8d171bf903360328663121652245ba40658cc6242c7688307011e198c2bb80651af5031e04786630a9e060c485808d0aee031c06d80cd242227ac50e8e331426285c051938110b61cbc39b85170eca1b742d7900f2d565a242ca89fe819b023c331890b0a9e15dc06380db0c3e05cc07480ed11aa03c400980cd144903c6032943913dd03b604781730ede19cc8f487d92bbd03a6258830f0e0e05b206dc279096217042d1817502d9031e331854f1216031c13c89a3136204ac4e540c78cc6023c2a78577121602340ce80c715622a644fc8a8b2476)) (q (ReplayFast.packedGroup 6 0x345c021803b010e01e402484c50005012602181b30bca56d4174404380ce060a01dc1b7008203bca6a8d7d02ba043a01ccc8f0f3216da014d0bd1d1a06bc7ab401b8036024400fc1830009005e296852b005100260268009000a1304261819b08a23e8c7ab90b700be42d407c80690d4201cc90183df002e3c0c22388db215e0fd470840178986000c9099068801342e40048041039e01340e88087002e003401980390f1e030c037804908a601b40724017801201040e78017005a00ca00bc04d0232097412b8059009a002402081cf01ce03243df804b08ee17941ca8323025e13c405d40098336001600b8005001200140208065002e06ac0d6801f007641c40aa8e42807700140328041002e06b4746801f2c1e556c09180050082019400b81ab035a0d040478e42800b007caad960f000a021c33093052786150a002c01f01ce077c0b18051288601940208017035600ec23b8005050e0254a98802d02a2152c0ac40058082019401d801f01ce077c0b1805108ee0204a21812d00fa49d4aad801703563d5c75793c3031a3d8409a820d000a09341ca84ed1eb500ee032801700820df4021816b0139005e00f803b02aa151cb07955b00ba021400f803b00f6005c046808f80a2556c0aa907127624c941a28023020e042412b8d9b064e086c3048098811b00cc00f803b0a8e583c0aa955b00ba021203dd0bd050e42e201dc07b008200ec0a64085823e248203dc01f19ea01040e0801f19ea130c845406580ca01ec00f955b265a3e3a03dc01f001233d403d40098082002401dc2870075002600f808127624c9408380850016090c0044085a64a041c330801300a64c5a004c6610082107410681fb0012027c04e40178cc2005c0194081a28a358c00f8041197a06b40d58ca500a231c200fc041003e188c310834119b9007e00f8081008205fc0cf401f8102010400f84bf033d007e0208081103a007c0af4081808202042a3808e8103510c040808502fe22940194085811a0204009801f009a524c1a04081811a02840df801f010a11b40298081064d0286020808f837e358425f8d36811b0104046808f00a60502047d33b037d023604684c9011a023a04acdb50801023e005804102ae34da046c2870082358400f817e810b17440ab40818ab2158c20b814a80f70a1c7c54067a34e41c40ad8846809b04f40e48040804f180c1ce40138102060c03d8003004e0204020801329460502013c01300660a1c6ba4013802601ec851803301020104033804d02aa009a033c0130066019c7249443010a056c261825e810b019c72480e70102077a033c033010201040d5802702aa056c71c9443074101360d681af1e31010603680c1008203dc1e5804c808303540208067029e04940624041818202140468067012a03141f98041024902160478067010a1eb407640858aea165402687db0cea1f543a596810bde0302026c04d00ce192432380ff0012010602080aa80df01b40378097001a116a037c10305725b0c311810d0142002c07881d1010a03ec03780bf17160292042c45b014203c40ea81d703a2114408a81130c8e4f1c3ea87d30fb602143a5918f0cea0d1c14b80f5014a12b41e796ab070612642de84e081eb15d42c981bf0b66382c24884230a6224c2078d511069212b438580a521e2010432380fa81c312b43b340df850e16d206ac13b00cd032e0d6856680b7177402d40bd8b1e574a05bd13d03ca18241cc81a0808b086402291b8815b1f543ed86f90cea0bc41a38209052e46fa051c137091e0032033c0bd009b0244043949301ee19840568591009a019cae980c5278610e4a1180b7094e0f3c0658249011d01360f6809501aa02dc01a8111011e028c0c1804d1b8503560f6949301ee19840628183009a129c7d640cb818a02b40f6804d21e902de03680f08167046c7a9409f813e137c43a8152813f00c4321828706820444849406d8bd64e6c3e686750f8e1d2c3088349090201b200dc0870cc2524c275801b00650266088826100a5005e00b91c08123005c5214081805600ca02bc5b700ae16d203cc00d006500ee70c81d9028900ce019803a80931984137403ba2a6012401989a30076264c06a85eb22021f04878899b240e13dc02084fe809300cc4d1803b132603544ca9195133500ee01989a31336035401d89952366265a01dc049133e00cc4d180d50076265a024c0331346160c024819b01aa17ac3f787eb0a220d7cae883b90a3e0d1c1a480df01c101b60e881be809300cc4d181ed13360354abe899680774c1c3624039a0d2195c05b81610cae0c1c0cd90bd1f4642ec01c90b503723a3404085670d1a1aac35c8176807313047ab90b708b2062c4e9401f8016055a00cc3150005005e3028661010e0ce4303801f0c42006400b80730999006604383390cc2181c00f8039048e4cec19b860519f2012400c82fd1f9e1c440784019810e0ce43038661003e091c99d83370c0a006400183150352207401d4049999e032c03686a2807702ac07680951d7e023a00fc0870672181c3288661003e1814aad960f00764cb49d883f9278615f41d18098807701241fc401f8cc2472431086070c0a00ec330809f067202444f8801f087a0bd411d895c803f2adc533820f153a02cc03c9015003e3a0204fc6610076181c2ec8269012e) (q (ReplayFast.packedGroup 6 0x1c002802f057200e4996400d801e5acc2d38001000a188c02784c501de001c008802b02f606d404b82b9108e008c1758319052a02dc00640118b5616b4003800101720014311804120e2583c1438fb900124624af29449025638c41bb80770165003e0078007000202e400280110082556c143800900160ae4423944905d60c641008575283e466c8df8843016500460038005000200ac0da831f00de0ae414382eb09421112007c00500020584a27943d1ce23b740378287088a08cc9964007ab6a0002002c01b000600142628030800b000400195b50002000c05c8013003e00342f281110f21000e00d8001000a0a1c001804103c2001c338400980a62342003c005000600041439329000e0574711814300e5001e0028003050e00040f088dd0081000e00282870002000c00c8003000a010c0398579050e51bc0bf848f007a0cfa001c0050086000c143817f00560004a8c88b9039a041423482612b1a45fa001c001000a05fca8c808b050e00ac021946f00e6123c0e18003030e042c01c8c95124616dc2bc80df060a141c28b928909020a3c69a81eb080e00b2001c0012a320ae4001944300725064491812b0b6e02f4aa48dda800b00040029519099100160028001000e4f2cab88092800f00140038001108e04ac098800106320d54ac794432ae212848f9806b001211140374009800201048ff800e800f0bf40299056800b00041828013000204440088fbe800300240008007002a014c08881390c460ae400d8005276603aca99802700e202a482294d500460084044858f003a15e40038391008611dc262803901450016004811100a60ae40008139002a001c00280432bda06ec0ee82c100de008c00e800707ee020c1388025045e038a012c007265a085c02a8f8a803b076c0ee8007098602d401c88810b6d0056003801d288600240298111000a37840df804308d2079a004c0050086006c000802526a2001c0048d75102a0a1c0bf8073288651bc2478579007a5c7a004c001004a4d44002801b0336001c0ee87910bbe0024a2193b301520f7c19f909309820052004c025000a001c3c882bb03b6077400093510086006c004825f0b2a13042f281bb00a247cc14a82e502f1009e31180eb06ea01c2012c02b00090026003833f1bfd000600480008047323c154401d914a0a1c6194009800e006c004801d04ae0c6c1a2802b038a35d466a817e803b006c00485590aa6001c19f825904f6037c06b400986260442000c5590ac2154c0038001050e27d400281dd07023772000c005000e00044fa85590ac2154c0ee83811abd00062b185590ac2154c00380df00021614002892703b607740a48026800f001c1438005008651bc0118009026a345c834801b067e0c4c001400980460014021801b003a539c004401d800e001400e817f03ba0a1c021946f1a02001c00e817f000a00ac08c81bb016a06f415c832705be010c143946f00b6098430480230c4607740058025055208fc2ab9567032a009e0808072804b001c0bf8005016a010c143946f00b616dc06c83bf004e0094a1b401d800e001414384c129ee539c00e800304e6484c190402d8a523a6409f4023800e0a1c002802b2cce00c200ad091212a3a0c8478f91076a0c5c7594007802a08140034015802a01042a38046802b539c01b4007800e0014011802a800f001401580072c7e056c1fe84010086157c1ea83d700b6018400a84c50c120bbca738476800f00140158007004734bc1698c5f005a002c0e380fd037d001e016802b0586066c0ad81dd004600d404d8e031d0a40bc82b82db27ba0c0c443900704422e7400340358046056c68b905680470774021801b005a00ac005819b05be0b4c16b8023006a011431182a9047e559c01f84c508464efc27d82a11d4643947d58b0b1d6500fe016815b0086077401180350056002c00d82df05ae011402d8261055208fc01f81bb18ea559c11080750c1211440cd84770a1a240c1d99437004a03cc0a38049058a04cc95386a50d22012ca9380dd1d35012e6e48da71c36032c70b40499e4238fc7af81511d65011619f9064806b00d4015402380560b5c169815b0086016c01680450242182408895ed00de012410f8023024d01268138e7d04e24042022c6230221002619f8008808707c40064037805a071a01ad667022100a64218028806701b40748033019e006c0578035008203943d587d70dc200dc9c5845a806f01b40748033019e0344036803700fe15d400d80af0f5616543ed86750faa1d2c2f79680806f006c01a804100da02bc25887ab0b2a1f6c33a87d50e9616242f680d12d824064066403380da03a4036801b015e00cc3118035008200dc22d8257208a0334b6280d0806b00cc02182b900da006c05780e9006a00dc22d82572bda0cd40b38063019e1eac07085c5015900de036801b015e1eb4072403580da03a402182b90336006c05780e5022e031c06d84a9006a116c2c582990c964de410587d70faa1f6c37087550e9619d451c834d01a6029c2428615075a069a01ac06d01d2036c21c801b015e12a4af6833502ce0384067961b008a0f6c0618035083a42cc06682151c1e446401b404380a601b4072801b015e0bf43d6904d066a116a01dc0430cf600ec8264043807603bc02182b903263fc2021c04303b6) (ReplayFast.packedGroup 3 0x33000600140008007036e0c5476e80092b6a211a004c001000e06dc0028edd062a58d40af4007801203bc007800d000e0014000801b00220ae4423802305d600e418c8595001605f40bd81b50086028c05b8294801700140008007001e00444238319001a0ae401c82eb001203bc011800b20e2058c2ca80050c465124100857521da466c05882951b6a0472008c0090002014c01d400980220104006800f000e000405c80052892002415c82eb00ae16540144011801a16dc0078007000202e4002802b03b6077402182b9002e04a41758039297e294c23b400f801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31466 : (runProg 6 (evenMask 217) (s31466,get4 s31466 0) p31466).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4519 := (m.poolC true [38, 42] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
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
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 63] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h31 h32 h46 h60 h64 h78 h86 h91 h96 h104 h106 h109 h111 h112 h120 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s31466 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4029 u78 78),(R (R Z7512 u28 28) u30 30),(R u1 Z4 1)⟩,⟨(R Z913 u86 86),Z4928,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1974 u104 104),Z5745,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2979 121),(R Z6843 u30 30),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u1 Z186 1),Z4250,(R (R Z7724 u28 28) u111 111),(R u1 Z186 1)⟩,⟨Z1161,(R Z5106 u86 86),Z1161,Z1161⟩,⟨Z2242,Z6110,Z2242,Z2242⟩,⟨Z3357,(R (R Z6991 u28 28) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z421 65),Z4620,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5263,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R Z2634 u59 59),(R Z6414 u31 31),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3591,(R (R Z7142 u31 31) u111 111),Z3591,Z3591⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4787 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1765,Z5540,Z1765,Z1765⟩,⟨Z2806,(R (R Z6658 u46 46) u104 104),Z2806,Z2806⟩,⟨Z3782,(R Z7334 u31 31),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4087,(R (R Z7633 u28 28) u30 30),(R u65 Z30 65)⟩,⟨Z970,Z4977,Z970,Z970⟩,⟨Z2034,(R Z5790 u109 109),Z2034,Z2034⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6882 u64 64) u111 111),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z244,(R Z4382 u106 106),(R (R Z7762 u30 30) u64 64),Z244⟩,⟨(R u32 Z1196 32),(R Z5142 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2321,Z6182,Z2321,Z2321⟩,⟨Z3424,(R (R Z7031 u46 46) u111 111),Z3424,Z3424⟩⟩,⟨⟨Z462,Z4702,Z462,Z462⟩,⟨Z1495,(R Z5290 u109 109),Z1495,Z1495⟩,⟨(R u60 Z2680 60),(R (R Z6494 u28 28) u30 30),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3637,(R Z7184 u46 46),Z3637,Z3637⟩⟩,⟨⟨Z709,(R Z4824 u78 78),Z709,Z709⟩,⟨Z1815,(R Z5565 u109 109),Z1815,Z1815⟩,⟨(R u117 Z2848 117),Z6719,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3833,(R (R Z7367 u31 31) u111 111),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4150 u86 86) u106 106),(R (R Z7677 u64 64) u104 104),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5013 u106 106) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2138,Z5862,Z2138,Z2138⟩,⟨Z3209,(R Z6914 u111 111),Z3209,Z3209⟩⟩,⟨⟨Z322,Z4511,(R Z7800 u111 111),Z322⟩,⟨(R u121 Z1280 121),(R (R Z5170 u86 86) u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 Z2493 112),Z6266,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3469,Z7070,Z3469,Z3469⟩⟩,⟨⟨(R Z544 u91 91),(R Z4740 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5363 u106 106),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u53 Z2729 53),(R Z6538 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3691,(R (R Z7239 u28 28) u31 31),Z3691,Z3691⟩⟩,⟨⟨Z743,(R (R Z4859 u78 78) u106 106),Z743,Z743⟩,⟨(R u68 Z1859 68),(R Z5670 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2926 57),(R Z6768 u28 28),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3873,(R Z7431 u111 111),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4199,(R (R (R Z7699 u28 28) u31 31) u104 104),(R u68 Z163 68)⟩,⟨Z1082,Z5056,Z1082,Z1082⟩,⟨(R Z2210 u59 59),(R Z6018 u111 111),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u120 (R u112 Z3298 112) 120),(R Z6942 u46 46),(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4569 u106 106),(R (R (R Z7837 u46 46) u104 104) u111 111),(R u4 Z352 4)⟩,⟨Z1332,(R Z5227 u109 109),Z1332,Z1332⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6322,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3540,(R (R Z7118 u28 28) u30 30),Z3540,Z3540⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4762 u78 78) u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1712,Z5407,Z1712,Z1712⟩,⟨(R u117 Z2750 117),(R (R Z6586 u31 31) u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3729,(R (R Z7282 u64 64) u104 104),Z3729,Z3729⟩⟩,⟨⟨(R u1 Z817 1),(R Z4893 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1928,(R (R Z5709 u106 106) u109 109),Z1928,Z1928⟩,⟨(R u121 Z2942 121),Z6798,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R Z3976 u78 78),(R (R Z7455 u31 31) u104 104),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4043 u78 78),(R (R Z7530 u30 30) u64 64),(R u1 Z14 1)⟩,⟨Z917,Z4935,Z917,Z917⟩,⟨Z1984,(R Z5756 u106 106),Z1984,Z1984⟩,⟨(R u121 Z3039 121),(R Z6849 u31 31),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4274 u106 106),(R (R (R Z7729 u28 28) u46 46) u64 64),(R u65 Z208 65)⟩,⟨Z1172,(R Z5113 u86 86),Z1172,Z1172⟩,⟨(R u60 Z2256 60),Z6138,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3376,(R (R Z7000 u30 30) u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z428 65),(R Z4644 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1464,(R (R Z5269 u106 106) u109 109),Z1464,Z1464⟩,⟨Z2647,Z6442,Z2647,Z2647⟩,⟨Z3613,(R Z7157 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z653,(R (R Z4791 u78 78) u109 109),Z653,Z653⟩,⟨Z1788,(R Z5545 u106 106),Z1788,Z1788⟩,⟨(R u53 Z2820 53),(R Z6673 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3787,(R (R Z7347 u28 28) u104 104),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4104,(R (R Z7640 u28 28) u111 111),(R u65 Z34 65)⟩,⟨(R u4 Z982 4),Z4993,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R Z2054 u48 48) u56 56),Z5805,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6890 u28 28),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4398,(R (R Z7768 u30 30) u64 64),(R (R Z275 u78 78) u86 86)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R (R Z5149 u86 86) u106 106) u109 109),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2413,Z6206,Z2413,Z2413⟩,⟨Z3441,Z7038,Z3441,Z3441⟩⟩,⟨⟨(R Z490 u106 106),Z4706,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1499,Z5302,Z1499,Z1499⟩,⟨Z2696,(R Z6506 u28 28),Z2696,Z2696⟩,⟨Z3645,Z7190,Z3645,Z3645⟩⟩,⟨⟨Z716,(R (R Z4841 u78 78) u109 109),Z716,Z716⟩,⟨(R u4 Z1825 4),Z5579,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2898 120),Z6733,(R u120 Z2898 120),(R u120 Z2898 120)⟩,⟨Z3840,(R (R Z7392 u46 46) u111 111),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4165 u86 86),(R (R Z7686 u64 64) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5020 u106 106),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2152,Z5970,Z2152,Z2152⟩,⟨(R (R (R Z3234 u31 31) u59 59) u64 64),(R Z6922 u30 30),(R (R (R Z3234 u31 31) u59 59) u64 64),(R (R (R Z3234 u31 31) u59 59) u64 64)⟩⟩,⟨⟨Z330,Z4517,(R Z7806 u104 104),Z330⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5182 u86 86),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z6280 u46 46),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3475,Z7077,Z3475,Z3475⟩⟩,⟨⟨(R u4 Z551 4),(R Z4745 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),Z5371,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨(R u53 Z2735 53),(R (R Z6553 u30 30) u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3708,(R (R Z7245 u28 28) u111 111),Z3708,Z3708⟩⟩,⟨⟨(R Z754 u111 111),(R (R Z4866 u78 78) u106 106),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u53 Z1874 53),Z5678,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2930 121),(R Z6775 u46 46),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3877,(R (R Z7438 u28 28) u104 104),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4217,(R (R (R Z7704 u28 28) u31 31) u64 64),(R u68 Z167 68)⟩,⟨(R Z1100 u30 30),(R (R Z5065 u86 86) u109 109),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2219,Z6038,Z2219,Z2219⟩,⟨Z3321,(R Z6960 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z366 68),(R Z4586 u106 106),(R (R Z7847 u64 64) u111 111),(R u68 Z366 68)⟩,⟨Z1337,Z5234,Z1337,Z1337⟩,⟨Z2582,(R Z6336 u46 46),Z2582,Z2582⟩,⟨Z3550,(R Z7123 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z602,(R Z4768 u78 78),Z602,Z602⟩,⟨Z1729,(R Z5522 u106 106),Z1729,Z1729⟩,⟨(R u53 Z2758 53),Z6610,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3737,Z7293,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z851 65),(R Z4905 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1948 u46 46),(R Z5716 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2946,(R Z6823 u104 104),Z2946,Z2946⟩,⟨(R Z3984 u78 78),(R Z7467 u64 64),(R Z3984 u78 78),(R Z3984 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4052 u86 86),(R (R Z7584 u28 28) u46 46),(R u65 Z22 65)⟩,⟨Z940,Z4951,Z940,Z940⟩,⟨Z2003,(R (R Z5763 u106 106) u109 109),Z2003,Z2003⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R Z6855 u31 31) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u65 Z218 65),Z4293,(R (R Z7736 u30 30) u31 31),(R u65 Z218 65)⟩,⟨Z1179,(R Z5129 u86 86),Z1179,Z1179⟩,⟨(R u112 Z2275 112),(R Z6153 u46 46),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3386,(R Z7010 u104 104),Z3386,Z3386⟩⟩,⟨⟨Z440,(R Z4648 u109 109),Z440,Z440⟩,⟨(R Z1472 u30 30),(R Z5276 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2661,Z6462,Z2661,Z2661⟩,⟨Z3617,(R (R Z7169 u46 46) u64 64),Z3617,Z3617⟩⟩,⟨⟨(R Z673 u30 30),(R Z4798 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1797,(R Z5551 u109 109),Z1797,Z1797⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6685 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3799,(R (R Z7353 u30 30) u31 31),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4122 u86 86),(R (R Z7651 u30 30) u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5002 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2086 57),Z5816,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),Z6901,(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z281,Z4416,(R (R (R Z7783 u31 31) u46 46) u104 104),Z281⟩,⟨(R u57 Z1245 57),(R (R Z5156 u86 86) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2417,(R Z6222 u111 111),Z2417,Z2417⟩,⟨Z3451,Z7053,Z3451,Z3451⟩⟩,⟨⟨(R u27 Z512 27),Z4730,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),Z5329,(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u120 Z2705 120),(R (R Z6518 u28 28) u46 46),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3674,Z7194,Z3674,Z3674⟩⟩,⟨⟨(R Z728 u31 31),(R Z4848 u78 78),(R Z728 u31 31),(R Z728 u31 31)⟩,⟨(R u4 Z1833 4),Z5654,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u120 Z2907 120),(R Z6739 u31 31),(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨Z3859,Z7399,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4170 u86 86),(R (R Z7690 u28 28) u30 30),(R u4 Z155 4)⟩,⟨(R u53 Z1043 53),Z5028,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2189,(R Z5989 u30 30),Z2189,Z2189⟩,⟨Z3255,(R Z6929 u111 111),Z3255,Z3255⟩⟩,⟨⟨(R u4 Z335 4),(R Z4523 u109 109),(R (R Z7819 u46 46) u104 104),(R u4 Z335 4)⟩,⟨Z1317,Z5196,Z1317,Z1317⟩,⟨(R u112 (R Z2506 u104 104) 112),Z6302,(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,⟨Z3498,Z7087,Z3498,Z3498⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4751 u78 78) u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1659,(R Z5376 u106 106),Z1659,Z1659⟩,⟨(R u117 Z2740 117),(R Z6561 u30 30),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3715,(R (R Z7256 u30 30) u64 64),Z3715,Z3715⟩⟩,⟨⟨Z758,(R Z4874 u78 78),Z758,Z758⟩,⟨(R u53 Z1891 53),(R Z5686 u109 109),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 Z2934 121),(R Z6782 u28 28),(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨Z3881,(R (R Z7443 u28 28) u64 64),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4222 u109 109),(R Z7713 u28 28),(R u68 Z171 68)⟩,⟨Z1135,(R Z5076 u86 86),Z1135,Z1135⟩,⟨Z2230,(R Z6068 u31 31),Z2230,Z2230⟩,⟨Z3333,(R Z6978 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R Z384 u104 104),Z4598,(R Z384 u104 104),(R Z384 u104 104)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R Z5250 u109 109),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩,⟨Z2602,(R Z6358 u28 28),Z2602,Z2602⟩,⟨Z3568,(R (R Z7128 u30 30) u31 31),Z3568,Z3568⟩⟩,⟨⟨Z607,(R (R Z4774 u78 78) u106 106),Z607,Z607⟩,⟨Z1738,Z5527,Z1738,Z1738⟩,⟨(R u53 Z2762 53),(R Z6626 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3753,(R Z7298 u31 31),Z3753,Z3753⟩⟩,⟨⟨Z877,(R Z4912 u86 86),Z877,Z877⟩,⟨Z1959,Z5723,Z1959,Z1959⟩,⟨(R u60 (R u57 Z2950 57) 60),(R (R Z6830 u28 28) u31 31),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩,⟨(R Z3996 u78 78),(R Z7474 u104 104),(R Z3996 u78 78),(R Z3996 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4076,(R (R Z7593 u30 30) u46 46),(R u65 Z26 65)⟩,⟨Z966,Z4970,Z966,Z966⟩,⟨(R Z2026 u104 104),(R Z5778 u106 106),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6873 u64 64) u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z230,Z4310,(R (R Z7747 u30 30) u64 64),Z230⟩,⟨(R u32 Z1184 32),(R Z5137 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2316 u46 46),(R Z6165 u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3415,(R Z7021 u64 64),Z3415,Z3415⟩⟩,⟨⟨Z452,Z4690,Z452,Z452⟩,⟨Z1481,Z5283,Z1481,Z1481⟩,⟨(R u60 Z2668 60),(R Z6489 u64 64),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3627,(R Z7178 u30 30),Z3627,Z3627⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4817 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1805,Z5558,Z1805,Z1805⟩,⟨(R u117 Z2844 117),(R (R Z6698 u46 46) u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3806,(R (R Z7359 u30 30) u111 111),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4135 u86 86),(R (R Z7659 u31 31) u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),Z5007,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2095 57),(R Z5830 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3204,(R Z6907 u30 30),Z3204,Z3204⟩⟩,⟨⟨Z306,Z4490,(R (R (R Z7791 u31 31) u46 46) u111 111),Z306⟩,⟨(R u121 Z1268 121),(R Z5163 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2421,(R Z6253 u30 30),Z2421,Z2421⟩,⟨Z3456,Z7063,Z3456,Z3456⟩⟩,⟨⟨Z532,(R Z4734 u78 78),Z532,Z532⟩,⟨Z1595,(R Z5353 u106 106),Z1595,Z1595⟩,⟨(R u53 Z2724 53),(R (R Z6530 u28 28) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3684,(R Z7201 u64 64),Z3684,Z3684⟩⟩,⟨⟨Z736,(R Z4853 u78 78),Z736,Z736⟩,⟨(R u4 Z1838 4),(R Z5663 u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R Z2911 u104 104) 120),(R Z6747 u64 64),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩,⟨Z3863,(R Z7424 u30 30),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4186 u86 86),(R (R (R Z7694 u28 28) u30 30) u111 111),(R u68 Z159 68)⟩,⟨(R u117 Z1065 117),Z5042,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2196,(R Z6006 u104 104),Z2196,Z2196⟩,⟨(R Z3261 u111 111),(R Z6937 u31 31),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u4 Z345 4),Z4551,(R (R Z7829 u46 46) u64 64),(R u4 Z345 4)⟩,⟨Z1327,Z5223,Z1327,Z1327⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6310 u30 30),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3530,(R Z7108 u30 30),Z3530,Z3530⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4757 u78 78) u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u65 Z1692 65),Z5389,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2745 117),(R (R Z6568 u30 30) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3722,(R Z7268 u46 46),Z3722,Z3722⟩⟩,⟨⟨(R Z780 u48 48),(R (R Z4881 u78 78) u109 109),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u117 Z1909 117),Z5700,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2938 121),Z6788,(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨Z3885,(R (R Z7449 u30 30) u46 46),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z175,Z4245,(R (R (R Z7719 u28 28) u46 46) u104 104),Z175⟩,⟨(R Z1155 u31 31),(R Z5087 u86 86),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2238 u111 111),(R Z6086 u46 46),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3351,(R Z6985 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z398 1),Z4613,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),(R Z5258 u106 106),(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩,⟨Z2610,Z6402,Z2610,Z2610⟩,⟨Z3575,(R (R Z7136 u30 30) u64 64),Z3575,Z3575⟩⟩,⟨⟨Z621,(R Z4779 u78 78),Z621,Z621⟩,⟨Z1761,Z5533,Z1761,Z1761⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6642 u111 111),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3775,(R Z7304 u111 111),Z3775,Z3775⟩⟩,⟨⟨Z888,(R Z4920 u86 86),Z888,Z888⟩,⟨Z1970,(R Z5731 u109 109),Z1970,Z1970⟩,⟨(R u57 Z2954 57),(R (R Z6835 u28 28) u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩,⟨(R (R Z4018 u78 78) u109 109),(R (R Z7485 u46 46) u64 64),(R (R Z4018 u78 78) u109 109),(R (R Z4018 u78 78) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4032 u78 78),(R (R Z7518 u28 28) u46 46),(R u1 Z11 1)⟩,⟨Z914,(R Z4929 u109 109),Z914,Z914⟩,⟨(R Z1976 u104 104),Z5746,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2981 121),(R (R Z6844 u30 30) u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4252,(R (R Z7726 u28 28) u64 64),(R u65 Z202 65)⟩,⟨Z1163,(R (R Z5107 u86 86) u109 109),Z1163,Z1163⟩,⟨(R u60 Z2245 60),(R Z6125 u28 28),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3359,(R (R Z6992 u30 30) u31 31),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z422 65),(R Z4629 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5266,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2635 u59 59),Z6418,(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3593,(R (R Z7144 u31 31) u64 64),Z3593,Z3593⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4788 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1771,Z5541,Z1771,Z1771⟩,⟨(R u53 Z2817 53),(R (R Z6662 u104 104) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3783,(R Z7339 u46 46),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4088,(R (R Z7634 u28 28) u31 31),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),Z4978,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z5791 u109 109),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6884,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z248,(R Z4384 u106 106),(R (R (R Z7763 u30 30) u46 46) u111 111),Z248⟩,⟨(R Z1205 u56 56),(R Z5146 u86 86),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u112 Z2388 112),(R Z6193 u30 30),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3425,(R (R Z7033 u46 46) u64 64),Z3425,Z3425⟩⟩,⟨⟨Z464,Z4703,Z464,Z464⟩,⟨Z1496,(R Z5291 u109 109),Z1496,Z1496⟩,⟨(R u60 Z2681 60),(R (R Z6497 u28 28) u31 31),(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3641,(R Z7185 u111 111),Z3641,Z3641⟩⟩,⟨⟨Z710,(R Z4825 u78 78),Z710,Z710⟩,⟨Z1816,Z5572,Z1816,Z1816⟩,⟨(R u120 Z2890 120),(R Z6720 u28 28),(R u120 Z2890 120),(R u120 Z2890 120)⟩,⟨Z3835,(R (R Z7369 u31 31) u64 64),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4151 u86 86) u106 106),(R Z7681 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1023,(R Z5015 u106 106),Z1023,Z1023⟩,⟨Z2140,Z5868,Z2140,Z2140⟩,⟨Z3211,(R Z6916 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z327,Z4512,Z7801,Z327⟩,⟨Z1288,(R (R Z5171 u86 86) u109 109),Z1288,Z1288⟩,⟨(R u112 Z2496 112),(R Z6270 u104 104),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3470,(R Z7071 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4741 u78 78) u106 106),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1603 u96 96),Z5364,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u53 Z2731 53),(R Z6541 u30 30),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3692,(R Z7241 u28 28),Z3692,Z3692⟩⟩,⟨⟨Z745,(R (R (R Z4860 u78 78) u106 106) u109 109),Z745,Z745⟩,⟨(R u68 Z1860 68),(R Z5671 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2927 57),(R Z6769 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3874,(R Z7433 u64 64),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4206,(R (R Z7700 u28 28) u31 31),(R u68 Z164 68)⟩,⟨Z1088,(R Z5059 u86 86),Z1088,Z1088⟩,⟨(R Z2212 u59 59),(R Z6026 u64 64),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u120 (R u112 Z3304 112) 120),(R Z6943 u111 111),(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4570 u106 106),(R (R Z7838 u46 46) u104 104),(R u4 Z353 4)⟩,⟨Z1333,Z5229,Z1333,Z1333⟩,⟨Z2560,(R Z6326 u104 104),Z2560,Z2560⟩,⟨Z3545,(R (R Z7119 u28 28) u31 31),Z3545,Z3545⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4763 u78 78) u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1717,Z5411,Z1717,Z1717⟩,⟨(R u117 Z2751 117),(R (R Z6592 u31 31) u111 111),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3732,(R (R Z7287 u46 46) u111 111),Z3732,Z3732⟩⟩,⟨⟨(R u1 Z819 1),(R Z4896 u78 78),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1937,(R Z5711 u106 106),Z1937,Z1937⟩,⟨(R u121 Z2943 121),(R Z6814 u46 46),(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R (R Z3979 u78 78) u86 86),(R (R Z7457 u31 31) u46 46),(R (R Z3979 u78 78) u86 86),(R (R Z3979 u78 78) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4044 u78 78),(R (R Z7535 u31 31) u46 46),(R u1 Z18 1)⟩,⟨(R u27 Z922 27),Z4941,(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1985,(R Z5759 u106 106),Z1985,Z1985⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R Z6850 u31 31) u104 104),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z212 65),Z4278,(R (R (R Z7731 u28 28) u64 64) u111 111),(R u65 Z212 65)⟩,⟨Z1176,(R Z5114 u86 86),Z1176,Z1176⟩,⟨(R u60 Z2258 60),Z6142,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3382,(R (R Z7005 u31 31) u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z430 65),(R Z4645 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1469 u30 30) u31 31),(R Z5271 u106 106),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2649,(R Z6446 u64 64),Z2649,Z2649⟩,⟨Z3614,(R (R Z7160 u104 104) u111 111),Z3614,Z3614⟩⟩,⟨⟨Z654,(R Z4793 u78 78),Z654,Z654⟩,⟨Z1789,(R Z5546 u106 106),Z1789,Z1789⟩,⟨(R u53 Z2821 53),(R Z6674 u46 46),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3789,(R (R Z7349 u28 28) u46 46),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z35,Z4116,(R Z7641 u28 28),Z35⟩,⟨(R u4 Z986 4),(R Z4994 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z2055 u48 48) u56 56),Z5806,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6895 u104 104),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z276 u78 78),Z4402,(R (R Z7772 u31 31) u46 46),(R Z276 u78 78)⟩,⟨Z1235,(R (R Z5151 u86 86) u106 106),Z1235,Z1235⟩,⟨Z2414,(R Z6210 u104 104),Z2414,Z2414⟩,⟨Z3443,(R Z7043 u30 30),Z3443,Z3443⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4707,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1533,Z5305,Z1533,Z1533⟩,⟨(R u120 Z2698 120),(R (R Z6510 u28 28) u104 104),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3647,(R Z7191 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z718,(R Z4843 u78 78),Z718,Z718⟩,⟨(R u4 Z1827 4),Z5580,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2900 120),Z6734,(R u120 Z2900 120),(R u120 Z2900 120)⟩,⟨Z3841,(R (R Z7394 u46 46) u64 64),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4166 u86 86),(R Z7687 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1033 53),(R Z5021 u109 109),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R Z2157 u46 46),Z5974,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3237 u31 31) u59 59),(R Z6923 u31 31),(R (R Z3237 u31 31) u59 59),(R (R Z3237 u31 31) u59 59)⟩⟩,⟨⟨Z332,Z4519,Z7810,Z332⟩,⟨(R Z1313 u30 30),(R Z5185 u86 86),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6282 u111 111),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3489,(R Z7078 u46 46),Z3489,Z3489⟩⟩,⟨⟨(R u4 Z555 4),(R Z4746 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5372,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨(R u53 Z2736 53),(R (R Z6554 u30 30) u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3710,(R (R Z7247 u28 28) u64 64),Z3710,Z3710⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z4867 u78 78) u106 106),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u53 Z1877 53),Z5679,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u121 Z2931 121),(R Z6776 u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨Z3878,(R Z7439 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4218,(R (R Z7708 u28 28) u46 46),(R u68 Z168 68)⟩,⟨(R Z1101 u30 30),(R Z5067 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2223,Z6042,Z2223,Z2223⟩,⟨Z3323,(R Z6970 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z371 68),(R Z4587 u106 106),(R (R (R Z7850 u46 46) u64 64) u111 111),(R u68 Z371 68)⟩,⟨Z1338,Z5247,Z1338,Z1338⟩,⟨Z2585,(R Z6338 u111 111),Z2585,Z2585⟩,⟨Z3563,(R (R Z7124 u28 28) u46 46),Z3563,Z3563⟩⟩,⟨⟨Z603,(R Z4770 u78 78),Z603,Z603⟩,⟨Z1734,Z5523,Z1734,Z1734⟩,⟨(R u53 Z2759 53),(R Z6614 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3738,Z7295,Z3738,Z3738⟩⟩,⟨⟨Z859,(R Z4907 u86 86),Z859,Z859⟩,⟨(R Z1949 u46 46),(R Z5717 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z6825 u46 46),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩,⟨(R Z3993 u78 78),(R Z7468 u104 104),(R Z3993 u78 78),(R Z3993 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4056,(R Z7586 u28 28),(R u65 Z23 65)⟩,⟨Z950,Z4967,Z950,Z950⟩,⟨Z2016,(R (R Z5766 u106 106) u109 109),Z2016,Z2016⟩,⟨(R u60 (R (R Z3076 u28 28) u59 59) 60),(R Z6862 u64 64),(R u60 (R (R Z3076 u28 28) u59 59) 60),(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩⟩,⟨⟨(R u65 Z219 65),Z4294,(R (R (R Z7737 u30 30) u31 31) u46 46),(R u65 Z219 65)⟩,⟨Z1180,(R (R Z5130 u86 86) u109 109),Z1180,Z1180⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6154 u46 46),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3390,(R Z7013 u111 111),Z3390,Z3390⟩⟩,⟨⟨Z446,Z4673,Z446,Z446⟩,⟨Z1475,(R Z5277 u109 109),Z1475,Z1475⟩,⟨Z2662,Z6466,Z2662,Z2662⟩,⟨Z3618,(R (R Z7171 u64 64) u111 111),Z3618,Z3618⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4814 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1799,Z5553,Z1799,Z1799⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6686 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,⟨Z3800,(R (R Z7356 u30 30) u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4126 u86 86),(R (R Z7654 u31 31) u104 104),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),Z5003,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2089 57),(R Z5823 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3197,Z6902,Z3197,Z3197⟩⟩,⟨⟨Z301,Z4418,(R (R (R Z7784 u31 31) u104 104) u111 111),Z301⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5157 u86 86) u109 109),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2418,Z6234,Z2418,Z2418⟩,⟨Z3452,(R Z7057 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z515,Z4731,Z515,Z515⟩,⟨(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z5332 u109 109),(R (R (R Z1552 u78 78) u86 86) u96 96),(R (R (R Z1552 u78 78) u86 86) u96 96)⟩,⟨(R Z2716 u124 124),(R (R Z6521 u28 28) u111 111),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3675,Z7197,Z3675,Z3675⟩⟩,⟨⟨Z732,(R (R Z4849 u78 78) u106 106),Z732,Z732⟩,⟨(R u4 Z1834 4),(R Z5655 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 (R Z2908 u104 104) 120),Z6743,(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩,⟨Z3860,(R Z7401 u30 30),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4181 u86 86),(R (R (R Z7691 u28 28) u30 30) u104 104),(R u4 Z156 4)⟩,⟨Z1044,(R Z5031 u109 109),Z1044,Z1044⟩,⟨Z2190,(R Z5994 u31 31),Z2190,Z2190⟩,⟨(R Z3258 u111 111),Z6934,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u4 Z339 4),Z4533,(R (R Z7822 u64 64) u104 104),(R u4 Z339 4)⟩,⟨Z1320,(R Z5200 u109 109),Z1320,Z1320⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6305 u28 28),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3521,(R Z7091 u46 46),Z3521,Z3521⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4752 u78 78) u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u1 Z1663 1),(R Z5381 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2741 117),(R (R Z6565 u30 30) u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3718,(R (R Z7261 u31 31) u46 46),Z3718,Z3718⟩⟩,⟨⟨(R u32 Z761 32),(R Z4875 u78 78),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u117 Z1900 117),Z5693,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2935 121),(R Z6783 u30 30),(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨Z3882,(R (R Z7444 u30 30) u31 31),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4230,(R (R Z7714 u28 28) u46 46),(R u68 Z172 68)⟩,⟨(R Z1151 u31 31),(R Z5077 u86 86),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2235,Z6070,Z2235,Z2235⟩,⟨Z3337,(R Z6981 u64 64),Z3337,Z3337⟩⟩,⟨⟨Z387,Z4600,Z387,Z387⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z5253,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩,⟨Z2607,(R Z6361 u30 30),Z2607,Z2607⟩,⟨Z3570,(R (R Z7131 u30 30) u104 104),Z3570,Z3570⟩⟩,⟨⟨Z609,(R Z4775 u78 78),Z609,Z609⟩,⟨Z1744,Z5530,Z1744,Z1744⟩,⟨(R u53 Z2763 53),(R Z6630 u104 104),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3754,Z7299,Z3754,Z3754⟩⟩,⟨⟨Z879,(R (R Z4913 u86 86) u109 109),Z879,Z879⟩,⟨Z1967,Z5724,Z1967,Z1967⟩,⟨(R u57 Z2951 57),(R Z6831 u28 28),(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R Z4008 u78 78),(R (R Z7478 u64 64) u104 104),(R Z4008 u78 78),(R Z4008 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4080,(R (R Z7596 u30 30) u64 64),(R u65 Z27 65)⟩,⟨(R Z967 u91 91),(R Z4971 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5781 u106 106),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6878 u46 46) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z237,Z4311,(R (R Z7753 u30 30) u64 64),Z237⟩,⟨(R u32 Z1187 32),(R (R Z5138 u86 86) u106 106),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2318 u46 46),(R Z6166 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3417,(R (R Z7023 u46 46) u104 104),Z3417,Z3417⟩⟩,⟨⟨Z456,Z4691,Z456,Z456⟩,⟨Z1484,Z5284,Z1484,Z1484⟩,⟨Z2670,(R Z6491 u64 64),Z2670,Z2670⟩,⟨Z3632,(R Z7179 u31 31),Z3632,Z3632⟩⟩,⟨⟨Z705,(R (R Z4818 u78 78) u109 109),Z705,Z705⟩,⟨Z1808,(R Z5560 u109 109),Z1808,Z1808⟩,⟨(R u117 Z2845 117),(R (R Z6699 u46 46) u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3809,(R (R Z7361 u30 30) u64 64),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4142 u86 86),(R Z7666 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),Z5010,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2102 57),(R Z5831 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3205,(R Z6908 u31 31),Z3205,Z3205⟩⟩,⟨⟨Z315,Z4493,(R (R (R Z7793 u31 31) u46 46) u64 64),Z315⟩,⟨(R u121 Z1270 121),(R Z5164 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2423 u48 48),(R Z6254 u30 30),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3458,(R Z7064 u46 46),Z3458,Z3458⟩⟩,⟨⟨(R Z540 u91 91),(R Z4735 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1599,Z5354,Z1599,Z1599⟩,⟨(R u53 Z2725 53),(R (R Z6531 u28 28) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3686,(R Z7226 u64 64),Z3686,Z3686⟩⟩,⟨⟨Z737,(R Z4854 u78 78),Z737,Z737⟩,⟨(R u68 Z1848 68),(R (R Z5664 u106 106) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2916 57),(R Z6754 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3864,(R Z7425 u31 31),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4190,(R (R Z7695 u28 28) u30 30),(R u68 Z160 68)⟩,⟨(R u117 Z1067 117),Z5045,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2198,Z6010,Z2198,Z2198⟩,⟨(R Z3263 u111 111),Z6938,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4554 u106 106),(R (R Z7831 u64 64) u111 111),(R u4 Z346 4)⟩,⟨Z1328,Z5224,Z1328,Z1328⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6314 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3531,(R Z7109 u31 31),Z3531,Z3531⟩⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u65 Z1698 65),(R Z5391 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2747 117),(R Z6570 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3725,(R Z7271 u64 64),Z3725,Z3725⟩⟩,⟨⟨(R u112 Z791 112),(R (R Z4882 u78 78) u109 109),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u117 Z1913 117),Z5701,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2939 121),(R Z6789 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩,⟨Z3886,(R (R Z7450 u30 30) u111 111),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4246,(R (R (R Z7720 u28 28) u104 104) u111 111),(R u1 Z176 1)⟩,⟨Z1157,(R Z5103 u86 86),Z1157,Z1157⟩,⟨Z2239,(R Z6090 u111 111),Z2239,Z2239⟩,⟨Z3352,(R (R Z6986 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z404 1),Z4615,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5259,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2611,(R Z6406 u28 28),Z2611,Z2611⟩,⟨Z3577,(R Z7138 u31 31),Z3577,Z3577⟩⟩,⟨⟨Z637,(R Z4782 u78 78),Z637,Z637⟩,⟨(R Z1762 u106 106),(R Z5534 u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2784 117),Z6646,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3776,(R Z7306 u64 64),Z3776,Z3776⟩⟩,⟨⟨Z899,Z4921,Z899,Z899⟩,⟨(R Z1971 u104 104),Z5738,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u57 Z2955 57),(R (R Z6836 u28 28) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨(R (R Z4020 u78 78) u109 109),(R (R Z7487 u64 64) u111 111),(R (R Z4020 u78 78) u109 109),(R (R Z4020 u78 78) u109 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4041 u78 78),(R (R Z7521 u28 28) u64 64),(R u1 Z12 1)⟩,⟨(R Z915 u86 86),Z4931,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1977,Z5752,Z1977,Z1977⟩,⟨(R u121 Z3036 121),(R (R Z6845 u30 30) u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z206 65),Z4266,(R (R (R Z7727 u28 28) u46 46) u111 111),(R u65 Z206 65)⟩,⟨Z1164,(R Z5109 u86 86),Z1164,Z1164⟩,⟨(R u60 Z2250 60),(R Z6129 u30 30),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3373,(R (R Z6997 u30 30) u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z424 65),(R Z4631 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5267,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R Z2639 u59 59),Z6422,(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3595,(R Z7151 u64 64),Z3595,Z3595⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4789 u78 78) u106 106),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1782,(R Z5542 u106 106),Z1782,Z1782⟩,⟨(R u53 Z2818 53),(R Z6666 u104 104),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3784,(R Z7342 u64 64),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4092 u109 109),(R (R Z7637 u28 28) u104 104),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),Z4991,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2052 u48 48),(R Z5794 u109 109),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3158,Z6885,Z3158,Z3158⟩⟩,⟨⟨Z249,Z4386,(R (R (R Z7765 u30 30) u46 46) u64 64),Z249⟩,⟨(R u120 Z1215 120),(R Z5147 u86 86),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z6200 u31 31),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3427,(R (R Z7035 u64 64) u111 111),Z3427,Z3427⟩⟩,⟨⟨Z469,Z4704,Z469,Z469⟩,⟨Z1497,Z5298,Z1497,Z1497⟩,⟨(R Z2689 u56 56),(R (R Z6498 u28 28) u31 31),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3642,(R Z7187 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z712,(R (R Z4839 u78 78) u106 106),Z712,Z712⟩,⟨Z1817,Z5575,Z1817,Z1817⟩,⟨(R u120 Z2892 120),(R Z6721 u30 30),(R u120 Z2892 120),(R u120 Z2892 120)⟩,⟨Z3837,(R Z7380 u111 111),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4154 u86 86),(R (R Z7682 u46 46) u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5016 u106 106),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2145,(R Z5914 u30 30),Z2145,Z2145⟩,⟨(R (R Z3232 u59 59) u64 64),Z6917,(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨Z328,(R Z4513 u106 106),(R Z7803 u104 104),Z328⟩,⟨Z1296,(R Z5178 u86 86),Z1296,Z1296⟩,⟨(R u112 Z2499 112),Z6274,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3471,(R Z7072 u30 30),Z3471,Z3471⟩⟩,⟨⟨Z546,(R Z4742 u78 78),Z546,Z546⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5365 u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u53 Z2732 53),(R (R Z6545 u30 30) u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3696,(R Z7243 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z748,(R (R Z4862 u78 78) u106 106),Z748,Z748⟩,⟨(R u68 Z1864 68),(R Z5672 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2928 57),(R Z6770 u31 31),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3875,(R (R Z7434 u28 28) u30 30),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4210,(R (R (R Z7701 u28 28) u31 31) u46 46),(R u68 Z165 68)⟩,⟨(R Z1097 u30 30),(R (R Z5063 u86 86) u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2215 u59 59),Z6030,(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨Z3317,(R Z6945 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u68 Z361 68),(R Z4582 u106 106),(R (R (R Z7839 u46 46) u64 64) u104 104),(R u68 Z361 68)⟩,⟨Z1335,Z5230,Z1335,Z1335⟩,⟨Z2576,Z6330,Z2576,Z2576⟩,⟨Z3547,(R Z7120 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4766 u78 78) u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1718,Z5417,Z1718,Z1718⟩,⟨(R u117 Z2752 117),Z6602,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3733,(R (R Z7289 u46 46) u64 64),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z840 65),(R Z4897 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1940,(R Z5712 u106 106),Z1940,Z1940⟩,⟨(R u121 Z2944 121),(R Z6819 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R (R Z3980 u78 78) u86 86),(R (R Z7458 u31 31) u111 111),(R (R Z3980 u78 78) u86 86),(R (R Z3980 u78 78) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4047 u78 78),(R Z7567 u28 28),(R u65 Z20 65)⟩,⟨(R u27 Z928 27),Z4943,(R u27 Z928 27),(R u27 Z928 27)⟩,⟨Z1986,(R Z5760 u106 106),Z1986,Z1986⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z6852 u31 31) u46 46),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4282 u109 109),(R (R Z7732 u28 28) u64 64),(R u65 Z213 65)⟩,⟨Z1177,(R Z5127 u86 86),Z1177,Z1177⟩,⟨(R Z2264 u48 48),(R Z6146 u104 104),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3384,(R (R Z7008 u31 31) u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z431 65),(R Z4646 u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5272 u106 106),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2658,(R Z6450 u28 28),Z2658,Z2658⟩,⟨Z3615,(R (R Z7162 u64 64) u104 104),Z3615,Z3615⟩⟩,⟨⟨Z657,(R Z4794 u78 78),Z657,Z657⟩,⟨Z1790,(R Z5549 u106 106),Z1790,Z1790⟩,⟨(R u53 Z2822 53),(R Z6678 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3791,(R (R Z7350 u28 28) u111 111),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4118,(R (R Z7642 u28 28) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),Z5000,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2056 u48 48) u56 56),Z5809,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6897 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4404,(R (R Z7773 u31 31) u111 111),(R (R Z279 u78 78) u86 86)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5152 u86 86) u106 106),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2415,Z6214,Z2415,Z2415⟩,⟨Z3445,Z7048,Z3445,Z3445⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4708,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u96 96),Z5306,(R (R (R Z1547 u78 78) u86 86) u96 96),(R (R (R Z1547 u78 78) u86 86) u96 96)⟩,⟨(R u120 Z2699 120),(R Z6514 u28 28),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3651,(R Z7192 u30 30),Z3651,Z3651⟩⟩,⟨⟨Z720,(R Z4844 u78 78),Z720,Z720⟩,⟨(R u4 Z1828 4),Z5586,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2903 120),(R Z6737 u28 28),(R u120 Z2903 120),(R u120 Z2903 120)⟩,⟨Z3854,(R (R Z7396 u64 64) u111 111),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4167 u86 86),(R (R (R Z7688 u28 28) u30 30) u31 31),(R u4 Z153 4)⟩,⟨(R u53 Z1038 53),Z5023,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2159 u46 46),(R Z5985 u28 28),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3244,Z6924,Z3244,Z3244⟩⟩,⟨⟨Z333,Z4520,(R (R Z7814 u46 46) u64 64),Z333⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5186 u86 86),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6294,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3491,(R Z7079 u111 111),Z3491,Z3491⟩⟩,⟨⟨(R u4 Z557 4),(R Z4749 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R Z5373 u106 106),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64)⟩,⟨(R u117 Z2737 117),(R (R Z6556 u30 30) u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3712,(R (R Z7253 u30 30) u46 46),Z3712,Z3712⟩⟩,⟨⟨(R Z756 u111 111),(R (R Z4868 u78 78) u109 109),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u53 Z1879 53),(R Z5682 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2932 121),(R Z6778 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨Z3879,(R (R Z7440 u28 28) u46 46),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4219,(R (R Z7711 u28 28) u64 64),(R u68 Z169 68)⟩,⟨(R Z1102 u30 30),(R Z5071 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2224,Z6054,Z2224,Z2224⟩,⟨Z3325,(R Z6972 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R u68 Z372 68),(R Z4589 u109 109),(R (R Z7852 u64 64) u111 111),(R u68 Z372 68)⟩,⟨Z1339,(R Z5248 u106 106),Z1339,Z1339⟩,⟨Z2598,Z6342,Z2598,Z2598⟩,⟨Z3564,(R (R Z7125 u28 28) u111 111),Z3564,Z3564⟩⟩,⟨⟨Z605,(R Z4772 u78 78),Z605,Z605⟩,⟨Z1735,(R Z5524 u109 109),Z1735,Z1735⟩,⟨(R u53 Z2760 53),(R Z6618 u111 111),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3739,(R Z7296 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z864,(R Z4910 u86 86),Z864,Z864⟩,⟨Z1955,Z5719,Z1955,Z1955⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z6828 u64 64),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩,⟨(R Z3994 u78 78),Z7469,(R Z3994 u78 78),(R Z3994 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4066,(R (R Z7587 u28 28) u64 64),(R u65 Z24 65)⟩,⟨Z956,Z4968,Z956,Z956⟩,⟨Z2022,(R (R Z5767 u106 106) u109 109),Z2022,Z2022⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R Z6868 u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z225,Z4306,(R (R (R Z7738 u30 30) u31 31) u111 111),Z225⟩,⟨Z1181,(R Z5132 u86 86),Z1181,Z1181⟩,⟨Z2308,(R Z6158 u111 111),Z2308,Z2308⟩,⟨Z3412,(R Z7018 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z447,Z4686,Z447,Z447⟩,⟨Z1476,Z5279,Z1476,Z1476⟩,⟨Z2665,(R Z6470 u104 104),Z2665,Z2665⟩,⟨Z3619,Z7173,Z3619,Z3619⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4815 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1802,Z5554,Z1802,Z1802⟩,⟨(R u120 (R u117 Z2836 117) 120),(R (R Z6690 u46 46) u111 111),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨Z3801,(R Z7357 u30 30),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4133 u86 86),(R (R Z7656 u31 31) u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R Z5004 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2091 57),(R Z5826 u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3200,Z6904,Z3200,Z3200⟩⟩,⟨⟨Z302,Z4420,(R (R (R Z7786 u31 31) u64 64) u104 104),Z302⟩,⟨(R u57 (R u27 Z1250 27) 57),(R Z5159 u86 86),(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2419,(R Z6249 u28 28),Z2419,Z2419⟩,⟨Z3454,(R Z7058 u30 30),Z3454,Z3454⟩⟩,⟨⟨Z523,Z4732,Z523,Z523⟩,⟨Z1593,Z5339,Z1593,Z1593⟩,⟨(R u53 Z2721 53),(R Z6526 u28 28),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3677,(R Z7198 u46 46),Z3677,Z3677⟩⟩,⟨⟨Z733,(R Z4850 u78 78),Z733,Z733⟩,⟨(R u4 Z1836 4),Z5661,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 (R Z2909 u104 104) 120),(R Z6744 u46 46),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩,⟨Z3861,Z7411,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4182 u86 86),(R (R Z7692 u28 28) u30 30),(R u4 Z157 4)⟩,⟨(R u117 Z1062 117),(R Z5034 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2193,Z5998,Z2193,Z2193⟩,⟨Z3259,(R Z6935 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R u4 Z340 4),Z4546,(R Z7824 u111 111),(R u4 Z340 4)⟩,⟨Z1325,Z5206,Z1325,Z1325⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6306 u28 28),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3527,(R Z7094 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4754 u78 78) u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1680,(R Z5382 u109 109),Z1680,Z1680⟩,⟨(R u117 Z2742 117),(R (R Z6566 u30 30) u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3719,(R (R Z7262 u31 31) u111 111),Z3719,Z3719⟩⟩,⟨⟨(R u32 Z770 32),(R (R Z4877 u78 78) u109 109),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u117 Z1903 117),Z5696,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2936 121),(R Z6784 u31 31),(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨Z3883,(R (R Z7447 u30 30) u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4234,(R (R Z7715 u28 28) u111 111),(R u68 Z173 68)⟩,⟨(R Z1153 u31 31),(R (R Z5080 u86 86) u109 109),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2236 u111 111),(R Z6078 u104 104),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3339,(R (R Z6982 u28 28) u30 30),Z3339,Z3339⟩⟩,⟨⟨(R u1 Z389 1),Z4601,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z5256,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨Z2608,Z6370,Z2608,Z2608⟩,⟨Z3572,(R (R Z7133 u30 30) u46 46),Z3572,Z3572⟩⟩,⟨⟨Z615,(R (R Z4776 u78 78) u109 109),Z615,Z615⟩,⟨Z1750,Z5531,Z1750,Z1750⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6634,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3756,Z7302,Z3756,Z3756⟩⟩,⟨⟨Z882,(R Z4915 u86 86),Z882,Z882⟩,⟨Z1968,(R Z5726 u109 109),Z1968,Z1968⟩,⟨(R u57 Z2952 57),(R (R Z6833 u28 28) u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨(R (R Z4012 u78 78) u106 106),(R Z7480 u111 111),(R (R Z4012 u78 78) u106 106),(R (R Z4012 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4082 u106 106),(R (R Z7601 u31 31) u46 46),(R u65 Z28 65)⟩,⟨(R Z968 u91 91),Z4973,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z5782 u106 106),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6879 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z238,Z4374,(R (R (R Z7758 u30 30) u64 64) u104 104),Z238⟩,⟨(R u32 Z1190 32),(R Z5139 u86 86),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R Z2319 u46 46),Z6170,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3420,(R (R Z7026 u64 64) u104 104),Z3420,Z3420⟩⟩,⟨⟨Z459,Z4692,Z459,Z459⟩,⟨Z1487,(R Z5286 u109 109),Z1487,Z1487⟩,⟨(R u60 Z2674 60),(R Z6492 u64 64),(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3633,Z7180,Z3633,Z3633⟩⟩,⟨⟨Z706,(R Z4820 u78 78),Z706,Z706⟩,⟨Z1813,(R Z5561 u109 109),Z1813,Z1813⟩,⟨(R u117 Z2846 117),(R Z6710 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3823,(R (R Z7364 u31 31) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4146 u86 86),(R Z7672 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),Z5011,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u121 Z2123 121),(R Z5837 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3206,Z6909,Z3206,Z3206⟩⟩,⟨⟨Z316,Z4509,(R (R (R Z7795 u31 31) u64 64) u111 111),Z316⟩,⟨(R u121 Z1271 121),(R (R Z5166 u86 86) u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2426 u48 48),(R Z6260 u31 31),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3462,(R Z7065 u111 111),Z3462,Z3462⟩⟩,⟨⟨Z541,(R Z4737 u78 78),Z541,Z541⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5355 u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2726 53),(R (R Z6533 u30 30) u31 31),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3689,(R Z7237 u64 64),Z3689,Z3689⟩⟩,⟨⟨Z739,(R Z4857 u78 78),Z739,Z739⟩,⟨(R u68 Z1853 68),(R Z5666 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2917 57),Z6759,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3866,(R Z7428 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4197,(R (R (R Z7696 u28 28) u30 30) u64 64),(R u68 Z161 68)⟩,⟨(R u117 Z1069 117),Z5046,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2202,(R Z6014 u46 46),Z2202,Z2202⟩,⟨(R u120 Z3292 120),Z6939,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4558 u106 106) u109 109),(R (R Z7834 u104 104) u111 111),(R u4 Z347 4)⟩,⟨Z1330,(R Z5225 u106 106),Z1330,Z1330⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6316 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3534,(R Z7114 u46 46),Z3534,Z3534⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4759 u78 78) u86 86),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u65 Z1700 65),(R Z5392 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2748 117),(R (R Z6578 u31 31) u104 104),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3726,(R Z7275 u111 111),Z3726,Z3726⟩⟩,⟨⟨(R u112 Z793 112),(R Z4889 u78 78),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R Z1919 u109 109),Z5707,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2940 121),(R Z6790 u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩,⟨Z3907,(R (R Z7452 u30 30) u64 64),Z3907,Z3907⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4247,(R (R (R Z7722 u28 28) u64 64) u104 104),(R u1 Z180 1)⟩,⟨Z1158,(R Z5104 u86 86),Z1158,Z1158⟩,⟨(R Z2240 u111 111),Z6094,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3353,(R (R Z6988 u28 28) u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z415 65),Z4616,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5260 u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2613,(R Z6409 u30 30),Z2613,Z2613⟩,⟨Z3579,(R (R Z7139 u31 31) u104 104),Z3579,Z3579⟩⟩,⟨⟨Z639,(R Z4783 u78 78),Z639,Z639⟩,⟨(R Z1763 u106 106),Z5536,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2785 117),(R Z6650 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3778,(R Z7328 u46 46),Z3778,Z3778⟩⟩,⟨⟨Z905,Z4923,Z905,Z905⟩,⟨(R Z1972 u104 104),Z5741,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u57 Z2956 57),(R (R Z6838 u28 28) u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩,⟨(R Z4026 u78 78),(R Z7490 u28 28),(R Z4026 u78 78),(R Z4026 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4042 u78 78),(R (R Z7527 u30 30) u46 46),(R u1 Z13 1)⟩,⟨(R Z916 u86 86),Z4932,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1982,(R (R Z5753 u106 106) u109 109),Z1982,Z1982⟩,⟨(R u121 Z3037 121),(R (R Z6847 u30 30) u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4270,(R (R Z7728 u28 28) u46 46),(R u65 Z207 65)⟩,⟨Z1165,(R Z5110 u86 86),Z1165,Z1165⟩,⟨(R u60 Z2252 60),(R Z6130 u30 30),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3375,(R (R Z6998 u30 30) u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z427 65),(R Z4642 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R Z5268 u106 106),Z1447,Z1447⟩,⟨Z2645,(R Z6434 u46 46),Z2645,Z2645⟩,⟨Z3596,(R Z7155 u111 111),Z3596,Z3596⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4790 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1787,(R (R Z5543 u106 106) u109 109),Z1787,Z1787⟩,⟨(R u53 Z2819 53),(R (R Z6670 u64 64) u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3786,(R (R Z7343 u28 28) u30 30),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4101,(R (R Z7639 u28 28) u46 46),(R u65 Z33 65)⟩,⟨(R u4 Z980 4),(R Z4992 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2053 u56 56),(R Z5795 u109 109),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6886,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z250,(R Z4392 u109 109),(R (R (R Z7767 u30 30) u64 64) u111 111),Z250⟩,⟨(R u120 Z1218 120),(R (R Z5148 u86 86) u106 106),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2412,Z6202,Z2412,Z2412⟩,⟨Z3430,Z7037,Z3430,Z3430⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4705,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1498,Z5301,Z1498,Z1498⟩,⟨(R u120 Z2693 120),(R Z6502 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3644,Z7189,Z3644,Z3644⟩⟩,⟨⟨Z714,(R Z4840 u78 78),Z714,Z714⟩,⟨Z1818,Z5576,Z1818,Z1818⟩,⟨(R u120 Z2894 120),(R Z6727 u46 46),(R u120 Z2894 120),(R u120 Z2894 120)⟩,⟨Z3839,(R Z7389 u111 111),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4158 u86 86) u109 109),(R (R Z7684 u46 46) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1030 53),(R Z5019 u106 106),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2151,Z5958,Z2151,Z2151⟩,⟨(R (R (R Z3233 u31 31) u59 59) u64 64),(R Z6921 u28 28),(R (R (R Z3233 u31 31) u59 59) u64 64),(R (R (R Z3233 u31 31) u59 59) u64 64)⟩⟩,⟨⟨Z329,(R Z4515 u106 106),(R (R Z7805 u104 104) u111 111),Z329⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5181 u86 86),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6278 u46 46),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3472,(R Z7073 u31 31),Z3472,Z3472⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4743 u78 78) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),Z5367,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨(R u53 Z2734 53),(R Z6549 u30 30),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3707,(R (R Z7244 u28 28) u46 46),Z3707,Z3707⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4863 u78 78) u106 106),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1871,Z5675,Z1871,Z1871⟩,⟨(R (R u57 Z2929 57) u59 59),Z6774,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩,⟨Z3876,(R (R Z7435 u28 28) u31 31),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4214 u106 106),(R (R (R Z7702 u28 28) u31 31) u111 111),(R u68 Z166 68)⟩,⟨(R Z1098 u30 30),(R Z5064 u86 86),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2217,Z6034,Z2217,Z2217⟩,⟨Z3319,(R Z6948 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z365 68),(R Z4585 u106 106),(R (R (R Z7841 u64 64) u104 104) u111 111),(R u68 Z365 68)⟩,⟨Z1336,Z5233,Z1336,Z1336⟩,⟨Z2581,(R Z6334 u46 46),Z2581,Z2581⟩,⟨Z3548,(R (R Z7122 u28 28) u104 104),Z3548,Z3548⟩⟩,⟨⟨Z599,(R (R Z4767 u78 78) u86 86),Z599,Z599⟩,⟨Z1724,Z5521,Z1724,Z1724⟩,⟨Z2753,(R Z6606 u104 104),Z2753,Z2753⟩,⟨Z3735,(R (R Z7291 u64 64) u111 111),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z843 65),(R Z4903 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1945 u46 46),(R Z5715 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2945 121),(R Z6820 u31 31),(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R Z3982 u78 78),(R (R Z7460 u31 31) u64 64),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4048 u78 78),(R Z7580 u28 28),(R u65 Z21 65)⟩,⟨(R u27 Z935 27),(R Z4944 u109 109),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1995,(R (R Z5762 u106 106) u109 109),Z1995,Z1995⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R Z6853 u31 31) u111 111),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u65 Z214 65),Z4290,(R (R (R Z7735 u30 30) u31 31) u104 104),(R u65 Z214 65)⟩,⟨Z1178,(R (R Z5128 u86 86) u106 106),Z1178,Z1178⟩,⟨(R u112 Z2273 112),Z6150,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3385,Z7009,Z3385,Z3385⟩⟩,⟨⟨Z436,(R Z4647 u109 109),Z436,Z436⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5275 u106 106),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2660,(R Z6453 u30 30),Z2660,Z2660⟩,⟨Z3616,(R (R Z7167 u46 46) u111 111),Z3616,Z3616⟩⟩,⟨⟨Z663,(R Z4797 u78 78),Z663,Z663⟩,⟨Z1796,(R Z5550 u106 106),Z1796,Z1796⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6682,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3792,(R (R Z7352 u28 28) u64 64),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4120,(R (R Z7648 u30 30) u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),Z5001,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2083,Z5810,Z2083,Z2083⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z6898 u111 111),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4414,(R (R Z7775 u31 31) u64 64),(R (R Z280 u78 78) u86 86)⟩,⟨(R u57 Z1242 57),(R (R Z5155 u86 86) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2416,(R Z6218 u46 46),Z2416,Z2416⟩,⟨Z3446,(R Z7052 u64 64),Z3446,Z3446⟩⟩,⟨⟨Z493,Z4729,Z493,Z493⟩,⟨(R (R Z1549 u78 78) u96 96),Z5312,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u120 Z2704 120),(R (R Z6517 u28 28) u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3671,(R Z7193 u31 31),Z3671,Z3671⟩⟩,⟨⟨Z723,(R Z4847 u78 78),Z723,Z723⟩,⟨(R u4 Z1831 4),(R Z5653 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u120 (R Z2906 u104 104) 120),(R Z6738 u30 30),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩,⟨Z3858,Z7398,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4169 u86 86),(R (R Z7689 u28 28) u30 30),(R u4 Z154 4)⟩,⟨(R u53 Z1041 53),Z5027,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2161 u46 46),(R Z5986 u28 28),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3246,(R Z6928 u46 46),Z3246,Z3246⟩⟩,⟨⟨Z334,(R Z4521 u109 109),(R (R Z7816 u64 64) u111 111),Z334⟩,⟨Z1315,(R Z5192 u86 86),Z1315,Z1315⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6298,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3495,(R Z7081 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u4 Z561 4),(R Z4750 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R Z5374 u106 106) u109 109),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨(R u117 Z2738 117),(R (R Z6557 u30 30) u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3713,(R (R Z7254 u30 30) u111 111),Z3713,Z3713⟩⟩,⟨⟨(R Z757 u111 111),(R Z4870 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u53 Z1885 53),(R Z5685 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2933 121),Z6781,(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨Z3880,(R (R Z7441 u28 28) u111 111),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4221 u109 109),(R (R Z7712 u28 28) u104 104),(R u68 Z170 68)⟩,⟨Z1129,(R Z5072 u86 86),Z1129,Z1129⟩,⟨Z2225,(R Z6061 u30 30),Z2225,Z2225⟩,⟨Z3331,(R Z6976 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z377 68),(R Z4591 u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1340,Z5249,Z1340,Z1340⟩,⟨Z2599,Z6350,Z2599,Z2599⟩,⟨Z3566,(R (R Z7127 u28 28) u64 64),Z3566,Z3566⟩⟩,⟨⟨Z606,(R Z4773 u78 78),Z606,Z606⟩,⟨Z1736,Z5526,Z1736,Z1736⟩,⟨(R u53 Z2761 53),Z6622,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3741,(R Z7297 u30 30),Z3741,Z3741⟩⟩,⟨⟨Z873,(R (R Z4911 u86 86) u106 106),Z873,Z873⟩,⟨Z1957,Z5720,Z1957,Z1957⟩,⟨(R u60 (R u57 Z2949 57) 60),(R (R Z6829 u28 28) u30 30),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩,⟨(R Z3995 u78 78),(R Z7473 u64 64),(R Z3995 u78 78),(R Z3995 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4068,(R Z7590 u30 30),(R u65 Z25 65)⟩,⟨(R Z964 u91 91),(R Z4969 u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5777 u106 106),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6870 u46 46) u104 104),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z228,Z4309,(R (R (R Z7740 u30 30) u31 31) u64 64),Z228⟩,⟨Z1182,(R Z5136 u86 86),Z1182,Z1182⟩,⟨Z2313,Z6162,Z2313,Z2313⟩,⟨Z3413,(R Z7019 u111 111),Z3413,Z3413⟩⟩,⟨⟨Z450,Z4689,Z450,Z450⟩,⟨Z1479,Z5280,Z1479,Z1479⟩,⟨Z2666,Z6486,Z2666,Z2666⟩,⟨Z3620,(R Z7177 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4816 u78 78) u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1803,Z5557,Z1803,Z1803⟩,⟨(R u117 Z2843 117),(R Z6694 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3803,(R (R Z7358 u30 30) u46 46),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4134 u86 86),(R (R Z7657 u31 31) u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),Z5006,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2093 57),(R Z5827 u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3203,(R Z6906 u28 28),Z3203,Z3203⟩⟩,⟨⟨Z303,(R Z4474 u106 106),(R (R Z7790 u31 31) u64 64),Z303⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z5160 u86 86),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2420,(R Z6250 u28 28),Z2420,Z2420⟩,⟨Z3455,(R Z7059 u31 31),Z3455,Z3455⟩⟩,⟨⟨Z526,(R (R Z4733 u78 78) u86 86),Z526,Z526⟩,⟨Z1594,Z5352,Z1594,Z1594⟩,⟨(R u53 Z2722 53),(R (R Z6529 u28 28) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3679,(R Z7199 u111 111),Z3679,Z3679⟩⟩,⟨⟨Z734,(R (R Z4851 u78 78) u109 109),Z734,Z734⟩,⟨(R u4 Z1837 4),Z5662,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u120 (R Z2910 u104 104) 120),(R Z6745 u111 111),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩,⟨Z3862,(R Z7422 u64 64),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4184 u86 86),(R (R (R Z7693 u28 28) u30 30) u46 46),(R u4 Z158 4)⟩,⟨(R u117 Z1064 117),(R Z5035 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2194,Z6002,Z2194,Z2194⟩,⟨(R Z3260 u111 111),(R Z6936 u30 30),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u4 Z341 4),Z4548,(R (R Z7827 u46 46) u111 111),(R u4 Z341 4)⟩,⟨Z1326,Z5207,Z1326,Z1326⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6309 u30 30),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3528,(R Z7103 u46 46),Z3528,Z3528⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4756 u78 78) u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u65 Z1689 65),Z5388,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2744 117),(R (R Z6567 u30 30) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3721,(R (R Z7264 u31 31) u64 64),Z3721,Z3721⟩⟩,⟨⟨(R u32 Z772 32),(R (R Z4878 u78 78) u109 109),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u117 Z1907 117),Z5697,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2937 121),(R Z6787 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨Z3884,(R Z7448 u30 30),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4235,(R (R Z7717 u28 28) u64 64),(R u68 Z174 68)⟩,⟨(R Z1154 u31 31),(R Z5082 u86 86),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2237 u111 111),Z6082,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3341,(R (R Z6983 u28 28) u31 31),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z392 1),Z4604,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z5257,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩,⟨Z2609,Z6394,Z2609,Z2609⟩,⟨Z3574,(R (R Z7134 u30 30) u111 111),Z3574,Z3574⟩⟩,⟨⟨Z620,(R Z4778 u78 78),Z620,Z620⟩,⟨(R Z1760 u106 106),(R Z5532 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6638 u46 46),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3763,(R Z7303 u46 46),Z3763,Z3763⟩⟩,⟨⟨Z885,(R Z4919 u86 86),Z885,Z885⟩,⟨Z1969,(R Z5730 u109 109),Z1969,Z1969⟩,⟨(R u57 Z2953 57),(R Z6834 u28 28),(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨(R Z4016 u78 78),(R (R Z7483 u46 46) u111 111),(R Z4016 u78 78),(R Z4016 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4084 u106 106),(R Z7617 u64 64),(R u65 Z29 65)⟩,⟨(R Z969 u91 91),Z4974,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2029 u111 111),(R Z5788 u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6880 u46 46) u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z243,Z4380,(R (R Z7759 u30 30) u46 46),Z243⟩,⟨(R u32 Z1193 32),(R (R Z5140 u86 86) u109 109),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2320 u46 46),Z6174,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3422,(R Z7028 u111 111),Z3422,Z3422⟩⟩,⟨⟨Z461,Z4701,Z461,Z461⟩,⟨Z1490,(R Z5287 u109 109),Z1490,Z1490⟩,⟨(R u60 Z2675 60),(R (R Z6493 u28 28) u30 30),(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3635,Z7183,Z3635,Z3635⟩⟩,⟨⟨Z707,(R Z4821 u78 78),Z707,Z707⟩,⟨Z1814,(R Z5564 u109 109),Z1814,Z1814⟩,⟨(R u117 Z2847 117),Z6716,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3830,(R (R Z7366 u31 31) u46 46),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4149 u86 86) u106 106),(R (R Z7674 u46 46) u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5012 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u121 Z2125 121),Z5856,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3208,(R Z6913 u46 46),Z3208,Z3208⟩⟩,⟨⟨Z317,Z4510,(R Z7797 u104 104),Z317⟩,⟨(R u121 Z1279 121),(R (R Z5167 u86 86) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2492 112),Z6262,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3467,(R Z7067 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R Z543 u91 91),(R Z4739 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1601 u91 91) u96 96),Z5362,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2728 53),(R Z6537 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3690,(R (R Z7238 u28 28) u30 30),Z3690,Z3690⟩⟩,⟨⟨Z742,(R Z4858 u78 78),Z742,Z742⟩,⟨(R u68 Z1854 68),(R Z5667 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2918 57),(R Z6760 u46 46),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3868,(R Z7430 u46 46),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4198,(R (R Z7698 u28 28) u31 31),(R u68 Z162 68)⟩,⟨Z1077,Z5049,Z1077,Z1077⟩,⟨Z2207,(R Z6016 u46 46),Z2207,Z2207⟩,⟨(R u112 Z3293 112),(R Z6940 u104 104),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4566 u106 106),(R Z7835 u104 104),(R u4 Z351 4)⟩,⟨Z1331,Z5226,Z1331,Z1331⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6318,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3538,(R Z7117 u64 64),Z3538,Z3538⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4760 u78 78) u86 86) u109 109),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1706,(R Z5396 u109 109),Z1706,Z1706⟩,⟨(R u117 Z2749 117),(R (R Z6585 u31 31) u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3727,(R (R Z7279 u46 46) u104 104),Z3727,Z3727⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z4892 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1924,(R Z5708 u106 106),Z1924,Z1924⟩,⟨(R u121 Z2941 121),(R Z6792 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨Z3954,(R Z7454 u31 31),Z3954,Z3954⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z4248,(R (R Z7723 u28 28) u46 46),(R u1 Z181 1)⟩,⟨Z1160,(R (R Z5105 u86 86) u106 106),Z1160,Z1160⟩,⟨(R Z2241 u111 111),Z6106,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3355,(R (R Z6989 u28 28) u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z418 65),Z4619,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5262,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2623,(R Z6410 u30 30),Z2623,Z2623⟩,⟨Z3589,(R (R Z7141 u31 31) u46 46),Z3589,Z3589⟩⟩,⟨⟨(R Z646 u78 78),(R Z4785 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1764 u106 106),Z5537,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2787 117),(R Z6654 u104 104),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3780,(R Z7331 u64 64),Z3780,Z3780⟩⟩,⟨⟨(R Z911 u86 86),Z4926,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z1973 u104 104),Z5742,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2977 121),(R (R Z6839 u30 30) u31 31),(R u121 Z2977 121),(R u121 Z2977 121)⟩,⟨(R Z4028 u78 78),(R Z7501 u28 28),(R Z4028 u78 78),(R Z4028 u78 78)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31466 ok31466)
