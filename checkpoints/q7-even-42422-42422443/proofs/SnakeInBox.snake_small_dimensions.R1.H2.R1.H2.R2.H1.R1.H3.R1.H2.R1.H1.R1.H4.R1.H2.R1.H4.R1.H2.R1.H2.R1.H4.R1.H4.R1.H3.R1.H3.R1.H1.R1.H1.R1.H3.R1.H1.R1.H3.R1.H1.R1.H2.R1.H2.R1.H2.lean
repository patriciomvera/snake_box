import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s39330 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506553) (lf 990893084231794726) (lf 90117)) (node (lf 88859811120682653817520134) (lf 918828888426643500) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980291) (lf 138003474448404) (lf 13758980291) (lf 13758980291)) (node (lf 958515) (lf 8191327223218675843084) (lf 958515) (lf 958515))) (node (node (lf 1646737) (lf 963865986829303854) (lf 1153040264211398712) (lf 1646737)) (node (lf 1433647) (lf 927840484519755828) (lf 1433647) (lf 1433647)) (node (lf 14027432081) (lf 1022424878693253158) (lf 14027432081) (lf 14027432081)) (node (lf 1007707) (lf 990876590349172756) (lf 1007707) (lf 1007707))) (node (node (lf 14026940557) (lf 126450683035653) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424645268) (lf 1135032458745249846) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798001593970114710) (lf 1022431477910601798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3211543) (lf 120958896750614) (lf 3211543) (lf 3211543))) (node (node (lf 1279038238836817932) (lf 6442926108) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624729795) (lf 1026938369496318038) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 792721504743063564) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260743) (lf 999890387479543846) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597573) (lf 3506559) (lf 1153022671488221232) (lf 1597573)) (node (lf 7046766629) (lf 1144008871808598060) (lf 7046766629) (lf 7046766629)) (node (lf 121509793849541) (lf 1022439171270885398) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023603) (lf 846759202847375374) (lf 2023603) (lf 2023603))) (node (node (lf 11476787339) (lf 1035926877187244037) (lf 120959568150598) (lf 11476787339)) (node (lf 105015105904783) (lf 918833286473154612) (lf 105015105904783) (lf 105015105904783)) (node (lf 14161584277) (lf 1022439173015715888) (lf 14161584277) (lf 14161584277)) (node (lf 1139548161054572732) (lf 846773496901402644) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14161207443) (lf 810742494416699420) (lf 14161207443) (lf 14161207443)) (node (lf 466985) (lf 1035941170838618170) (lf 466985) (lf 466985)) (node (lf 16913244364) (lf 124809469722718) (lf 16913244364) (lf 16913244364)) (node (lf 3326245) (lf 1153043560464629782) (lf 3326245) (lf 3326245))) (node (node (lf 14966546583) (lf 117653784674332) (lf 14966546583) (lf 14966546583)) (node (lf 8412634141899923931268) (lf 16845865059) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274537) (lf 1153011673955860492) (lf 7047274537) (lf 7047274537)) (node (lf 3424599) (lf 108864268927046) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1155205) (lf 113258623778844) (lf 1153030368069730352) (lf 1155205)) (node (lf 3154485291) (lf 1135002771930923054) (lf 3154485291) (lf 3154485291)) (node (lf 44535523106831) (lf 124806382223408) (lf 44535523106831) (lf 44535523106831)) (node (lf 2072821) (lf 990883187016384526) (lf 2072821) (lf 2072821))) (node (node (lf 918813498284261508) (lf 139646903238710) (lf 7969930293024530235454) (lf 918813498284261508)) (node (lf 3691421747) (lf 6040272950) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269854576788) (lf 104466221916222) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 17249067261) (lf 8191210134026410508308) (lf 17249067261) (lf 17249067261))) (node (node (lf 10268893331) (lf 963865983540641820) (lf 10268893331) (lf 10268893331)) (node (lf 12685050028) (lf 139646433230906) (lf 12685050028) (lf 12685050028)) (node (lf 139652943757518) (lf 990869992742436876) (lf 139652943757518) (lf 139652943757518)) (node (lf 3375413) (lf 7969822186842263846938) (lf 3375413) (lf 3375413))) (node (node (lf 2617548835) (lf 1144052852273938460) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 1022431474018287628) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 614443) (lf 1153018271025725452) (lf 614443) (lf 614443)) (node (lf 3408225) (lf 972886381901316166) (lf 3408225) (lf 3408225)))) (node (node (node (lf 335889) (lf 810742499852582956) (lf 999902483718062136) (lf 335889)) (node (lf 11068532857727317475340) (lf 927837186790375470) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 936862535504150670) (lf 138003608764510) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 17114783975) (lf 1153025967741452302) (lf 17114783975) (lf 17114783975))) (node (node (lf 113811198697611) (lf 112159112298572) (lf 999920077514719312) (lf 113811198697611)) (node (lf 101716973740181) (lf 117653784674358) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881943) (lf 1022424880303865918) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326217) (lf 972865490509299734) (lf 3326217) (lf 3326217))) (node (node (lf 10805780629) (lf 1135006070465789980) (lf 10805780629) (lf 10805780629)) (node (lf 69823216672815) (lf 1144026463994642508) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 6051207673089068548108) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 990906277566218266) (lf 3350935) (lf 3350935))) (node (node (lf 88255274414894044227608580) (lf 94564442882092) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14027399367) (lf 1022421578547707918) (lf 14027399367) (lf 14027399367)) (node (lf 7449927727) (lf 999902480765272076) (lf 7449927727) (lf 7449927727)) (node (lf 3441003) (lf 846773497975144484) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 155655) (lf 3375485) (lf 120958896881702) (lf 155655)) (node (lf 783718705347707014) (lf 963864884700430380) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 927853687049044106) (lf 124805308399638) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811091) (lf 1044956069225103372) (lf 811091) (lf 811091))) (node (node (lf 7379454317793767374980) (lf 1035923580733145134) (lf 1153043562746331192) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 1026919677798301748) (lf 34637904994319) (lf 34637904994319)) (node (lf 5839151171) (lf 124809335062566) (lf 5839151171) (lf 5839151171)) (node (lf 2072701) (lf 855771900063236116) (lf 2072701) (lf 2072701))) (node (node (lf 7674638256168252850316) (lf 126452763508832) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 34638307581975) (lf 1144052852273938486) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288969) (lf 1044959921408114758) (lf 6510288969) (lf 6510288969)) (node (lf 3326231) (lf 7969849206241004863510) (lf 3326231) (lf 3326231))) (node (node (lf 10805797015) (lf 963882476215304220) (lf 10805797015) (lf 10805797015)) (node (lf 1613893) (lf 8486529212276024311894) (lf 1613893) (lf 1613893)) (node (lf 135805324288199) (lf 936836692819181580) (lf 135805324288199) (lf 135805324288199)) (node (lf 3440973) (lf 936845490254381104) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597575) (lf 95666437472284) (lf 936852088397889584) (lf 1597575)) (node (lf 11342766245) (lf 9298194935630231552044) (lf 11342766245) (lf 11342766245)) (node (lf 114912724033677) (lf 103364428587034) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 990876589946519566) (lf 1859795) (lf 1859795))) (node (node (lf 7453250302387237781643) (lf 3892756485) (lf 140751448539216) (lf 7453250302387237781643)) (node (lf 855780697969082510) (lf 9298122882434240004148) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 16443449541) (lf 103366441852984) (lf 16443449541) (lf 16443449541)) (node (lf 14093884496544902529086) (lf 990893083023835156) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1220629) (lf 927836086473162780) (lf 1220629) (lf 1220629)) (node (lf 12416614552) (lf 117654187327546) (lf 12416614552) (lf 12416614552)) (node (lf 69825498701915) (lf 1044959923018727518) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 936836693758705690) (lf 3260711) (lf 3260711))) (node (node (lf 12819030159) (lf 1144031961552699420) (lf 12819030159) (lf 12819030159)) (node (lf 98530627489893313900199942) (lf 1130485979237498892) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257833) (lf 7969741114352389636108) (lf 15638257833) (lf 15638257833)) (node (lf 3211609) (lf 122058408460382) (lf 3211609) (lf 3211609)))) (node (node (node (lf 122887) (lf 125351036682247) (lf 8191327243009885143088) (lf 122887)) (node (lf 3959775267) (lf 963865983540740142) (lf 3959775267) (lf 3959775267)) (node (lf 100949364644900102929465358) (lf 15235252384) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007221) (lf 990888684574605326) (lf 2007221) (lf 2007221))) (node (node (lf 1171471) (lf 117656670355514) (lf 8191327250706466537534) (lf 1171471)) (node (lf 3959840787) (lf 138546787074102) (lf 3959840787) (lf 3959840787)) (node (lf 52232775721031) (lf 124807724630084) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260675) (lf 1153030366190682132) (lf 3260675) (lf 3260675))) (node (node (lf 963853893275631750) (lf 1035923578652311580) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 138551150149804) (lf 927853679867445324) (lf 138551150149804) (lf 138551150149804)) (node (lf 193520556818512) (lf 6051198665889813790732) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359031) (lf 855787293628678170) (lf 3359031) (lf 3359031))) (node (node (lf 12013838499) (lf 783720899202629676) (lf 12013838499) (lf 12013838499)) (node (lf 1646665) (lf 138003474382860) (lf 1646665) (lf 1646665)) (node (lf 2056395) (lf 7305739392490930634764) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 140750777221190) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598057) (lf 963864887183458348) (lf 990896383974686776) (lf 598057)) (node (lf 103915460059301) (lf 963865984212058158) (lf 103915460059301) (lf 103915460059301)) (node (lf 1712209) (lf 1022413883442593828) (lf 1712209) (lf 1712209)) (node (lf 7986815065) (lf 1153030365788028942) (lf 7986815065) (lf 7986815065))) (node (node (lf 1140973581) (lf 963883579015348302) (lf 999920078051590232) (lf 1140973581)) (node (lf 103916265447589) (lf 1135024762163740726) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631495) (lf 124809335259198) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162383) (lf 990883187553255446) (lf 3162383) (lf 3162383))) (node (node (lf 14563942553) (lf 113254932594716) (lf 14563942553) (lf 14563942553)) (node (lf 175926021652528) (lf 8486466157483194499150) (lf 175926021652528) (lf 175926021652528)) (node (lf 107598678076773038304280644) (lf 846759202713157644) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522881) (lf 999920073890840602) (lf 3522881) (lf 3522881))) (node (node (lf 99517413531813) (lf 1144008871808253996) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270277) (lf 124809334865934) (lf 14564270277) (lf 14564270277)) (node (lf 17248886993) (lf 990896381021896716) (lf 17248886993) (lf 17248886993)) (node (lf 3482023) (lf 990893084097576996) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 3473789) (lf 990896382766727206) (lf 548875)) (node (lf 1035923583015338118) (lf 9371909854331165917228) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531386436) (lf 103364160151574) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2023669) (lf 5534689832924518449166) (lf 2023669) (lf 2023669))) (node (node (lf 1812062219) (lf 98964972453940) (lf 972881985733853246) (lf 1812062219)) (node (lf 97318524510375) (lf 918833285130829876) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728707) (lf 103365904982064) (lf 1728707) (lf 1728707)) (node (lf 208915598884972) (lf 120957017686036) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1812127763) (lf 1135032459349426276) (lf 1812127763) (lf 1812127763)) (node (lf 93696104730988573316399126) (lf 112156629106746) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384921) (lf 1022439175163199568) (lf 14564384921) (lf 14564384921)) (node (lf 3473693) (lf 1153029266813255702) (lf 3473693) (lf 3473693))) (node (node (lf 10805764239) (lf 1144026463994478620) (lf 10805764239) (lf 10805764239)) (node (lf 11953940561512800755716) (lf 138546787385434) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1108013067185963206) (lf 140748226920460) (lf 1108013067185963206) (lf 1108013067185963206)) (node (lf 3440975) (lf 140749300826160) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1335443) (lf 98965106622492) (lf 1044938479454978096) (lf 1335443)) (node (lf 11879653541) (lf 810743596881182766) (lf 11879653541) (lf 11879653541)) (node (lf 936861435992506508) (lf 1022431474957811738) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007157) (lf 972865489972428814) (lf 2007157) (lf 2007157))) (node (node (lf 42334217805837) (lf 113258623778870) (lf 122060556173406) (lf 42334217805837)) (node (lf 3288719405) (lf 1035926877187604532) (lf 3288719405) (lf 3288719405)) (node (lf 14832672917) (lf 1022425979412856888) (lf 14832672917) (lf 14832672917)) (node (lf 141304358953183) (lf 972880883537870868) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 12147925139) (lf 1035922479140667420) (lf 12147925139) (lf 12147925139)) (node (lf 34638576115739) (lf 1144031961552699450) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909938767) (lf 5534662810227242549260) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391789) (lf 140748227035162) (lf 3391789) (lf 3391789))) (node (node (lf 855771900466610318) (lf 125351037239324) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 118211393167559) (lf 1022413881831981068) (lf 118211393167559) (lf 118211393167559)) (node (lf 909421) (lf 846773496364531724) (lf 909421) (lf 909421)) (node (lf 3359067) (lf 999903581619077182) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1171591) (lf 138546786828293) (lf 1153043562209460272) (lf 1171591)) (node (lf 11745452195) (lf 1035923578652409902) (lf 11745452195) (lf 11745452195)) (node (lf 122609573945543) (lf 124808529707088) (lf 122609573945543) (lf 122609573945543)) (node (lf 974935) (lf 990893082621181966) (lf 974935) (lf 974935))) (node (node (lf 81605370723237347941498886) (lf 126450682773509) (lf 140752253861950) (lf 81605370723237347941498886)) (node (lf 1482805) (lf 112156629106742) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 124809066807384) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 1153040261795479572) (lf 3514795) (lf 3514795))) (node (node (lf 5972893719) (lf 98959939239964) (lf 5972893719) (lf 5972893719)) (node (lf 4228341807) (lf 8486466156383682871372) (lf 4228341807) (lf 4228341807)) (node (lf 827491) (lf 7010429357724455305228) (lf 827491) (lf 827491)) (node (lf 3506487) (lf 999902481704796186) (lf 3506487) (lf 3506487))) (node (node (lf 8338730055520019054755) (lf 810742496966901804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 1022398488803180558) (lf 7047028807) (lf 7047028807)) (node (lf 8389501029) (lf 8191183108030599725068) (lf 8389501029) (lf 8389501029)) (node (lf 3457381) (lf 120960775880792) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1384583) (lf 1135001673023848492) (lf 1153029269094957112) (lf 1384583)) (node (lf 97318390243469) (lf 1135002771931217966) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553310987325458780586000) (lf 1022424878559035428) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7047159865) (lf 999920073085534222) (lf 7047159865) (lf 7047159865))) (node (node (lf 5435957261) (lf 1135020364721520718) (lf 140752388325470) (lf 5435957261)) (node (lf 134702591025301) (lf 126450683035702) (lf 134702591025301) (lf 134702591025301)) (node (lf 122609976533143) (lf 1022425980218163268) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326223) (lf 1153018271696814102) (lf 3326223) (lf 3326223))) (node (node (lf 50029725442067) (lf 125351036895260) (lf 50029725442067) (lf 50029725442067)) (node (lf 21475295280) (lf 1035941170838716494) (lf 21475295280) (lf 21475295280)) (node (lf 134705812644005) (lf 990874390789013516) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195205) (lf 103365100175396) (lf 3195205) (lf 3195205))) (node (node (lf 8412490009117514285188) (lf 94564040261676) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15638143177) (lf 140754333843470) (lf 15638143177) (lf 15638143177)) (node (lf 17181769936) (lf 990899679556829196) (lf 17181769936) (lf 17181769936)) (node (lf 3473779) (lf 140750106165284) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3383707) (lf 140752253665318) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 1135001672419590188) (lf 3825541159) (lf 3825541159)) (node (lf 12249124497688531337228) (lf 1022431474689376278) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007219) (lf 990873291411587086) (lf 2007219) (lf 2007219))) (node (node (lf 10403029131) (lf 98964972716084) (lf 140750240579646) (lf 10403029131)) (node (lf 97318524477583) (lf 98962489425972) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564352197) (lf 1022425978875985968) (lf 14564352197) (lf 14564352197)) (node (lf 141304224522429) (lf 7231862348601457147924) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12013707411) (lf 1135033558861054054) (lf 12013707411) (lf 12013707411)) (node (lf 3825655861) (lf 1144026463994478650) (lf 3825655861) (lf 3825655861)) (node (lf 12765696389844702937114) (lf 1022439175700070488) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3195173) (lf 1153035863883120662) (lf 3195173) (lf 3195173))) (node (node (lf 14966595727) (lf 1026933971449659420) (lf 14966595727) (lf 14966595727)) (node (lf 13758963909) (lf 1135033558256894048) (lf 13758963909) (lf 13758963909)) (node (lf 1108012517094375590) (lf 7231862344203410636812) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244369) (lf 999900283084193848) (lf 3244369) (lf 3244369)))) (node (node (node (lf 106501) (lf 9060139036) (lf 1153025970023153712) (lf 106501)) (node (lf 15637815465) (lf 963865983540707374) (lf 15637815465) (lf 15637815465)) (node (lf 1695823) (lf 138003474497562) (lf 1695823) (lf 1695823)) (node (lf 8389566565) (lf 140748226936846) (lf 8389566565) (lf 8389566565))) (node (node (lf 112709673787531) (lf 125353251864630) (lf 7969876249829001691198) (lf 112709673787531)) (node (lf 11879686313) (lf 9372080995515052818484) (lf 11879686313) (lf 11879686313)) (node (lf 990910679371776148) (lf 1044959920468590648) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 1153061709118619870) (lf 140750106034196) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 10256632912558071889926) (lf 95661135872028) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11585104751532957843482) (lf 139646433181754) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202699579599) (lf 6789041407241773760524) (lf 140202699579599) (lf 140202699579599)) (node (lf 3457327) (lf 846773497304055834) (lf 3457327) (lf 3457327))) (node (node (lf 999903581619536014) (lf 1135032458745249820) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 127007486173379) (lf 1022421578413490188) (lf 127007486173379) (lf 127007486173379)) (node (lf 909387) (lf 7969786150348663422988) (lf 909387) (lf 909387)) (node (lf 3490139) (lf 120959433703492) (lf 3490139) (lf 3490139)))) (node (node (node (lf 139271) (lf 139646903238684) (lf 891816092660973624) (lf 139271)) (node (lf 26941055082509) (lf 918829987938271278) (lf 26941055082509) (lf 26941055082509)) (node (lf 113813078204559) (lf 16846127264) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523800631) (lf 120958896685070) (lf 8523800631) (lf 8523800631))) (node (node (lf 11745239183) (lf 138547391594554) (lf 990910678565584966) (lf 11745239183)) (node (lf 93091568007182266614972436) (lf 113255738097718) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 119311441748167) (lf 124809469460574) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211529) (lf 990876590483390486) (lf 3211529) (lf 3211529))) (node (node (lf 10268893333) (lf 98962086723612) (lf 10268893333) (lf 10268893333)) (node (lf 8523341871) (lf 1026932871938129996) (lf 8523341871) (lf 8523341871)) (node (lf 1876195) (lf 8191020978444014092300) (lf 1876195) (lf 1876195)) (node (lf 3440955) (lf 990896381961420826) (lf 3440955) (lf 3440955))) (node (node (lf 55528894341157) (lf 918828887084285996) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973352521) (lf 1022408384407977998) (lf 5973352521) (lf 5973352521)) (node (lf 8389500973) (lf 891816089708183564) (lf 8389500973) (lf 8389500973)) (node (lf 3457383) (lf 17181671584) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1384581) (lf 95666571755566) (lf 990906279579484216) (lf 1384581)) (node (lf 792728653582860428) (lf 9298185929530488422446) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912858316945) (lf 1022413883576811558) (lf 114912858316945) (lf 114912858316945)) (node (lf 1693418338057388088) (lf 720658413683654676) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 11879456911) (lf 1035945571099918422) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759972) (lf 126450683084854) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 1022439174357893188) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3277077) (lf 1153022669743390742) (lf 3277077) (lf 3277077))) (node (node (lf 10404224881745549475850) (lf 112155286781980) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 5033746499) (lf 1135020364117311566) (lf 5033746499) (lf 5033746499)) (node (lf 1044961022799544484) (lf 720660612170072076) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3342661) (lf 140748495519780) (lf 3342661) (lf 3342661))) (node (node (lf 1368103) (lf 1135001672419328044) (lf 1368103) (lf 1368103)) (node (lf 5167996995) (lf 1130507970007253012) (lf 5167996995) (lf 5167996995)) (node (lf 140753059315888) (lf 7969930265536739541004) (lf 140753059315888) (lf 140753059315888)) (node (lf 3408249) (lf 846773498109362214) (lf 3408249) (lf 3408249)))))) (node (node (node (node (node (lf 155653) (lf 3539321) (lf 1153022670817132582) (lf 155653)) (node (lf 88859811120685952419553286) (lf 9298077842039919706156) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758980235) (lf 1022439171136667668) (lf 13758980235) (lf 13758980235)) (node (lf 974947) (lf 8560262104693537964044) (lf 974947) (lf 974947))) (node (node (lf 1384601) (lf 95666437832750) (lf 999920075904106552) (lf 1384601)) (node (lf 34637904994343) (lf 963869282075590708) (lf 34637904994343) (lf 34637904994343)) (node (lf 941365585509941392) (lf 1022425978204897318) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1007675) (lf 1153006176934510612) (lf 1007675) (lf 1007675))) (node (node (lf 11879587985) (lf 138547391594586) (lf 11879587985) (lf 11879587985)) (node (lf 34638441930791) (lf 1144039658134208566) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777753) (lf 1022435875957178438) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 999902481436360726) (lf 3227927) (lf 3227927))) (node (node (lf 156132597514252) (lf 125351036928028) (lf 156132597514252) (lf 156132597514252)) (node (lf 14161600707) (lf 1035945568885276758) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 828750301762093068) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293511) (lf 1044926383753330726) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1138823) (lf 3539327) (lf 855787295105073200) (lf 1138823)) (node (lf 3825606697) (lf 8486529189186280128556) (lf 3825606697) (lf 3825606697)) (node (lf 112713566560397) (lf 1044959918186889238) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 1153003977508569102) (lf 2056419) (lf 2056419))) (node (node (lf 13624270987) (lf 1035926879268028468) (lf 999907981544636486) (lf 13624270987)) (node (lf 105015105872015) (lf 7896134304032744914996) (lf 105015105872015) (lf 105015105872015)) (node (lf 14832836805) (lf 1044959919931719728) (lf 14832836805) (lf 14832836805)) (node (lf 2089087) (lf 990888684977258516) (lf 2089087) (lf 2089087))) (node (node (lf 12013756563) (lf 94561624227868) (lf 12013756563) (lf 12013756563)) (node (lf 466969) (lf 1135020364117164090) (lf 466969) (lf 466969)) (node (lf 1826911) (lf 127558584336488) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 828750302701617178) (lf 3162407) (lf 3162407))) (node (node (lf 12819062927) (lf 117654187327516) (lf 12819062927) (lf 12819062927)) (node (lf 1630279) (lf 1022395190134030348) (lf 1630279) (lf 1630279)) (node (lf 7047258153) (lf 6494001588452941152268) (lf 7047258153) (lf 7047258153)) (node (lf 3473751) (lf 114361827065936) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1220741) (lf 113258757996572) (lf 990906279042613296) (lf 1220741)) (node (lf 3020251171) (lf 1144009971319881774) (lf 3020251171) (lf 3020251171)) (node (lf 52232238784527) (lf 101165807984696) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980549813) (lf 1153012773601722382) (lf 16980549813) (lf 16980549813))) (node (node (lf 7527046280383705464964) (lf 139646432886791) (lf 990906279982137406) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 6442926134) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 124807321976894) (lf 1761367) (lf 1761367)) (node (lf 17249059068) (lf 1153025968144105492) (lf 17249059068) (lf 17249059068))) (node (node (lf 118207768879251) (lf 95663551791132) (lf 118207768879251) (lf 118207768879251)) (node (lf 138551150149804) (lf 1144039658134208570) (lf 138551150149804) (lf 138551150149804)) (node (lf 53332690018385) (lf 8190993956846249820172) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391797) (lf 990893083426488346) (lf 3391797) (lf 3391797))) (node (node (lf 2886000675) (lf 783720896786710572) (lf 2886000675) (lf 2886000675)) (node (lf 8486466154191170060422) (lf 1022435872064864268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 846777894411108364) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3440993) (lf 120959567921222) (lf 3440993) (lf 3440993)))) (node (node (node (lf 598033) (lf 94566925910060) (lf 1044938479991849016) (lf 598033)) (node (lf 97318390292645) (lf 927837187193028654) (lf 97318390292645) (lf 97318390292645)) (node (lf 999913480378728590) (lf 127558583844968) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 17114783959) (lf 1153029266276384782) (lf 17114783959) (lf 17114783959))) (node (node (lf 13892968591) (lf 1026932874152804428) (lf 1044956073788506192) (lf 13892968591)) (node (lf 103915996995749) (lf 117654187327542) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804250415303) (lf 1022425979815510078) (lf 135804250415303) (lf 135804250415303)) (node (lf 3195149) (lf 120957017702422) (lf 3195149) (lf 3195149))) (node (node (lf 12416393365) (lf 1144013269854748700) (lf 12416393365) (lf 12416393365)) (node (lf 17114325167) (lf 963883575995449422) (lf 17114325167) (lf 17114325167)) (node (lf 64328477483045) (lf 6124994649384040972300) (lf 64328477483045) (lf 64328477483045)) (node (lf 3375425) (lf 1153035864151556122) (lf 3375425) (lf 3375425))) (node (node (lf 99517413499043) (lf 1026915279751790636) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564270279) (lf 1022424877082640398) (lf 14564270279) (lf 14564270279)) (node (lf 8523735119) (lf 1044938477039058956) (lf 8523735119) (lf 8523735119)) (node (lf 3457387) (lf 990888686051000356) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286727) (lf 3391869) (lf 999902482510102566) (lf 286727)) (node (lf 8486285992611741450374) (lf 8412679162496524402732) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679437) (lf 1022407285433204758) (lf 1679437) (lf 1679437)) (node (lf 811059) (lf 140752253452300) (lf 811059) (lf 811059))) (node (node (lf 1138699) (lf 1135002772535476270) (lf 1153049060304551992) (lf 1138699)) (node (lf 34637770711055) (lf 1035926877187260468) (lf 34637770711055) (lf 34637770711055)) (node (lf 6107586627) (lf 1044959919260631078) (lf 6107586627) (lf 6107586627)) (node (lf 1711436586065756268) (lf 882793497827508244) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1204243) (lf 138547391594592) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 927853678659469370) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288921) (lf 140754334302278) (lf 6510288921) (lf 6510288921)) (node (lf 3244315) (lf 990896381692985366) (lf 3244315) (lf 3244315))) (node (node (lf 10805797007) (lf 112156226453532) (lf 10805797007) (lf 10805797007)) (node (lf 11953832472922519257092) (lf 9298185951520720978006) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 135805324288167) (lf 972865489838211084) (lf 135805324288167) (lf 135805324288167)) (node (lf 3457357) (lf 972874287273410608) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1204363) (lf 95666571690012) (lf 972880885416919088) (lf 1204363)) (node (lf 11879653543) (lf 9372080991117006307372) (lf 11879653543) (lf 11879653543)) (node (lf 121510062301325) (lf 1130507970409906202) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859763) (lf 792721504877281294) (lf 1859763) (lf 1859763))) (node (node (lf 1155085) (lf 8925954102) (lf 120960776110168) (lf 1155085)) (node (lf 855780697969049742) (lf 9371909858729212428340) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14564237461) (lf 124807187726392) (lf 14564237461) (lf 14564237461)) (node (lf 14093884496544902398014) (lf 1153022669609173012) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 83417800140907063963435012) (lf 963864884028997660) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 101716906541208) (lf 1026938369496236090) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332690001999) (lf 140752723886174) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309863) (lf 972865490777735194) (lf 3309863) (lf 3309863))) (node (node (lf 14966513807) (lf 6443188252) (lf 14966513807) (lf 14966513807)) (node (lf 98531217785703672605851654) (lf 1022401787203895308) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638241481) (lf 990883186882166796) (lf 15638241481) (lf 15638241481)) (node (lf 3227993) (lf 127555966599272) (lf 3227993) (lf 3227993)))) (node (node (node (lf 188423) (lf 125353386082332) (lf 1153040263674527792) (lf 188423)) (node (lf 11745468587) (lf 95663551889454) (lf 11745468587) (lf 11745468587)) (node (lf 114912858300615) (lf 124807321747518) (lf 114912858300615) (lf 114912858300615)) (node (lf 2023543) (lf 1153018271159943182) (lf 2023543) (lf 2023543))) (node (node (lf 43433863553039) (lf 8926216250) (lf 1153040264614051902) (lf 43433863553039)) (node (lf 12148170915) (lf 139646432919606) (lf 12148170915) (lf 12148170915)) (node (lf 65427317923927) (lf 108864268427334) (lf 65427317923927) (lf 65427317923927)) (node (lf 3293443) (lf 990906277163565076) (lf 3293443) (lf 3293443))) (node (node (lf 1253401) (lf 1135002771930857500) (lf 1253401) (lf 1253401)) (node (lf 138551150149804) (lf 963882476483821644) (lf 138551150149804) (lf 138551150149804)) (node (lf 1585320401457315920) (lf 6493920523659648335884) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3408183) (lf 936852086921494554) (lf 3408183) (lf 3408183))) (node (node (lf 11476983971) (lf 8412499018511429255212) (lf 11476983971) (lf 11476983971)) (node (lf 4899528773) (lf 1022439170599796748) (lf 4899528773) (lf 4899528773)) (node (lf 2056363) (lf 7674674273965792755724) (lf 2056363) (lf 2056363)) (node (lf 3539297) (lf 972891879459455056) (lf 3539297) (lf 3539297)))) (node (node (node (lf 79791760605869320014184452) (lf 94566926204972) (lf 8191210153817619808312) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 9298122879135705120814) (lf 95119232770189) (lf 95119232770189)) (node (lf 53331750412365) (lf 1022418281489170468) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986683961) (lf 990906276760911886) (lf 7986683961) (lf 7986683961))) (node (node (lf 3288473615) (lf 113258623877198) (lf 1044956074325377112) (lf 3288473615)) (node (lf 103916265447573) (lf 1144031961552699446) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631447) (lf 138003474792510) (lf 122609976631447) (lf 122609976631447)) (node (lf 3211535) (lf 1153012774138593302) (lf 3211535) (lf 3211535))) (node (node (lf 14564139161) (lf 117653515976732) (lf 14564139161) (lf 14564139161)) (node (lf 21475344440) (lf 9298122896727891165262) (lf 21475344440) (lf 21475344440)) (node (lf 107598678076773038304280612) (lf 7010438364923710062604) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 140752253567002) (lf 3547567) (lf 3547567))) (node (node (lf 125906229469349) (lf 918828887084318764) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638012101) (lf 1022439170734014478) (lf 15638012101) (lf 15638012101)) (node (lf 17248886961) (lf 8191210129628363997196) (lf 17248886961) (lf 17248886961)) (node (lf 3359091) (lf 1153022670682914852) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286739) (lf 3506557) (lf 1153025969352065062) (lf 286739)) (node (lf 1384489) (lf 94564443177004) (lf 1384489) (lf 1384489)) (node (lf 12248998395249496195084) (lf 124807187447830) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056437) (lf 6124985643284297842702) (lf 2056437) (lf 2056437))) (node (node (lf 2885902347) (lf 918833288956182580) (lf 120959031279678) (lf 2885902347)) (node (lf 105015240155307) (lf 927840484519788596) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728659) (lf 124807187660848) (lf 1728659) (lf 1728659)) (node (lf 1711436586065756268) (lf 999887088139354132) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5570256915) (lf 1144039658604183652) (lf 5570256915) (lf 5570256915)) (node (lf 1515577) (lf 1026932871938015290) (lf 1515577) (lf 1515577)) (node (lf 119311374549144) (lf 1130525566220091472) (lf 119311374549144) (lf 119311374549144)) (node (lf 3490077) (lf 990900779739562006) (lf 3490077) (lf 3490077))) (node (node (lf 12819112087) (lf 963883575726948380) (lf 12819112087) (lf 12819112087)) (node (lf 13758931139) (lf 139646433230938) (lf 13758931139) (lf 13758931139)) (node (lf 1108013067185963174) (lf 6493992581253686394892) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3457359) (lf 103366442352696) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1597587) (lf 3624108037) (lf 140750106263600) (lf 1597587)) (node (lf 12416524453) (lf 95661404373038) (lf 12416524453) (lf 12416524453)) (node (lf 990906280989769868) (lf 1130517866014703642) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1024117) (lf 120957017636878) (lf 1024117) (lf 1024117))) (node (node (lf 80999653353768227677749252) (lf 117656670355510) (lf 17181671612) (lf 80999653353768227677749252)) (node (lf 11215841098488869093392) (lf 1135006070466150452) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16443482261) (lf 1022431476971077688) (lf 16443482261) (lf 16443482261)) (node (lf 141304358953151) (lf 120958896734228) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12147957909) (lf 1135001672419213340) (lf 12147957909) (lf 12147957909)) (node (lf 32439015923739) (lf 6443188282) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451415) (lf 720654015100207116) (lf 69825364451415) (lf 69825364451415)) (node (lf 3457325) (lf 846766900234190874) (lf 3457325) (lf 3457325))) (node (node (lf 999887088542466190) (lf 126450683084828) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 127007486189767) (lf 1022418279878557708) (lf 127007486189767) (lf 127007486189767)) (node (lf 893027) (lf 7010555458514021908492) (lf 893027) (lf 893027)) (node (lf 3391835) (lf 140750240350270) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1237127) (lf 138546786828295) (lf 1153049059767681072) (lf 1237127)) (node (lf 11745452171) (lf 1135002771930955822) (lf 11745452171) (lf 11745452171)) (node (lf 114912858267791) (lf 124809066578008) (lf 114912858267791) (lf 114912858267791)) (node (lf 974903) (lf 1153022669206519822) (lf 974903) (lf 974903))) (node (node (lf 9961593105863934074886) (lf 126452763508794) (lf 1153043563148984382) (lf 9961593105863934074886)) (node (lf 31339638464533) (lf 1026932871938015286) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215151174) (lf 14765490275) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3547567) (lf 999920073488187412) (lf 3547567) (lf 3547567))) (node (node (lf 3825410069) (lf 918833285130780700) (lf 3825410069) (lf 3825410069)) (node (lf 8523341883) (lf 9298122895628379537484) (lf 8523341883) (lf 8523341883)) (node (lf 843875) (lf 7674512144379207122956) (lf 843875) (lf 843875)) (node (lf 3522871) (lf 1044938477978583066) (lf 3522871) (lf 3522871))) (node (node (lf 1351717) (lf 810742497369554988) (lf 1351717) (lf 1351717)) (node (lf 5436416069) (lf 1022399588314824718) (lf 5436416069) (lf 5436416069)) (node (lf 7315693645) (lf 8560117989505461846028) (lf 7315693645) (lf 7315693645)) (node (lf 3359079) (lf 140751985180760) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1646727) (lf 1144008872278605868) (lf 7969885253729721565240) (lf 1646727)) (node (lf 103915728511117) (lf 1144009971320176686) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396576851988690042896) (lf 1022425978070679588) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1693418338862825560) (lf 140752253468686) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 5436219409) (lf 117656670388310) (lf 5436219409) (lf 5436219409)) (node (lf 103915996881045) (lf 138546787336246) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068439) (lf 1022431477776384068) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178773) (lf 846777895082197014) (lf 3178773) (lf 3178773))) (node (node (lf 50031738724379) (lf 126450682740764) (lf 50031738724379) (lf 50031738724379)) (node (lf 1597507) (lf 1144027563506221134) (lf 1597507) (lf 1597507)) (node (lf 128108474179749) (lf 8191029985643268849676) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227973) (lf 120957286219812) (lf 3227973) (lf 3227973))) (node (node (lf 8412526037914533249156) (lf 94564442914860) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8560262142083443769540) (lf 124805308383252) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 17181769904) (lf 7969885229540465754124) (lf 17181769904) (lf 17181769904)) (node (lf 3506547) (lf 990896382632509476) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1153043561538371622) (lf 1138821)) (node (lf 7046766631) (lf 1144008871808548908) (lf 7046766631) (lf 7046766631)) (node (lf 114912724082885) (lf 1130517865746268182) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056439) (lf 1153002877996924942) (lf 2056439) (lf 2056439))) (node (node (lf 11476770955) (lf 98964972765236) (lf 972885284268736580) (lf 11476770955)) (node (lf 105015240155279) (lf 1035926877187293236) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564352149) (lf 1022431476434206768) (lf 14564352149) (lf 14564352149)) (node (lf 1153060609606975708) (lf 7010510426915794632724) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14161191059) (lf 1144040758115811430) (lf 14161191059) (lf 14161191059)) (node (lf 3825655849) (lf 963883575726948410) (lf 3825655849) (lf 3825655849)) (node (lf 12765696388194831515674) (lf 1044959922616074328) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3227941) (lf 990910675344359446) (lf 3227941) (lf 3227941))) (node (node (lf 14966841505) (lf 1035941170838618140) (lf 14966841505) (lf 14966841505)) (node (lf 125907840344261) (lf 1144052852273938528) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 7969732107153134878732) (lf 1908841) (lf 1908841)) (node (lf 3342673) (lf 140749837697080) (lf 3342673) (lf 3342673)))) (node (node (node (lf 172037) (lf 3892543493) (lf 7969876242132420296752) (lf 172037)) (node (lf 15637881001) (lf 95663551856686) (lf 15637881001) (lf 15637881001)) (node (lf 44535523139655) (lf 1022439171539320858) (lf 44535523139655) (lf 44535523139655)) (node (lf 8389566517) (lf 990882087504740366) (lf 8389566517) (lf 8389566517))) (node (node (lf 112711552835723) (lf 138547391594550) (lf 990899682912272446) (lf 112711552835723)) (node (lf 11879686289) (lf 112155286782006) (lf 11879686289) (lf 11879686289)) (node (lf 1098999269854691476) (lf 140749837197368) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1153061709118619838) (lf 7674701299961603538964) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10256777027746147745798) (lf 95661404307484) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11585104749883086422042) (lf 125351037239354) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14967038159) (lf 846754804666581004) (lf 14967038159) (lf 14967038159)) (node (lf 3178801) (lf 990888685379911706) (lf 3178801) (lf 3178801))) (node (node (lf 999903581216882830) (lf 1144039658134208540) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 127008023044291) (lf 1130507969470382092) (lf 127008023044291) (lf 127008023044291)) (node (lf 909355) (lf 990888684440387596) (lf 909355) (lf 909355)) (node (lf 3539291) (lf 999906880153960516) (lf 3539291) (lf 3539291)))) (node (node (node (lf 204807) (lf 139646432673799) (lf 936852088934760504) (lf 204807)) (node (lf 59926403915789) (lf 9298077843139431333934) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609439694991) (lf 122056528912478) (lf 122609439694991) (lf 122609439694991)) (node (lf 7986798679) (lf 999902480899489806) (lf 7986798679) (lf 7986798679))) (node (node (lf 13892722831) (lf 138547525812282) (lf 8191327255104513048646) (lf 13892722831)) (node (lf 11363716796102272647188) (lf 113256140750902) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 119311441748119) (lf 127555966140515) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227913) (lf 747685509140365334) (lf 3227913) (lf 3227913))) (node (node (lf 10805780631) (lf 98962489376796) (lf 10805780631) (lf 10805780631)) (node (lf 34638576148527) (lf 1144026463994593356) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892579) (lf 8559955859918876213260) (lf 1892579) (lf 1892579)) (node (lf 3473723) (lf 8191210137324945391642) (lf 3473723) (lf 3473723))) (node (node (lf 88253503491431971867082756) (lf 927836086473244716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047094345) (lf 1022413881966198798) (lf 7047094345) (lf 7047094345)) (node (lf 7315497005) (lf 936852085981970444) (lf 7315497005) (lf 7315497005)) (node (lf 3539303) (lf 140752387833950) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1646725) (lf 95666437570606) (lf 1153035866164822072) (lf 1646725)) (node (lf 846773498580123788) (lf 9298194936729743179822) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14027448521) (lf 1022418281623388198) (lf 14027448521) (lf 14027448521)) (node (lf 1693417238545760312) (lf 990874391325884436) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 14026940559) (lf 1135024762768031830) (lf 14026940559) (lf 14026940559)) (node (lf 9002857885867424759956) (lf 138546787385398) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 1044959921273897028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3293461) (lf 855787293360242710) (lf 3293461) (lf 3293461))) (node (node (lf 10404368996933625331722) (lf 113254932627484) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 97322144410151951708749891) (lf 1144027563506270286) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1099004218327990436) (lf 846761401736445964) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3162439) (lf 103365234393126) (lf 3162439) (lf 3162439))) (node (node (lf 56628540203047) (lf 1144008871808286764) (lf 56628540203047) (lf 56628540203047)) (node (lf 6107537483) (lf 1022424877485293588) (lf 6107537483) (lf 6107537483)) (node (lf 974965) (lf 990906276626694156) (lf 974965) (lf 974965)) (node (lf 3424633) (lf 990888686185218086) (lf 3424633) (lf 3424633)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 855787294433984550) (lf 548869)) (node (lf 96218610196643) (lf 8412643133699505373228) (lf 96218610196643) (lf 96218610196643)) (node (lf 13893198019) (lf 140752723279892) (lf 13893198019) (lf 13893198019)) (node (lf 974931) (lf 1153040261258608652) (lf 974931) (lf 974931))) (node (node (lf 1646745) (lf 95666437881902) (lf 1044956072177893432) (lf 1646745)) (node (lf 26941189316623) (lf 98962086740020) (lf 26941189316623) (lf 26941189316623)) (node (lf 1728595) (lf 1022431475763118118) (lf 1728595) (lf 1728595)) (node (lf 2072827) (lf 828750302298963988) (lf 2072827) (lf 2072827))) (node (node (lf 14027071633) (lf 125353251864672) (lf 14027071633) (lf 14027071633)) (node (lf 34638441930775) (lf 1135033558256894006) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332287348809) (lf 124809335324742) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277079) (lf 140750106050582) (lf 3277079) (lf 3277079))) (node (node (lf 1279038238836817932) (lf 138546787074076) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 1135024762163822678) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 103364831576076) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342663) (lf 140748629737510) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204359) (lf 94566925828124) (lf 882808892869345328) (lf 1204359)) (node (lf 7046832169) (lf 9298185928430976794668) (lf 7046832169) (lf 7046832169)) (node (lf 121509793849485) (lf 124805308432410) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056403) (lf 6125012664882062114830) (lf 2056403) (lf 2056403))) (node (node (lf 11476885643) (lf 1135006071070359604) (lf 140750777450566) (lf 11476885643)) (node (lf 855780697969082534) (lf 963869282344288308) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 16443482329) (lf 140752723509296) (lf 16443482329) (lf 16443482329)) (node (lf 69826438225983) (lf 1153018271562596372) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 94561892663324) (lf 14161240211) (lf 14161240211)) (node (lf 101716906541208) (lf 1144027563506122810) (lf 101716906541208) (lf 101716906541208)) (node (lf 53332690034775) (lf 17181728988) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 103364831690778) (lf 3211559) (lf 3211559))) (node (node (lf 14966546575) (lf 1035945568885194780) (lf 14966546575) (lf 14966546575)) (node (lf 47834057990211) (lf 1022398488668962828) (lf 47834057990211) (lf 47834057990211)) (node (lf 15638257893) (lf 846767998806310924) (lf 15638257893) (lf 15638257893)) (node (lf 3490135) (lf 118759873577048) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1351813) (lf 117656804573212) (lf 1153035865627951152) (lf 1351813)) (node (lf 3959791659) (lf 918829986595946542) (lf 3959791659) (lf 3959791659)) (node (lf 52232104501263) (lf 124806919094328) (lf 52232104501263) (lf 52232104501263)) (node (lf 2007269) (lf 846773496498749454) (lf 2007269) (lf 2007269))) (node (node (lf 918828891447050372) (lf 112159112134714) (lf 8191291221909447508030) (lf 918828891447050372)) (node (lf 3959873587) (lf 125351036928054) (lf 3959873587) (lf 3959873587)) (node (lf 52232775721043) (lf 138001461510206) (lf 52232775721043) (lf 52232775721043)) (node (lf 3162371) (lf 990899680093700116) (lf 3162371) (lf 3162371))) (node (node (lf 14429659287) (lf 95663954444316) (lf 14429659287) (lf 14429659287)) (node (lf 16912982196) (lf 1135033558256894010) (lf 16912982196) (lf 16912982196)) (node (lf 1585320401457315920) (lf 1152999579327774732) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424565) (lf 8191183115727181119514) (lf 3424565) (lf 3424565))) (node (node (lf 11208532131) (lf 783720897055146028) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489772093574) (lf 1130522263121756172) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1859787) (lf 7010591487311040937996) (lf 1859787) (lf 1859787)) (node (lf 3473761) (lf 999907979665588294) (lf 3473761) (lf 3473761)))) (node (node (node (lf 335897) (lf 94566925942828) (lf 140750106329144) (lf 335897)) (node (lf 103915728511147) (lf 9371873826633658515502) (lf 103915728511147) (lf 103915728511147)) (node (lf 999913480378695822) (lf 17181728928) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 16577781975) (lf 7969885230639977381902) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 1035940071326973957) (lf 140752254009424) (lf 7600842263877932630150)) (node (lf 103915996995733) (lf 1026938369496236086) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441649815) (lf 1022431477373730878) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244301) (lf 140748227002390) (lf 3244301) (lf 3244301))) (node (node (lf 14563877013) (lf 3892756508) (lf 14563877013) (lf 14563877013)) (node (lf 17047216302) (lf 963883576398102606) (lf 17047216302) (lf 17047216302)) (node (lf 57731139018789) (lf 6493929530858903093260) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 990910675612794906) (lf 3408193) (lf 3408193))) (node (node (lf 125905692565667) (lf 1035922479140749356) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012103) (lf 1022425976594284558) (lf 15638012103) (lf 15638012103)) (node (lf 8523735087) (lf 140750105968652) (lf 8523735087) (lf 8523735087)) (node (lf 3539307) (lf 1153018272636338212) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 155659) (lf 3416479) (lf 1044938478783889446) (lf 155659)) (node (lf 1035920284480454790) (lf 8486466138791496826924) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535388872717) (lf 1022408384944848918) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 1153043559793541132) (lf 679987) (lf 679987))) (node (node (lf 1006739467) (lf 1144009971790233646) (lf 882809993186279486) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 1135006070465806388) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107586579) (lf 140752723427366) (lf 6107586579) (lf 6107586579)) (node (lf 1711436586065756268) (lf 936836693356052500) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1543675923) (lf 1035953265466703877) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 963882476215304250) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12691792317210438467608) (lf 1022435876628267088) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3277083) (lf 8191210135125922136086) (lf 3277083) (lf 3277083))) (node (node (lf 12819112091) (lf 112156629106716) (lf 12819112091) (lf 12819112091)) (node (lf 97926681079912863791333380) (lf 125351037239386) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108608413863) (lf 120957017620492) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490125) (lf 120958091526192) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335435) (lf 98964972404764) (lf 120958896963632) (lf 1335435)) (node (lf 12416524455) (lf 810743594062610478) (lf 12416524455) (lf 12416524455)) (node (lf 121509793800333) (lf 1022424877887946778) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 103364831592462) (lf 1728691) (lf 1728691))) (node (node (lf 24740957921293) (lf 3892756487) (lf 999917877149286488) (lf 24740957921293)) (node (lf 855780147877691534) (lf 98962489688116) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443449493) (lf 1022421581366280248) (lf 16443449493) (lf 16443449493)) (node (lf 14093884496544365527102) (lf 855787293226024980) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10182728842672787832836) (lf 94564040146972) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12416516248) (lf 1035945568885194810) (lf 12416516248) (lf 12416516248)) (node (lf 69825498701911) (lf 140754334498910) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326247) (lf 120957017735194) (lf 3326247) (lf 3326247))) (node (node (lf 14966841495) (lf 138546787336220) (lf 14966841495) (lf 14966841495)) (node (lf 98531217821732469624815622) (lf 124805308317708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241449) (lf 1153012773467504652) (lf 15638241449) (lf 15638241449)) (node (lf 3277145) (lf 17181409440) (lf 3277145) (lf 3277145)))) (node (node (node (lf 319495) (lf 126450682527749) (lf 999920075367235632) (lf 319495)) (node (lf 11611234467) (lf 95663954542638) (lf 11611234467) (lf 11611234467)) (node (lf 122609573945547) (lf 124807724400708) (lf 122609573945547) (lf 122609573945547)) (node (lf 1040503) (lf 846777894545326094) (lf 1040503) (lf 1040503))) (node (node (lf 9961448974183116652550) (lf 8926265402) (lf 999920076306759742) (lf 9961448974183116652550)) (node (lf 12148170899) (lf 963882476215304246) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 114361826566224) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326211) (lf 1153035863748902932) (lf 3326211) (lf 3326211))) (node (node (lf 1677910037) (lf 1144009971319816220) (lf 1677910037) (lf 1677910037)) (node (lf 1564735) (lf 963882476886474828) (lf 1564735) (lf 1564735)) (node (lf 193520556769360) (lf 6789068428839538032652) (lf 193520556769360) (lf 193520556769360)) (node (lf 3424567) (lf 972880883940524058) (lf 3424567) (lf 3424567))) (node (node (lf 12013854883) (lf 9297942734051098345516) (lf 12013854883) (lf 12013854883)) (node (lf 5436416071) (lf 1044959917515800588) (lf 5436416071) (lf 5436416071)) (node (lf 1663147) (lf 7969822179145682452492) (lf 1663147) (lf 1663147)) (node (lf 3375461) (lf 120960239009872) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1187975) (lf 1026915281966759980) (lf 1153025970560024632) (lf 1187975)) (node (lf 103915460059277) (lf 9371909855430677545006) (lf 103915460059277) (lf 103915460059277)) (node (lf 53331750412361) (lf 103365099675684) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852597337) (lf 1153035863346249742) (lf 7852597337) (lf 7852597337))) (node (node (lf 5435957263) (lf 113258623926350) (lf 140752254074968) (lf 5435957263)) (node (lf 101716973625493) (lf 6443188278) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 1044959920871243838) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244303) (lf 846773497035620374) (lf 3244303) (lf 3244303))) (node (node (lf 7969822190145161576596) (lf 6040240156) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 21475344432) (lf 9371909873022863589454) (lf 21475344432) (lf 21475344432)) (node (lf 107598678076771388835266596) (lf 7674521151578461880332) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3424579) (lf 1153043560733065242) (lf 3424579) (lf 3424579))) (node (node (lf 125906229502117) (lf 927836086473277484) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564335817) (lf 1044959917650018318) (lf 14564335817) (lf 14564335817)) (node (lf 15638077617) (lf 1153025967607234572) (lf 15638077617) (lf 15638077617)) (node (lf 3391859) (lf 855787294299766820) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548883) (lf 3539325) (lf 990906278371524646) (lf 548883)) (node (lf 2751782949) (lf 1026915279752085548) (lf 2751782949) (lf 2751782949)) (node (lf 12249124497688531386380) (lf 1022424877619511318) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2007267) (lf 6789068429939049660430) (lf 2007267) (lf 2007267))) (node (node (lf 5033385995) (lf 927840488210939956) (lf 999903583498125374) (lf 5033385995)) (node (lf 97318524510351) (lf 963869282075623476) (lf 97318524510351) (lf 97318524510351)) (node (lf 14430134467) (lf 138001327194160) (lf 14430134467) (lf 14430134467)) (node (lf 141304224719069) (lf 140748226986004) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10134659219) (lf 1144039658738401380) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 1035940071326974010) (lf 3825655861) (lf 3825655861)) (node (lf 12765696389844703002698) (lf 1044959922079203408) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3522845) (lf 1153030366324899862) (lf 3522845) (lf 3522845))) (node (node (lf 14966595735) (lf 113255738097692) (lf 14966595735) (lf 14966595735)) (node (lf 125907840311491) (lf 1135032458745249882) (lf 125907840311491) (lf 125907840311491)) (node (lf 1044962122311188646) (lf 6789140486433576091660) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3490127) (lf 972878685319921720) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1597603) (lf 8925921308) (lf 7969849220534656024624) (lf 1597603)) (node (lf 15637749925) (lf 918829986595913774) (lf 15637749925) (lf 15637749925)) (node (lf 990904631520952460) (lf 1022435873004388378) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 958565) (lf 999887087736700942) (lf 958565) (lf 958565))) (node (node (lf 81000833945388945089052676) (lf 8926216246) (lf 140752388063326) (lf 81000833945388945089052676)) (node (lf 11879702701) (lf 1144013269855109172) (lf 11879702701) (lf 11879702701)) (node (lf 16443285653) (lf 1130517868027969592) (lf 16443285653) (lf 16443285653)) (node (lf 141304358756543) (lf 999902481302142996) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 810731505810817156) (lf 1144008871808172060) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11585104751532957909034) (lf 126450683035706) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 69825364451407) (lf 6124958620587021942796) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522861) (lf 7010510430214329516058) (lf 3522861) (lf 3522861))) (node (node (lf 999903581619568790) (lf 138546787385372) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 127008023060679) (lf 103363489062924) (lf 127008023060679) (lf 127008023060679)) (node (lf 893003) (lf 7305703363693911605260) (lf 893003) (lf 893003)) (node (lf 3440987) (lf 936856485370658884) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1368199) (lf 138547525812252) (lf 855787295641944120) (lf 1368199)) (node (lf 783720904639398026) (lf 1144009971319914542) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 122609573945487) (lf 138003206111320) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523800679) (lf 855787292823371790) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731956875) (lf 126450682773511) (lf 7674737355146901635140) (lf 9731956875)) (node (lf 11363716797751741530148) (lf 1135019264605519926) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103367511432038939215151126) (lf 16846127292) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3383707) (lf 140752253517844) (lf 3383707) (lf 3383707))) (node (node (lf 5972893717) (lf 927840484519739420) (lf 5972893717) (lf 5972893717)) (node (lf 4228309039) (lf 9371909871923351961676) (lf 4228309039) (lf 4228309039)) (node (lf 811075) (lf 7969660049559096819724) (lf 811075) (lf 811075)) (node (lf 3359035) (lf 140750106083354) (lf 3359035) (lf 3359035))) (node (node (lf 55528357404707) (lf 9371756731943835041836) (lf 55528357404707) (lf 55528357404707)) (node (lf 5973286981) (lf 1022401787338113038) (lf 5973286981) (lf 5973286981)) (node (lf 7315693613) (lf 1153022669072302092) (lf 7315693613) (lf 7315693613)) (node (lf 3408231) (lf 122060555944030) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1187973) (lf 810743599364210734) (lf 990900782021263416) (lf 1187973)) (node (lf 103915460010125) (lf 1135002771931267118) (lf 103915460010125) (lf 103915460010125)) (node (lf 12396644407632502259728) (lf 1022439172210409508) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693418338862825528) (lf 1153043559927758862) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 9731956877) (lf 117656670437462) (lf 9731956877) (lf 9731956877)) (node (lf 134702322458773) (lf 139646433181750) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 1022435875822960708) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195157) (lf 7969822184643240591382) (lf 3195157) (lf 3195157))) (node (node (lf 50031738707987) (lf 138546787041308) (lf 50031738707987) (lf 50031738707987)) (node (lf 4765294659) (lf 1026933971449806926) (lf 4765294659) (lf 4765294659)) (node (lf 1099005867797004484) (lf 8559964867118130970636) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3260741) (lf 999889287967916068) (lf 3260741) (lf 3260741))) (node (node (lf 8412526040113556504708) (lf 1026915279751823404) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663051) (lf 103364025933844) (lf 1663051) (lf 1663051)) (node (lf 15570960560) (lf 990900779068473356) (lf 15570960560) (lf 15570960560)) (node (lf 3252619) (lf 999920074561929252) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 846777896827027504) (lf 1204357)) (node (lf 3288670245) (lf 1026915279752134700) (lf 3288670245) (lf 3288670245)) (node (lf 121510062301387) (lf 1022435872735952918) (lf 121510062301387) (lf 121510062301387)) (node (lf 2023651) (lf 720658413281001486) (lf 2023651) (lf 2023651))) (node (node (lf 13624254603) (lf 1026919680013271092) (lf 140750643232836) (lf 13624254603)) (node (lf 105015105904807) (lf 1135006070465839156) (lf 105015105904807) (lf 105015105904807)) (node (lf 14832787653) (lf 1022435874480783408) (lf 14832787653) (lf 14832787653)) (node (lf 1153060609606975676) (lf 990883187419037716) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10403111059) (lf 1144052852743716988) (lf 10403111059) (lf 10403111059)) (node (lf 466999) (lf 113255738097722) (lf 466999) (lf 466999)) (node (lf 104576584825607806998102042) (lf 140752723837016) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3260709) (lf 999920073622405142) (lf 3260709) (lf 3260709))) (node (node (lf 10403111055) (lf 1135020364117164060) (lf 10403111055) (lf 10403111055)) (node (lf 15369576645) (lf 9372081021903331885156) (lf 15369576645) (lf 15369576645)) (node (lf 7047274597) (lf 990882087370522636) (lf 7047274597) (lf 7047274597)) (node (lf 3359063) (lf 104466222415934) (lf 3359063) (lf 3359063)))) (node (node (node (lf 303109) (lf 3892543495) (lf 1153029268558086192) (lf 303109)) (node (lf 8560118009301034123428) (lf 95663954509870) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535523139599) (lf 124805576917028) (lf 44535523139599) (lf 44535523139599)) (node (lf 7852564533) (lf 1153011674090078222) (lf 7852564533) (lf 7852564533))) (node (node (lf 112711552868493) (lf 138547525812278) (lf 8191237178713918963774) (lf 112711552868493)) (node (lf 797232803100295312) (lf 113254932627510) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1098997070428668052) (lf 140752723574840) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1153061709118423230) (lf 7969849205141493235732) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 84023517546404981246148614) (lf 918829986595848220) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124557991190806554) (lf 126450683084858) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114587351) (lf 7010402336126691033100) (lf 17114587351) (lf 17114587351)) (node (lf 3211569) (lf 1153018271965249562) (lf 3211569) (lf 3211569))) (node (node (lf 10805772432) (lf 1135033558256893980) (lf 10805772432) (lf 10805772432)) (node (lf 127008023109831) (lf 1022424876948422668) (lf 127008023109831) (lf 127008023109831)) (node (lf 811083) (lf 8191147079233580695564) (lf 811083) (lf 811083)) (node (lf 3318163) (lf 140750643003460) (lf 3318163) (lf 3318163)))) (node (node (node (lf 204805) (lf 139647037456412) (lf 972880885953790008) (lf 204805)) (node (lf 11068532859376786292772) (lf 9371864819434403758126) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 122609439662223) (lf 124809469231198) (lf 122609439662223) (lf 122609439662223)) (node (lf 7986798647) (lf 140750105985038) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745222795) (lf 139646903238714) (lf 999920076843630662) (lf 11745222795)) (node (lf 103916265447603) (lf 1026933971449659446) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610110881991) (lf 127558584074344) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260681) (lf 828750302433181718) (lf 3260681) (lf 3260681))) (node (node (lf 12416393367) (lf 1026919677798285340) (lf 12416393367) (lf 12416393367)) (node (lf 69823216705591) (lf 1035940071327137868) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 1153002877862707212) (lf 1859779) (lf 1859779)) (node (lf 3506491) (lf 1153025968546758682) (lf 3506491) (lf 3506491))) (node (node (lf 88255274378863047984037892) (lf 963864884029079596) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7047159881) (lf 1022418280012775438) (lf 7047159881) (lf 7047159881)) (node (lf 8523735143) (lf 972880883000999948) (lf 8523735143) (lf 8523735143)) (node (lf 3359083) (lf 140753058922600) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1253521) (lf 918829990421299246) (lf 990910677626060856) (lf 1253521)) (node (lf 846771849111306380) (lf 9372080992216517935150) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448465) (lf 103365233893414) (lf 14027448465) (lf 14027448465)) (node (lf 1024123) (lf 1153003977911222292) (lf 1024123) (lf 1024123))) (node (node (lf 10805715085) (lf 8926265434) (lf 10805715085) (lf 10805715085)) (node (lf 9002839869819446395028) (lf 139646433230902) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076770979996205891734) (lf 140752723673156) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3326229) (lf 891816090379272214) (lf 3326229) (lf 3326229))) (node (node (lf 10403070090) (lf 117653516009500) (lf 10403070090) (lf 10403070090)) (node (lf 13356277955) (lf 117654187360342) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 990876589812301836) (lf 1892455) (lf 1892455)) (node (lf 3211591) (lf 972868789715271718) (lf 3211591) (lf 3211591))) (node (node (lf 88858040197222780681601030) (lf 7896125292435443646508) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6107553867) (lf 1022425976996937748) (lf 6107553867) (lf 6107553867)) (node (lf 958563) (lf 1153035863212032012) (lf 958563) (lf 958563)) (node (lf 3449251) (lf 1153018272770555942) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 972880884745830438) (lf 90119)) (node (lf 127005338427555) (lf 963864884297777196) (lf 127005338427555) (lf 127005338427555)) (node (lf 13893197963) (lf 1022401787874983958) (lf 13893197963) (lf 13893197963)) (node (lf 974899) (lf 999920072951316492) (lf 974899) (lf 974899))) (node (node (lf 1646761) (lf 1026916381478387758) (lf 140752253812792) (lf 1646761)) (node (lf 61026184060967) (lf 98962489393204) (lf 61026184060967) (lf 61026184060967)) (node (lf 6107619411) (lf 1130517866820010022) (lf 6107619411) (lf 6107619411)) (node (lf 2089211) (lf 103364831641620) (lf 2089211) (lf 2089211))) (node (node (lf 14027202705) (lf 125353386082400) (lf 14027202705) (lf 14027202705)) (node (lf 31339772698647) (lf 1144040757645852726) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510288983) (lf 1022439174492110918) (lf 6510288983) (lf 6510288983)) (node (lf 3293463) (lf 7674701301061115166742) (lf 3293463) (lf 3293463))) (node (node (lf 156132597465100) (lf 139646432919580) (lf 156132597465100) (lf 156132597465100)) (node (lf 8338874188302428700867) (lf 1144031961552781398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563297027211302) (lf 855771899526365196) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375437) (lf 103365905481776) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335431) (lf 94567060045852) (lf 891816092124102704) (lf 1335431)) (node (lf 7046897705) (lf 9371972904725949218860) (lf 7046897705) (lf 7046897705)) (node (lf 121510062301381) (lf 1022413882771505178) (lf 121510062301381) (lf 121510062301381)) (node (lf 2056371) (lf 7010456380421731205134) (lf 2056371) (lf 2056371))) (node (node (lf 13624369291) (lf 1144013270325116980) (lf 120960239239248) (lf 13624369291)) (node (lf 792729753094504590) (lf 963869282746941492) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14832836757) (lf 140754334122032) (lf 14832836757) (lf 14832836757)) (node (lf 14093884496544902529118) (lf 846777894947979284) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7748434236364146507923) (lf 918828887084204060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416614568) (lf 117653784674362) (lf 12416614568) (lf 12416614568)) (node (lf 53332690034767) (lf 17181925596) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227943) (lf 855771900465889306) (lf 3227943) (lf 3227943))) (node (node (lf 14966841499) (lf 1135024762163740700) (lf 14966841499) (lf 14966841499)) (node (lf 56630687948871) (lf 1022399588180606988) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257865) (lf 7010510422517748121612) (lf 15638257865) (lf 15638257865)) (node (lf 3178841) (lf 14765490336) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1613957) (lf 8926216220) (lf 990910677089189936) (lf 1613957)) (node (lf 3959808043) (lf 927837185984905262) (lf 3959808043) (lf 3959808043)) (node (lf 100949364644900102929465414) (lf 12617777251) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443547829) (lf 7674638246268285353998) (lf 16443547829) (lf 16443547829))) (node (node (lf 918828891648401540) (lf 113258623778874) (lf 990910678028714046) (lf 918828891648401540)) (node (lf 3959840803) (lf 126450682773558) (lf 3959840803) (lf 3959840803)) (node (lf 48934106587159) (lf 107764756799556) (lf 48934106587159) (lf 48934106587159)) (node (lf 3195139) (lf 1153029266679037972) (lf 3195139) (lf 3195139))) (node (node (lf 14429642899) (lf 1026916379263352860) (lf 14429642899) (lf 14429642899)) (node (lf 16912982188) (lf 1144040757645852730) (lf 16912982188) (lf 16912982188)) (node (lf 193520556818520) (lf 5534689831825006821388) (lf 193520556818520) (lf 193520556818520)) (node (lf 3522869) (lf 1153022670011826202) (lf 3522869) (lf 3522869))) (node (node (lf 11476967587) (lf 7895990184446622285868) (lf 11476967587) (lf 11476967587)) (node (lf 8486466157489704943750) (lf 124809334849548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859755) (lf 7231952416195958210572) (lf 1859755) (lf 1859755)) (node (lf 3490145) (lf 1044943975939375174) (lf 3490145) (lf 3490145)))) (node (node (node (lf 598041) (lf 927836090164428844) (lf 7969849224932702535736) (lf 598041)) (node (lf 97318390292621) (lf 963865983809404974) (lf 97318390292621) (lf 97318390292621)) (node (lf 999912930287337614) (lf 17181925536) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139654554501334) (lf 8560181040999756775438) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 1187857) (lf 963883578881130574) (lf 1153043564356943952) (lf 1187857)) (node (lf 99517816152213) (lf 1035945568885194806) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 1130517868430622782) (lf 135804250415255) (lf 135804250415255)) (node (lf 3260685) (lf 846767999477399574) (lf 3260685) (lf 3260685))) (node (node (lf 12416458905) (lf 112155286749212) (lf 12416458905) (lf 12416458905)) (node (lf 4228325425) (lf 8412679181188222074958) (lf 4228325425) (lf 4228325425)) (node (lf 59930162274341) (lf 6789077436038792790028) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440961) (lf 1153040262198132762) (lf 3440961) (lf 3440961))) (node (node (lf 125906229436579) (lf 1135001672419295276) (lf 125906229436579) (lf 125906229436579)) (node (lf 14027399365) (lf 1022431474152505358) (lf 14027399365) (lf 14027399365)) (node (lf 7449731119) (lf 7969849200743446724620) (lf 7449731119) (lf 7449731119)) (node (lf 3285391) (lf 7969822192339821985828) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 286731) (lf 3441021) (lf 140750106181670) (lf 286731)) (node (lf 1035923583082487942) (lf 9298122878036193493036) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 59928820162573) (lf 1022413882503069718) (lf 59928820162573) (lf 59928820162573)) (node (lf 111830139851395718072385586) (lf 1153049057351761932) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812045835) (lf 98964972421172) (lf 936853188714823742) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 1144013269854765108) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1761491) (lf 1022418282294476848) (lf 1761491) (lf 1761491)) (node (lf 208915598884980) (lf 972865490375082004) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1812111379) (lf 1035953267547095140) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407757334) (lf 112156226453562) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384969) (lf 124809335406672) (lf 14564384969) (lf 14564384969)) (node (lf 3375389) (lf 1153025968278323222) (lf 3375389) (lf 3375389))) (node (node (lf 14966595739) (lf 1135019264605519900) (lf 14966595739) (lf 14966595739)) (node (lf 11953940559313576148996) (lf 126450683084890) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 135805189808295) (lf 999887087602483212) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359055) (lf 999895885037682736) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1597579) (lf 98959536390151) (lf 999902483181191216) (lf 1597579)) (node (lf 15637749927) (lf 810743594331045934) (lf 15637749927) (lf 15637749927)) (node (lf 990906280989769924) (lf 1022425977399590938) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 9224480056518695862450) (lf 936836692953399310) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 42334217707533) (lf 112159112134710) (lf 140751985410136) (lf 42334217707533)) (node (lf 1450033) (lf 1144013269855060020) (lf 1450033) (lf 1450033)) (node (lf 16443482309) (lf 1022424879901212728) (lf 16443482309) (lf 16443482309)) (node (lf 115457101795695841518534718) (lf 936852086518841364) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10182836929063844724740) (lf 94564442800156) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101716906541208) (lf 1135024762163740730) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825498701903) (lf 140753059471464) (lf 69825498701903) (lf 69825498701903)) (node (lf 3375405) (lf 999887088542007322) (lf 3375405) (lf 3375405))) (node (node (lf 14966841487) (lf 139646433181724) (lf 14966841487) (lf 14966841487)) (node (lf 98531217821735768226848774) (lf 1022408384273760268) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1049465172316979368) (lf 6789194529629104635916) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3342681) (lf 120959031050302) (lf 3342681) (lf 3342681)))) (node (node (node (lf 581639) (lf 126452897726492) (lf 140752253747248) (lf 581639)) (node (lf 11611234443) (lf 1026916379263451182) (lf 11611234443) (lf 11611234443)) (node (lf 114912858300559) (lf 124807858618438) (lf 114912858300559) (lf 114912858300559)) (node (lf 974951) (lf 7305739393590442262542) (lf 974951) (lf 974951))) (node (node (lf 9961593089371192508422) (lf 125353251864634) (lf 1044956072580546622) (lf 9961593089371192508422)) (node (lf 98968060313746) (lf 112156226453558) (lf 98968060313746) (lf 98968060313746)) (node (lf 48934106488855) (lf 118759873077336) (lf 48934106488855) (lf 48934106488855)) (node (lf 3416479) (lf 990910675210141716) (lf 3416479) (lf 3416479))) (node (node (lf 3825410071) (lf 98959670804508) (lf 3825410071) (lf 3825410071)) (node (lf 4228341815) (lf 8412679180088710447180) (lf 4228341815) (lf 4228341815)) (node (lf 1859683) (lf 846758103201513484) (lf 1859683) (lf 1859683)) (node (lf 3473719) (lf 120958896783386) (lf 3473719) (lf 3473719))) (node (node (lf 12013887651) (lf 810742494550982700) (lf 12013887651) (lf 12013887651)) (node (lf 5973286983) (lf 140752723214348) (lf 5973286983) (lf 5973286983)) (node (lf 137454121730218) (lf 990893082486964236) (lf 137454121730218) (lf 137454121730218)) (node (lf 3424613) (lf 140751448309840) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1253511) (lf 1035922479140667397) (lf 990899682509619256) (lf 1253511)) (node (lf 103915728511141) (lf 95663954804782) (lf 103915728511141) (lf 103915728511141)) (node (lf 53331750412305) (lf 124807187562532) (lf 53331750412305) (lf 53331750412305)) (node (lf 7852466233) (lf 1153040261392826382) (lf 7852466233) (lf 7852466233))) (node (node (lf 3288473613) (lf 1026933973664432206) (lf 1153043564893814872) (lf 3288473613)) (node (lf 134702591025317) (lf 125351037190198) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 140752723623998) (lf 135804653068487) (lf 135804653068487)) (node (lf 3260687) (lf 990888685111476246) (lf 3260687) (lf 3260687))) (node (node (lf 1269787) (lf 6442893340) (lf 1269787) (lf 1269787)) (node (lf 175926021652528) (lf 113256140849230) (lf 175926021652528) (lf 175926021652528)) (node (lf 134705812644037) (lf 7969669056758351577100) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178821) (lf 747687708834709540) (lf 3178821) (lf 3178821))) (node (node (lf 6641602578041397330052) (lf 963864884029112364) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638077641) (lf 140752723230734) (lf 15638077641) (lf 15638077641)) (node (lf 17248690353) (lf 7969876222341210996748) (lf 17248690353) (lf 17248690353)) (node (lf 3424627) (lf 936852087592583204) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548899) (lf 3359103) (lf 1153035864956862502) (lf 548899)) (node (lf 3288670247) (lf 1035922479141044268) (lf 3288670247) (lf 3288670247)) (node (lf 12249124496039062568972) (lf 1022425977131155478) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007251) (lf 7010429358823966933006) (lf 2007251) (lf 2007251))) (node (node (lf 9597722763) (lf 963869285229969460) (lf 1044939579771912254) (lf 9597722763)) (node (lf 105015240155303) (lf 98962086772788) (lf 105015240155303) (lf 105015240155303)) (node (lf 14430134419) (lf 1022424879364341808) (lf 14430134419) (lf 14430134419)) (node (lf 141304224719037) (lf 846766899831537684) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10403094675) (lf 1135033558256893957) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813353) (lf 1135019264605519930) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696389844703002650) (lf 124809335472216) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178789) (lf 990906277297782806) (lf 3178789) (lf 3178789))) (node (node (lf 12819112079) (lf 113256140750876) (lf 12819112079) (lf 12819112079)) (node (lf 15369543875) (lf 1135032458745249888) (lf 15369543875) (lf 15369543875)) (node (lf 9076843046387410583718) (lf 846766899294666764) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178833) (lf 120958628397112) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7158066364012550996100) (lf 3624108039) (lf 990896383437815856) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 927837185984872494) (lf 12416589993) (lf 12416589993)) (node (lf 990906280989720716) (lf 124809334964250) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 958517) (lf 1044923084010487822) (lf 958517) (lf 958517))) (node (node (lf 81000834017446539126980612) (lf 8926265398) (lf 140753059151976) (lf 81000834017446539126980612)) (node (lf 11879702673) (lf 9371972909123995729972) (lf 11879702673) (lf 11879702673)) (node (lf 1098999269854691524) (lf 124809335210040) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 140204310257855) (lf 1044938477575929876) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1237015) (lf 810743593928343580) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909018) (lf 138546787336250) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 69825364418639) (lf 6493893502061884063756) (lf 69825364418639) (lf 69825364418639)) (node (lf 3408175) (lf 990883187821690906) (lf 3408175) (lf 3408175))) (node (node (lf 999903581619568782) (lf 139646433230876) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 118211393151171) (lf 124807187365900) (lf 118211393151171) (lf 118211393151171)) (node (lf 892971) (lf 7674638245168773726220) (lf 892971) (lf 892971)) (node (lf 3473755) (lf 972885282389688388) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1630343) (lf 139646432673797) (lf 882808893406216248) (lf 1630343)) (node (lf 1417261) (lf 7896125293534955274286) (lf 1417261) (lf 1417261)) (node (lf 122609439695047) (lf 15235514528) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523800663) (lf 972880883135217678) (lf 8523800663) (lf 8523800663))) (node (node (lf 96216999387275) (lf 126452897726522) (lf 1153035867104346182) (lf 96216999387275)) (node (lf 11363716797751741530132) (lf 1144026463994478646) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 122610110882003) (lf 122058407960670) (lf 122610110882003) (lf 122610110882003)) (node (lf 3178761) (lf 1153043560330412052) (lf 3178761) (lf 3178761))) (node (node (lf 5973155865) (lf 963869282075574300) (lf 5973155865) (lf 5973155865)) (node (lf 8523341879) (lf 112156629221452) (lf 8523341879) (lf 8523341879)) (node (lf 811043) (lf 990873291277369356) (lf 811043) (lf 811043)) (node (lf 3391803) (lf 7969849208440028119066) (lf 3391803) (lf 3391803))) (node (node (lf 55528357437477) (lf 94561892745260) (lf 55528357437477) (lf 55528357437477)) (node (lf 7047028805) (lf 124805308334094) (lf 7047028805) (lf 7047028805)) (node (lf 8389501005) (lf 855787292689154060) (lf 8389501005) (lf 8389501005)) (node (lf 3424615) (lf 127558114082920) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1253509) (lf 95666437537838) (lf 1153030368606601272) (lf 1253509)) (node (lf 846773498580123812) (lf 1144009971320225838) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14027448525) (lf 140752723410980) (lf 14027448525) (lf 14027448525)) (node (lf 1693418338862694456) (lf 1153049057485979662) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 10805715087) (lf 1026938371710943318) (lf 10805715087) (lf 10805715087)) (node (lf 6936804533563976614036) (lf 125351037239350) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 124809335308356) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227925) (lf 990893083158052886) (lf 3227925) (lf 3227925))) (node (node (lf 50031738707979) (lf 139646432886812) (lf 50031738707979) (lf 50031738707979)) (node (lf 5570601027) (lf 1035941170838765646) (lf 5570601027) (lf 5570601027)) (node (lf 1099005867797004452) (lf 1153003977374351372) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3293509) (lf 1044925284241702948) (lf 3293509) (lf 3293509))) (node (node (lf 8412526040113757855876) (lf 1035922479140782124) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5302231115) (lf 124807187431444) (lf 5302231115) (lf 5302231115)) (node (lf 17181573296) (lf 1153030365653811212) (lf 17181573296) (lf 17181573296)) (node (lf 3375481) (lf 1044956070835716132) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 990893084902883376) (lf 1335429)) (node (lf 3825541157) (lf 1135001672419639340) (lf 3825541157) (lf 3825541157)) (node (lf 114912724082829) (lf 124809334931478) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023635) (lf 6124994650483552600078) (lf 2023635) (lf 2023635))) (node (node (lf 10403045515) (lf 1026919677798285319) (lf 972886383780364358) (lf 10403045515)) (node (lf 96218744414351) (lf 1144013269854797876) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832787605) (lf 124809335144496) (lf 14832787605) (lf 14832787605)) (node (lf 1153060609606779068) (lf 1153012774004375572) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 12013723795) (lf 783720896249823260) (lf 12013723795) (lf 12013723795)) (node (lf 466997) (lf 113256140750906) (lf 466997) (lf 466997)) (node (lf 16980353229) (lf 140754334449752) (lf 16980353229) (lf 16980353229)) (node (lf 3309861) (lf 140752253534230) (lf 3309861) (lf 3309861))) (node (node (lf 12819062935) (lf 1144027563506122780) (lf 12819062935) (lf 12819062935)) (node (lf 15369609413) (lf 9372081023002843512934) (lf 15369609413) (lf 15369609413)) (node (lf 57731273498697) (lf 8560027917512914272268) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408215) (lf 107764757299268) (lf 3408215) (lf 3408215)))) (node (node (node (lf 565253) (lf 9060171804) (lf 990900781484392496) (lf 565253)) (node (lf 1400875) (lf 1026916379263418414) (lf 1400875) (lf 1400875)) (node (lf 52232238784583) (lf 124805711134758) (lf 52232238784583) (lf 52232238784583)) (node (lf 16980549861) (lf 846767998940528654) (lf 16980549861) (lf 16980549861))) (node (node (lf 774698310208405636) (lf 139646432886789) (lf 990900782423916606) (lf 774698310208405636)) (node (lf 1466419) (lf 117653516009526) (lf 1466419) (lf 1466419)) (node (lf 1098999269451923604) (lf 140749837393976) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 1148555360443547838) (lf 990896381558767636) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10256777044238889312262) (lf 927837185984806940) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 139100905971885) (lf 138546787385402) (lf 139100905971885) (lf 139100905971885)) (node (lf 17114587343) (lf 7969633027961332547596) (lf 17114587343) (lf 17114587343)) (node (lf 3309873) (lf 846777895350632474) (lf 3309873) (lf 3309873))) (node (node (lf 1335331) (lf 1144040757645852700) (lf 1335331) (lf 1335331)) (node (lf 7896134315035445444742) (lf 1022425976460066828) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811051) (lf 8560081960708442816524) (lf 811051) (lf 811051)) (node (lf 3375457) (lf 936857584882286662) (lf 3375457) (lf 3375457)))) (node (node (node (lf 204817) (lf 783720902088310828) (lf 120958897029176) (lf 204817)) (node (lf 11068532859376786292748) (lf 7896134300734210031662) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 999913480378728646) (lf 122056529109086) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 7986667575) (lf 990896381156114446) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706443) (lf 927853682350473292) (lf 1153043563685855302) (lf 13892706443)) (node (lf 101716973740197) (lf 1144027563506122806) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653084887) (lf 17181925564) (lf 135804653084887) (lf 135804653084887)) (node (lf 3293449) (lf 103364831658006) (lf 3293449) (lf 3293449))) (node (node (lf 14563877015) (lf 1035926877187244060) (lf 14563877015) (lf 14563877015)) (node (lf 69823216705583) (lf 1135019264605683788) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 5682272791614206427148) (lf 1859747) (lf 1859747)) (node (lf 3522875) (lf 990899680496353306) (lf 3522875) (lf 3522875))) (node (node (lf 88255274414891845003001860) (lf 94564040228908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13490512069) (lf 103363623280654) (lf 13490512069) (lf 13490512069)) (node (lf 7449927759) (lf 120958896668684) (lf 7449927759) (lf 7449927759)) (node (lf 3391851) (lf 1153012775078117412) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1384593) (lf 927837189676056622) (lf 8191327247407931654200) (lf 1384593)) (node (lf 846773498580074636) (lf 98959939256372) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027432137) (lf 124807187578918) (lf 14027432137) (lf 14027432137)) (node (lf 1040507) (lf 720660612706942996) (lf 1040507) (lf 1040507))) (node (node (lf 11879456909) (lf 125353251864666) (lf 11879456909) (lf 11879456909)) (node (lf 9002857884217955877012) (lf 1035953265466703926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061472918) (lf 140754334285892) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3162391) (lf 972880883672088598) (lf 3162391) (lf 3162391))) (node (node (lf 15944730714125) (lf 6040272924) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 1144031961552732246) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 1153006176397639692) (lf 61029942616103) (lf 61029942616103)) (node (lf 3227975) (lf 120957420437542) (lf 3227975) (lf 3227975))) (node (node (lf 88859811084653856798556166) (lf 918828888023990316) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893214411) (lf 124809334915092) (lf 13893214411) (lf 13893214411)) (node (lf 958547) (lf 990910674673270796) (lf 958547) (lf 958547)) (node (lf 3473785) (lf 846777896155938854) (lf 3473785) (lf 3473785)))))))
set_option maxRecDepth 524288 in
private def p39330 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd641a9887aa11b159484652338a661a9a918cd8502fe3c92349c6930ea948be40a86d306d1469e33e91a70d19136626c862ea45b0b0c16a522b859e18ba914d1dd2441489e12291d6a44b01040229223856a092c13c522185820c54185521f8e721d6a90ec1d918dd482e905806aa0e33fac2b29070a43714f435c5219a2661d8a3e8c7e90fa1485e2ee8582a42b1a1c14d83648db71fd436d806aa3e747cc03547ad80d61eb40ed52138c7217442a882fd03a615ac34687cf8f9e1ff4407521182ba0222907c7a70dff201437f47ed901a1fb4307520d899e23a237ac8070de9482e37186d8a413043409d52019a5a1a1c9008b6da4121494293852916d948269048b7b0a622e1a904c5330a6a2d92900c68724022e4c29bcb6f0a6e2df2900c68716c62dfe5bf852b16e52d8e296852f16c547f68fe920114f947ee56491fb1611481e16182c515194816186881d0e9b1ff43a647ef8ffa1fbc3074743901a1d0a901c6ed0f571fd43d546e9900a1ba2900c35b16111e8e32d84d30f46160a371c8070dc547fe0b48103011147f61ae91fb86be29028fcc1050111241e482890701111eb638c86d88dbb01ac36e87aca3ef0bac1a251f3a3e61b6a8fac7ab23e71fd43cc471b8fea1c6a48ac913122a02228f8c0fb011147be87f8368a3db05ac04447b98cae14cc24385170f721f243ae8821067216ec35751eb84e60d1a8f4c2b5055113560a7815709a9130619c91e50a3912e625c86170981479e2ec8690a3cb1d7c3b587baa3c71a1c33086baa26315243d8d1310f611e863fe87a08f2b1f243ca51e1820e022289cc68302e644e28efc76b0ebd47763a787d98fd21f628bfc5c322fe1d6a8bdc68306ba45ea147c2b1051d205e40b87550d5319fc35486070669476e8998808a3b30abc15251d78d060d3c8bd51d5890e149428a51d3901a1f028c0c5532301474632a85dd0d4d473e1d38582a39b11dc23051cb87fe10ba8e4c3eb0111471e36e806aa38b0fc404451c3890e13528e0c58d0b5d1b5636a872e8fc71f8c2e1517d8cc61ae2367c6cf10151ece340881710361b5436788090f6645f42da8690a3171a041fd85d7231546fe1ff91bd81c6118a8ddc48f09f546e630c862d097546de40c87b0a36b1a647ed46ad8cfe1ab28d9c5e30d5946c6405880d0ec91e3e898878e8f8f196435546d18da21f1a8d7c641097546b62488493006d13fe11c82bc89f313fc30f84f8a357179433f865906c21aa28d4c407080a00da8d3d185234b19fc32a85dd0d51161e2a98586a347156c1de86650b31468636086baa33f08bc1148576a33b156c2af820a8fbb1b543ee85c28fbf170c14687df101a1cda8cdc6d10f7146662eb868b8a6a19fc8cb868b10121b543d888170ed1465e29a83fd0bc619fc2fd85ff0d4e44bc28a5195901a1eca8c9c403080200da897d12f0f6546463eb881ca31f15742af8036a31b20443c5c7e90f15462e40d86cf0f66205c36a88090d1617fc28a51898cfe1aa28c3c5590c7e15da8c2d175102d1f5e3fe87d6a307091c1465181874e161a3d1c7d90fd21e8a8bfc7e90fc5449689286aea2fb1a0428a85ff0d1d45ee16283348d4f19fc35351798a2a10543d888190f0d45de3d891759032202239cc7e90e711b763f386dca2e70df41e04301808a08a40e281f285ef0bdc30c8300a2e3040c0de516f80aa08ac14b8208817f010413980bea2db046c08c862e9f8302fc04e82530b9d135e26b84df0c5d3efe7df8fc1079a3f2a7dfc3cf07b23efa8b5c58b0ccd45a602181630111459e2c683e5229945962ad85cea2c707140f8516185f60bdc32382350b5d457e32482faa2bb015c1c083ff077d456e2ac855d07414566115822904ed455e62783cd18a1115e22b8381077d45560e58254a1eb115c87a515382d60fc48a94f8387fe173a7b7cf6f1f0608547bb4f6f843608847b7514d80aa45328a9c055045a02228a8c1170269453e08b81630269453610680350785452e27784e90c5d452602b83e50111451e2ad86870cc218ba8a2c275227d450e08b82ed0269450613b913f808202fa38cc8070e3144f61148055038a0832003c29700aa08ac10740018022001c000806b07521b5c3bdc8050ef51a4e36a88090d2544ee33e87550eba1b5436888090f72145c28c85ff0b6a1a4a89cc33b0c1a146a89bc6850c7e1a7289ac3ef011116ce2d9869310121b543aa87eb066a16fc30745b38b6616dc30783350fde1ff43ac513390321d52898c8190f7d44be367881aa25b11ac1fb8414a2570edc01b512988d61522893c2b106d91d5e33f87570eba1b3c368881b0f721a9c2dc851884c3176c1305125a22a0ce2891c1b5053606ca2bac5590ae9448638187f50dd9447e0e982af04b91da633f85e307fa1a9c30285148da71b4c3b4511da1fa1efa88dc1ed223315641cf857aa22f18ec2ec868ca22b206c889c80d0ead09860588260a2230b0c19a510f88d61512886c67f0f621ecc36a86cf1012206c34585b10d4d442e23991098dd220143cb51078cfe1aac40d86cf0f660fec2ed91070c121452883c67f0bca090435483298b86206c40687de864f0ca40418326a20b18cc2eb868ca207141c32891018c6e0c7c33b50ff8ec643f640c8816a1f7190435050f98162361287bc0b1030543d61c083c6a1e714ac1fb83a7088d) (ReplayFast.packedGroup 6 0x1d6296fc6ab223a151a405c80b0a8d47ce8f98472a5bb466c41086aaa5b7193496552d98d9e1a3296bc5070f631ec493a52d5813644fa969c1e304ed4b463898182a59f0ef422f52c3a586151a966c6610d714b2e319910da21a14542da85b925931a348c286a6a58f08fc19e52c58a0e151a961c7c10f7e1b3c87e868d0b621a9a960d0fd0a2a16e435352bf8fa215a295ec3a309a54aee01682cea573466c28b52b3a33e4acc10452b7a30a1a3295ac1c903dd4ace0e28576a5630df41df51a1a4aa11ac8d08812a55f1a348ed8336a55b19841f183f10b214aae24784b681af094c06b82a8a5533f3c7e484411c714a9e1178208a54b0b8409a52a390424742950d1950a294a7e1c5876100d54a7631a85688f3b1e743fb529b9fa63f242678ee487370e6c2ba460fa336183a94cc6cf0ff14a5e01983c0a52b05ac28952938c6a167433a52918ef21ed2947c2a905560944106528d89a64a2e3d087b4a513058c09a5287a2da04d2942cfdd1fa619c47cd528383da0be2940c5d90d1949fe36386eaa4fb04f493dc6ff0d9949e63228574a4ef18fc2ba527587f61f8a3d8c7b10a8d49562eb868ca43719141cf8574a42f45dc34747f188d61fc2909c6332413175c8bc91770d19479e8ed8338a3ab147c34d51cf89ba144a8d0c6d10a8945e6243914387f6145289cc23103ed44961fe8514a2230fec28c50f38a0e19ca3c8c7910f42134a7e0c2410f7920661be83c2901b19f490944c18d061302403c68122f1201633e85b28ffb156492a47a38aa61e8a3fdc3fb22711ee634187b88feb01047e047f38cb6473a3b4c5350ed11fc62ef90f28fd71a0c88847e9809648223f3c553242d1f96343921a8fc71a048ea47e18cfa479a3e9c68723411f1e33f87c68f93058c8a143398d060ce22b4c5510ad104ae01d812a8b07154c2c141dd807a07720efc03d03bd076e01e81da871b00fc1c6438b807e0e2a1c7c03f071d02de01c80b6816700e405940b5807202d209ec04b027904ee025813a827f012c09f4139809604e2097c03b025d033602480cc81a3012406840cf8092033a069c04901a507fe02681fe8403013410041fd809a07f21c8c03f0721078601e81e084070134101412d807604b21d5c04f07550eb602783ac8753013c1d443af809e0eba355c67f0d551cc640687308dc32064370479d90321f4a3c0c8190f391d2640c87488d931f9c36447758fce1dd2394c7e70e511c763f3871c8dcf1f9c37346ef8fce1bba3bfc7e70f011dce3fa87728e4f1fd439347038fea1c0a37bc7f50ded1dae3fa877e8ea71dac3a947478ed61d1a39ac76b0e691c563b587148f4b1f243d2478d8f921e32389c7c90e251ef63f487e286f71ff41bd47798ffa1fea3a2c7fd0e891d863b087788f5f1d843d7479b8ec21e6a3c2c7610f091cfe3de873e8e571ef4395471f8f7a1c7a363c8070d8d1dc640387708d8b20143624723900a1c8a307c7f30c1d1db63f8860e8dc31fac30745c38fca170a36fc7e10b850dee3b6837a80d71b8403546d98dbe01aa36bc6d900d51b3636b806a80331b3400c46c98d920062365c6cb00311b1e36380188ebf0d7c2f2867f02e6091c89246af8ebe1dac41186aea36719fc8d943358d060cd219ec68306790cde341833686771a0c19d46918cfa1a42882c67d22091abe33f86ae8a331a0428c451d8d02147228ac6810a29145e34085168a371a0428d456b8aa215aa2b6c5510ad9497e02b925ea4c3015c930527388ee49228f4c24b23d145f6343917c817f03fc05f50fb8d0a43ea8cfc559233d45ce02b9172a1eb015c87a445780ae115a8b1c22922c5453e021914ea2cf08bc8b3515180864542938c0992289082602a820884170154105420d80aa0832108c05504210f0e02b83c2878f015c1e343c180ae0f021dfc057077d0f1602b83c48d771a1c35d46bd8d0e1af235cc6870d711afe34386be841f015410741f1808a07c2062c0410189030602080c083a3157c0e843878aba0e1a09ac0430269039602880e48b33156c2cc414980a60522061c0410185031e02080c68aef15642bb45978ab6165a2cac55b0b29164e2ad85928b23156c2c841ef808a07ba0fbc04503ed07ce02281f283eb01140fa43a1808e0e8288bc67d222d15e62ac85788af715642bd46a18d0a1a8234fc6850d3d1a76342869c8d371a1434d525b8cfa496a923c045248d467602a919ca2b7011c8ad46c58d8a0062937c0a124db028c2e7526b878615741c1862ea4d318bc0939266892f125424b8036a4cf171c2e280a9231d49967fc901d060e3bb2931c03300561022930c44b24bf0e041e0525d80a20154153525b8d021a0c59b52598baa076412e525780ae13e292ac55f0b8e07cc13c525387ee11ac22452518576490a927cfb90aca3dca926c48f0979492e0b481bc864b05ac192524987fe118a923c071004e07ca922c4770bed490e23e85f68d2719f434945858aa6178432e8584a3a7091c40bc35f102d202e8e9880a8b0b07ec2c248178bca1d5633e88168dab1b543aa52418c721744346c67d0d191cce3f48732a47f0d5c431523d9fe23ae41699064a4772fcc5d6923982fe309287fd0ff06d548de12391d68d1f19f43475111848e44428bac2650b9d425e74a8d9102fe3cc240bc68d22ea205a846d08d212d1e4e3f48792a46b)) (q (ReplayFast.packedGroup 6 0xe2aa08c71f0eed471611d91c486570574116832a8e5b16040ff83af0f0a1cb2a07c6ff0271503601c80f10d99502e2c484e307855026018802d02f94716013801f02d64712a03c3f10af616baa02c6470af5500e1f2858d1f060f02a00c7850e114ffe1ba838aa7fb1b6439f82b2a7f70d641a8835515954f169e28716a7f3021c0418512a7ef04e400981fca75f02449d7938ca7eb059c0de53f38c22187c25d53f182d24f9c9f7c08103794fb61b186bca7d7150c82253e98ec21bf29f3c1690a254f9604281bca7c744cc9f0c76306d54f7e0b5832ca7bb03f492553db87a21b6a9ecc5cd04ed4f5e32186a0a7ab107c2e753d3843e00f4025814f238d4f460aa810d099e04f224cc499095218ba9e7c14d021a04b49e180cea79b114c07253cb82464f2604c817ca78f0b3419553c58e4607fa9e1c6f70dd94f06091862ea77f043409653bd839207ca9ddc4e50a250bd611a803122da0bd49dcc57103e54ede1148208a76b13940a453b38b1216ba9d8c10f02fe04b29d7d3a5016d4eb653b853514dd4eae04c80c0a7530c1c0e08200a74f023406780b5274b1b8c37553a382564d2c09d53a18396020c30c8577041201bc03b80830496094c0f782cd006d034604680d0a73f01f428946a9a1fa44cc354539d8eca1d8c88990fd0d51180e34186030f7a1d6c40f86a88c07180c305939ba3124e6688a8334a72f026c9cac101018144ae24b919109ee051c895538f846207ca9bdc23303e14d6e160831505a94d6637687030275472602391c8a42b471c03587050f0a04f400a83a8893b11dc1ff938f08c612743438b8b81c60d9224ec47707fe4e3c23193590b9e0a8422f92150bea12749ad8b8b26f60c9a9adc6b306c92e2e23b938f242a17d411d9377237512be3f091db244d127623b83ff271e118c9ac85cf08be48542fa83e50476166c02b935b077a16242d2849d01ea45a42578b8aa7271e94400536b8a664b6a9aec6a306c941262948a669717028407a8b8a972b1944283852509a52e2e193913f049a29e632491ad097912be05080f522d24d6c1c4842d095e1b0c87d826d227d12be15080a1047e0d3418986c1064e192425d8485235a0934257936b26ba18d45c58a79172e2e5451282b10a0e1494824535d8cea200c9ae86d314f24bd4512536b8ca61944574535d8ffe1fe43e891130ad217544fc91d713cd4afe37087f6895f496c25786330cf61fe488986cf24824a044f191d713e920161628804895f18cc257935d0ca2141c33a8b3b0ffe174495f535da6ba2cac9b2c68d0f9e15a2257c633095e141c9ae868d101e20243bc91330cea2e063038334895f18cc25786510cea1fe488986cf066a49041628af6895f18cc5048ae317024a0432982c50aa24c1a24ec2a1014210c4219849d095e18bc19382df05ba0b2c13f8254a42b11dc1ff938f08c6117c9ac85eb046e03e49af92150b9e09349b2916f0d66164c9b5521588ee0ffc9c7921508c54e3e23b938f0bea1ad49ac83ff26ca1a14361538f88ee0ffc0d7846100ae08ec35a935926b61b0c34286410b9e4df421986a101364e449c74f8981d63e229c8c16305d60cba9c7c4bb235a09441b2538d8122033a9c3c0ed1c554df628f86c2a0770f641e9903a9d3300ec01f803d1d314d661ff84770ab615649ac823b0b5e0f949c353598c3a188c2ad855f08ee0ffc9ad85f526b2014407c829b035e037c0d4845f23224df41b2538b8bca091c3aa535988ee17d42ad82370c3a0ffc9ac8460a713058c17f538788c206bc22f538581da49ea9c1c085010e0cb29b7c07f26dd4e0603f937f80fa0cba9bec4770d660c9c9bd936b0be94dee40c805704760f942d7864724d60b7c2bd53798c9e18cc33a87ff0ff21f6436785830b621a329bbc15d06594dd694c868ea323125c27d46558caa46948c887e6a6e7188431684faa6e3049c01b536f80fa0cb29b5c23707fe1a1c35a86b308c64d7c9b588190862099c2e79359a6b24db6042832c90330f7c40c536b846e015c1ff935b076202240ae91baa6d319548d2929326cf1de440e53658b9e0a4c1b253638382076a9b0c27103e14d7e14d80f905794d762e885d914154d6e023804108614d662ae8629078614ec23181a909f54d5e865908106ce412a9aac6ad223a15229a9c0b1030d4d468c2868ea69f03f4063534d82564d2e37a8700a6931cc43b253478442471a9a2c6330d1d4d0e1618336a6830fec20b533f8c9a1aaa99ec1ed05f94cee3269318a673192431753378162105a99ac665077a1642999c1d90c7a15aa998c2c10fdd4cbe321869ca65b193c3f7532b8b6e1a32994c24b04f54c9e12582a8a64b092c2e7532383b20b52990c1ed05fd4c7e18e8676a63b44bc28c531ba352173a941c64725054c6634691850d5544ee0b9913aa62f191c2ba53158b7a1452989c097006d1ee60b987b8a62307b42bb530f83f60a32986c65d03f616148eed1dd06153f062f38fc0a237191488d530b8c761a3a984c7790ced4c1e3708808a60b1b6c3765303a3ca1462980c5cd04f54bfe1628336a27744ec19b52fd81fa10c297dc22d041d4be604083a0a5ef12ec25c864507414bd61588368a5e7123c27b52f1891e12ea977c16706594bb626790dca5d70e4c25b52e98da22002973c6f50dad4b960f6857aa5c7091419c52e18ef2) (q (ReplayFast.packedGroup 6 0x1ff42e3827b2a123124a86c1612a1703f40de55098b8e1ff413b95010c2a18ac2ac855f05f607cc03f80832a0f06f462455058ab615649b6c23b26da16baa81c42b018154062e387fd29fa31229c4c32727120cb2a7fc3db07ae33ca3d6c1c10f594d9e9b391a4a9fb059c0de810301fa09eaa7dc02300da0302a56c2ed295953e60b194f7846e0cb2a7ac09701c931e663c8ca3042e322a63cc225043631e2a60c3e3298153ce6298c5d0a863142a78c705027553be3de875b067553b609d920f0a1953ae07491c6a9470564a5154e98dd20332a73c43f23e5539618e8a86a9870f9ca6154ad8ab2157ca5654e38d32348a3a0d1330e81538601580c0a9bf114c1e054dd8aca3132a6dc0e506ca06c2a6cc7750e09535e34c8c64a99f013c0258c16a96f00ac09a54a78c3a18a42ad855d09fa13ec22883c08ffb0cfc2ac855b299e529ca5b87fd249606f404280830b5e535c34c8d1ca9af348c68b8671196d34766978d1d0ce232f2a6ac3f10b5d534e06d8462a9a3156c2af820ca99f3194a66c69918ad532e2ac855f046a07caa64c23504f1531e29284870a2d531615d85f6a98747548ad54c18ab6157426e83c2a97f0a149fe52298cba0d542c281fb245120c64168831011120ae414882b011152f621394bb87ce0e82a5cc2b9047617caa4fc043293d52de03a8077037952d60358761072152ce40d9113066d52961a994a4a96331ac2b28caea94f529c0b38075037952be0808482a95b08cc0f945378d462db429b54ab988a30f41698bf2a9530ad41b24c219a0e34642678c20a94f1ff49fa54a586ae2b0aa50c2b50be5527e08b8099231d1ff603f810301fa1ff2988c07f037948663dd91df066d47061fe8518a29b1b0435c4e778c7e1a82737d21906d9390e32393109c7b14cc2948b28964f2c9c2968b32913f0f948e0432b80960cac71146dd8dba1432195d4a1009a390c1958e53009e39a48a6858d1cee227c3388e6e97e30734167489f809a390c5f78bf1009e39a48a6858f113e50849da489f809e39a40268e43229a163473b858f29422fc45f786190c8a0cac1808e531c7a19c47378499095a398c44f8e1aa29b0134721804f1cd22fc45f7949f041a00c40e694a5293a45340a454a5809e39a40268e43293e083401893b51cde5284322832b1ca619c473b83e50b5d4ed60af93b4a93f013c73480870106527c73784e5078600cc0a4549f809a527c72154a3822a04d2a50c04d1c86013c7348bf117de1924a5084e5293a39bc0e694a3041a527e117822d293e39daa51c04f1cd252840268e4309ca39bc2c68e77294608b4a4f54a3809e39a40268e430b1a39dca5094a309ca529c73754a1a9465284324804d1c86013c7348bf117de5292a51c15b1c715286a50804f1cd20f8c1ef80850c9212f42478493029152860428649009e39a45f88bef022a528472982e1294552860278e6907c6021c04286492941470611791c0a94f19c41968e52913f0b4c2b2889ea94b052401994210b1e0f0aa50c04d1c86013c7348bf117de52841068031039a528ea4e8148a94339bc0268e43009e39a42c686711ced527e3388e52a93b13b427a862ea29b0214041914ca93708b41065499822a05640a45497838a07ba8eac64123a9525607f913ea9270a2c7fc4597845608e42cb4b95890e2e52a48c6210c3215d41be8590a91f058409a548d8b324a9c2c84f338af608d42ba4e979e66365c0bf8e96a9170e542bd52fd820a4bf2a44c48101fa10caa43c05300a206eaa42c1032495520e243851ca6130d5c3e3831d26122072a40c23b28ff059c197547d87fe11dc967547b8d8245f2a3cc55b0cca4ce2a3bc4bd085a12eaa3ac6ef0e194ce62479338a8e7121c8bb5471890e195c88647f38aa61fca8bbc68d22ee4492a37c6510a0e1a34a36d2990ce551ae2c186730746140c27b5469a53219daa33c3bd0cca13da919c657246551961fb8446a8c7147c87d54618ab63e0aa2fd1df1046462288cc64522315176360869ca8b70d5c8c4473d844a03bc05982b30dc61cf23cec6730f3a160aa2cc2cd22da0bfaa2bd1890b760cd2916c31f245951562d285f0a8a74d9c8c45451863e0b0c3f687f90ce91b8616086e0a89b0fac1d0491f928a247ca265449a24a51168cd88130d214a8e1d387a2923f4a8c4a68631123e510e360869aa8830c741a79227226f48641b4491f8c6e24dc951894d0bfe147c49e8943226e1a6419f893b123e51043dd91df244e24e2a20d14324ea510a89bc635128e4a8c4a686c1226d4a8e2ff8631289218d44a39441288a250c2bb91430b4a466c9518948a89f091419a544d8c66252aa24d4491279512e122891ea89318c431a94452232251aa23c59b2435511631a8637128e24dc0f6891f127609141a989430c0217ec29493990d55510e4a0852322f951062948942a87f057411d832ca87b0e4c1c3543b8c420be2a1cc39f0af60bcc25f543785e612e2a1ac1ed04ed50ce2478512a86312c417b542f84fe09ec0f1824f006d50b6522835d146950ae31d868ca09314b482447db8fb61d4c1885429806200ac0a19190a84f0b4c0ed5425a2ba173aa11c1492843048408f862ea83f0ffc992541d8752506e3c286f0a83303b405a86e50ed611041d4540fa81e1b32a0bc10d025d505621285cea8270f2c1ba812d27d2) (ReplayFast.packedGroup 6 0x3bb409095c51f0e056cade82f5021600ac012801d2b8e542481280e7011245241f790272052504c078840b2b3104866498c9502aa054c815901d0242572e27395acab8b00c4ae255c7864a3bb47c3815b2b7a3a8417a810b004a324c64a95c72392409c073804f2a115716027804d204e56e47fc55bd864a3bb46498c950792571481395c7204a0f54815857182be4eea192cc93192a0c9481383e52b8e40942b883d507a640ac9bfd0291f0e45860b481052ae915c664a8c93064a409cae3902507ca3a8401891610ac215c40f7937f203a572c2b083e5029a012c01d82f5021600ac6498c952b7a0e443b787710ec21bfc36b86fd282e573c13580c1284a130c18c813cab9f36c413d80f101d2092c81493cd1c8956f6015840b018236c420695bcab970534025803b05ea0094073806b0ec20e44ae68f86a6ff4dfcae555cd80fa55440828db1081a40a2ae5c01d2b9515c68b085711d420c94813814d009600ec17a801d05a20b34a0b82fb0df257348e35161864a409c1f28ea1029a012c09b803b05ea042c01881f305a20b34a0b86f30df21bfc8e395cf22c216349328138ab9f0074ae6c0e72b9756ec8a44a798056009400e803114f1571e1f2802b004a00740188573235a07cc1668649276618ba192cea1029a012c01d82f5021600ac012801d006200ccae283252056571c81283eb0ae6557c8d681f305a2192409784bb28ee1be42138db1238e57260789028ab8f0534085803106ea56dca0b82d103e615841c7953b0edd56de08586f32a771bfcaa04325ab8a3a8401883f1064a4094adb95c72a7607caae3c56106ea0534025803b05ea01ac3b0838eab8b0f3c1e5902b064a4092adbc025003a56daaded0290bd240caadbc0e7011256c60b48f86aa8704f4a0083acaa770b341f88c950c920becad694790b5d0c96018857303e60b34192915ea7a30b4409753c7829a012c17a802b07de0fac8149025281a550c6d842f58062084c034953b1dda56dc80e821f044e3f8481893c707ca0fc41f590272056409417a8ea12b620b4418b81f30ac24f4217ad5b7203a089c818821f1fc208647fc82130062324c64a82f4a78f56dc80e82272062087c7f082191ff2084c0188c93192a4f1c17ad5bd05e953668908138a7a30dd49e894d9071d570e0b49550a78f56dc9e382cd22bd4f1e012801d006200ac8d695b7203a089c818821f1fc208647fc821303e64ee42b984bd041a56dc80e821f1fc2089c8188573204a158410c8ff900d215f42c6902706ea0e3c3b7877b075a130c9f38f86864b0fac64a816b2b5a12a419293c705fe51e4ae0c5730b5d56c61ba806900ca56c4a0b85610df21dd41c755bf8afa0832adec58b041956c6267806900ca505c37986f90dfa1dec3ba87af2b621432addc1671f0d56e62c6820cab6f084cadad2ef1f0d56ce1048ff8ab6301a4109837507520eb41c5857d08d616bc1f79028ab2305fcac855af87ca0f0aad6c16b2b570fc428955a98aea07caad3c17f1b62569607e959d885a0302a9dd53b2b39568e012801d07ce47e2ad0c40b2b3f03f4060553b844e40c4109803104323fe4106821f1fc2324c64a858b28421924a9d559da03a0574109832cab3703f489f5599818236c2090c12100625084ab793b8ab2f08347fc55958852120aac9c0f1081a02d2ac8c08f0169563e33185390d7d56361e683a8ab1708ec0445589881a54b681684a32049546e0a6952d2a35561e074840d08864e9aac2c08d01d2033aac1c3e3077d560608e8148aaff025c07a80c0aafb13441d4557b846a4522abcc115276955de1f68512a7b7013c9ed5575803a0094044557383920b3aab8c01b00460222ab7c2ef05be18baab6c07d010250caab5d381249555a61bf83a0aacf013c1ba929eaacb08ec2d75563824a05f2ab0c09b013a173aaafc5730741525e14580cc845308a4a4b555d8882033aaadc2850199542601d9508aab300ec0aa83d92a11555e1ba85810755555607a913eaaa7123c2805551808203f4044554f889e173aaa6c3cb06ea0ea41c587710ef9552e1a887eaaa930d8c10446a986a6091435455478a7245f29ebc33f27ad551622c85ce852b0a542e75543879202043b793ff08160302aa0c4cf027554fe08782d3025554f61f2858d24bd54ee2b88300aa730704395871f03b60ac40fe5537809a0f442c086d92a6b1cac1005347807a054402583dd268d54ce34c86c2aa6300bc072552f842a07040ef552da69604b2002c77f238e00141d4552b81420a54072552987be117495842f185e20cba89ac1072269549e01f83d5238d549604880ccaa4709dc13e80ff018154862678c22aa3f027c8c755178b8e547aa87d50f195553f6a7e951705f5547e13e938f04f554760a6951b821a04e2a7fd4ff19f60f4c68a5509a38e540637c812ca2b7023c05947fdaa0218543fe915b0d4254242e3862b094e0bec9c7827d01fe492c624538f8ab2157c9c75519810a4fbaa83c51f0741456e3fe86150d425404a8c951b0b8e18ac2ac855f22b609f4258823105f607ca8adc7fd0c2a1a84a8095192a3603fc216915b010a541aa8dc5c70c5615642af861504f609dc21684b122b60bec04381f2aa3318543fe86290b8e12f46249517aa1a05848b8827aaa2b040ca89c161037954460cc82acaa1f2fdc1698c6eaa13)))) (q (q (ReplayFast.packedGroup 6 0x44fa7fcc0bb049e02a2776c10d2a3532561e98375087e55f23c4c14d277d1dd6a3c81348e4710a4061456f824a4f0224cc08d093102b67c380ad0953020c988449981d202d2244c26b0b9d0fe61ba958c86f707040fe42f5a7aa0302056c0ad1f0d0bbe261851282430f8c044411b81225572056c0ad023604640128033192632540b0812120520bbcaba95511b620bd41ed83d307b20f3481890252056409c254940b0c5d0bd608b8f39022a3bb407b8e45011e00e4073804b05ea0dec813955d0dda40b436d8151094e40aa1bdc1171e720454776803900960bd4085803306f640ac0a886cd0dd21bfc9c6813b0872130c1df437b894e40b2177c0812a2602b2090c0ad02c20454776810b004a0074018837b020a568c8158089204a05441e483ef07c240c481384cf06ea5504382877f05de0eb2056c0ad2062048481586712b6a4072192c78500d50bbe2be85812b2d096e21480c0824304847c341438202540a090c143015a40c4750803b05ea0dec814825b204e0484817818f03323ce472280ed012211049ed86ed019d048612d902702423bb4056903106f640a41ed816902863a84268843f05de0fa4812837507521e1438487e885df10fc268804b05ea009400e9551011236c407380f7281a000472286e92ab9096e0908eed009602b4818837b20520f6c0b4814305ea009400e83e32aa202246d880e701ee503472286e9011a096c8178443019d096e1f18169239d04860b48121064a409a090c0ad20620dec81481431d42047479c803b05ea04840c88e4501da4f6c376938c82873a840a58067029a05547c38eed2056047479c81431b6205fc04782ef204a0c94813837504b640a41bdc3ed22c10c961f193ba85df047c6498c9507d21264273851284b71034ac986e50ee60e2a0a1cea1029a3bb408f8153203a05548158f8700ce052c056903100560094018955107c60fa41f69027204a40a41ba81212b42050c3be8771071a15842b28fe103e607c4177826b29f9050e1ba9557075656fc7fc4121887e110481781ab1c8902b67508025024202b40aa8142815b048401280ad028740ac1928f86815b0484ae280ad1d420bd4085801d025a1bcc37c87230eea050c12d840b207640941ea93ff07220e2c8138561002e0f948a4889f0b5e3fe42be82011f0e056c0b3926484b73a8405695c5024253840a1c2f50216039c08095592051048675080ad2b8a36c409083f9205605543c4810b025a1be430882f5006612240a1825b2a125564a9383cf20524094813856f077e11dc1d0425baaea40ac0aa80f101d23e1c8148e4502b6096c1bd90268f130bd408583c907de5724a844143898636c4056810b1d4204841fc902b02aa04b437986ff0c2e1844244957502863bb409e84fd006256e4add92648913042c0aa812d0df2571417a803301ce5564a939029204a15bc24083a087f3571417a810b004a00741f884a9204a0fe4776814d2b620224073937f2a110fe61f895c505ea042c012801d02be022407383f92a120f2c9dd902687f3047479c808f003a0fc4012815f0112019c0a98f87203a4584ae680f72b5a40a472284c309ca409c1ba941882433a846498c95024205340aa81531dda40ac80e95cb284104866d880ad1d42042c012801d006604b409080e701e203a47c390291c8a0fbc8b080892056056c1bd902708a64f1c12d437bab6e3bb212dc025003a00cc22983bf033250a2090cdb1015a042c750812d0df21b9c37986ff2b8a04847f0803b05ea00ac012801d006200cc6488c93192a54241e4953b2a5a55641ea83cf2052409c8d693cf284218bc77681231e7256e40478ff90166070412d86c907f210443c4837b091204ea9e7cc93192a18842c483c30782527421c84531dda391404693ceaa5b3a8405695c502160bd4a84902b2a5a0f249bfc3d326fd54eeae2810b05ea54241e4812d0df21b9c0198c93192a02d4047808d1e72391408e812502463bb4317953b2056502c81383cd26fd54ee08582f52a120f2409680332ab256dc814902708a64f1e2c483c0a07710b4816432587e2570a056cf871d420c949e38eed029a04847f0803b05ea324c64a903b1e720494091953b1b6240b4056957501ce041481495992056144c2529589094618bc81284e307a6559c8135599820a40a4073814d009600ec17a810b07b2471c37c812f05a20b4ca3f901c815b3a840908325278e3bb4a9d8db1205a05340258fe100760bd4085803102d2059c815901d05ee0b4c09786f90e3a02b49b18ff92b6e56e481340ad85ea02b405891c72a4e0f648129029084e1424550553b829a3f8417a810b00560094018955101fa44fc0b3914104ae407412582d3025e1be438e93632b6540ee9e38eed029a0bd4015802502fe36c4816955101fa44fc060842b2b4e05a40b38257081640a4812901d20760b4ca0b86f90e3a1dd40ed801707154f1e012811d1e7205fc7c38db102b65542192c08107920f941f783f107d6409c814902b204a05549e38eed064a3e1a9e3c3f1205605541f290270792042ca9d93c6864b00ec17a802b023a3ce40bf8db103220304722840b2b8d0486750803b05ea00ac01283251dda047479c95bd1f0e056c090959902fe36c4816955101fa0644060842b2b4e0f94722840b2052409481395c781da559aacccea1064a) (q (ReplayFast.packedGroup 6 0x1afab59d6b32cbd594e0529652ad771d243b156b9a6de4fd2b5bd07f29195ad6a0a827aa1ef0c7456147158f761c5487b56b3a5c24c7ab58c25f0e6b1cd43dd46e1a63e1fdc32986e0ad5f1a0c1628653257e4c7ab56c7fd26495aae2348464ad47198cb5156a98c7e15eab53c53f2bc95a963ff8672ad4714f4b4e56a1808e01142bd569f8cc613daa72c31f29c95a761b186bea63f194c98f569b80da00dab4ccd851f4610347cf56978ce23eaab4ac1c504f15a4e193905ead23154c2ef83fd0f794cb62a9932cad1f17d488fd11f0aed4ff610e93fcad1b1b2437c4805869e20123a3c74710294bd61aa92f4ad171694721568984e20bdab43d55508c15a1612082b104bd5a0eab080c4ad030c74aef83690b360abc2fa45b38cfa0d3c162865f0b65182e2df860b0669132e26587eeacff15941c6567d95ea0d54539567b82fe3632b3cd1db250159de1748344aceb179c3de5673862a0b5ab38c05500ae1662b37c5cd04f11ca60fe87290e0959b618e836a900b194c402566b810e082ab34c80f0d1d10561fd8414accf04dc18752d9a5b21fe29a6c3671f5d27de9a6813893db27bc4fb933513d9592e2a9964aa45700cc01a922aaccb05cc19cc351048e0ce2b31d193085d59863278582acbf0d3c97f565d863a0d3cb2dd3e3244d59660588ddeacaf4dbc06047dd8bbe1f72b2ac51b0b820ce2b29c56f02f959460b98af4ac9f166caef564d86c65792b25c65b0fdd47660fc91d906d158061659600ac9319842c956478d061ed43dd87ef23be16fc19e5601849a5802b22c251040e0742b21c045008209fa99ec1f90b25191e323933cac830ffc21953218c8e4c82998c653266158fe332859284bf02c42ed825eac7b020c03e82bcac77176c3de5639846e0af2b1bc37f081158d61fe851cac330c74b0c4ea39d463cec0bf8dbaac67108c2e756318aa619740fd95bc85b3074c16c562f87f6146ab16d561018158ae3a487f6ac5303fc06356278b36074c2bb56259d523d0c0bf8dceac4729f41aa8b08a0ff015c1dd8036a0e704048124ef5a0fe3bd42689072ac43029c04c8432ac3f0c7c18e8a8eac3b09ecabf9326ac37014c02881b8ac330c7c5465617865a0bf2b0ac57b1e6607bab09c7d90b0d58461ff92732aaa10ca950c3fb0b861ef48ef87b70ff548ce91984870a664a8440d560f81320312a1dc61128754b4e12692d2ac1b036c232560b8cb243f489991890b76475ab04c5d10c7215aaaefc6532bbd581e0228079008601dc19682f6ac0b4e2417c5603806e015caf04383806a0e0caf0560183c60742affc7d32bfb184434e54ef8d0653baafdc741245957e618a834f20a957de123924123b6475a8eec1fb23ba57d62ce8584abe71a34404913306a619648eb85bb2bd5576640485bb2bb157c61f283beabdf00b41269522abdb1cd440a55eba56e4622a15d42b23b61faaac9c3190ca619d2895c55b263519fe29d912a865319fc1944003879e000aa9cc21f2a71559e1e59566aa6f086ca9b53098c9a4c22a24c52728911cb61e8872ca4d7015c935480787f6201a8bdc65922f5556e1ec95929c7b0244aad4b279c7a2c9a9d7c0e9275d50e63239438a80f08eca0355e3858a578a002c151000947e602991f8aa7f054ca9f411b81da046aaabc3d72aad55060a8954085e3058c17853a781d24e9a9ffc3cf27fd57a60a89416a84f087ca1352938c9e4a4aaf3c6612b8d57060af95c0a42b08d490a5597846a565a9dcc23527713fe62018ff894f304c453c555f87d6557aadcc22f2b714d8e10a93628fe7177c3f9540b87e2502a068c0e901a14d8611893609f1303b47c4538781e64e1a3f4c14d0fd11f9633187e48f93010c3e454e9a9d21ceaaaac0972aa954ae07c952a8657012419554f581ea53d2af2c6610d7d4b9632392e4a5630f7c958526187c249828b9c3df22e5458e0229162a8bf038c156517b86ba517c8bd55e3848a0d7419a55e18cc25232194c55306524692a70c2cd29c1577e18e8674a45b18dc91655dd86a244dcaa55329856a4ca2aedd1df102a1a3aaecd13306690e6e2d5839aabaf05cc28c55d58d824cbe19f932eaba7121428a55d18a6a1462ae7c5b50a3157361a9817328be0ce2ae5c5b10b6e4e6aae4c42b0bed571e29e86bea3db08dc8f655c5846207baae0c4e7029156f63f6874b061556ee1ec80f30d9956de08080c6a8230f5c2b280c1227e102c12b8391282256c2adac3e108a20f1290ac3eb2b81128625084b50c5d001626781110279000e02784cf242a00140018705027956ce02581510db54c5e0f7931703e156c610d856503820772ad3c0f901ca54ac93655a38a7613e2ad0c22f0b1616baaccc44301a5565e2b981f2ab27150c2218470ab1b03fc8125589a21211c2abec5cd08cd557608281bcaa77040421593aaaa5b0414925552781f60392391c1010e4544d611c9134814b029c05285ceaa3719142bb5503814e102212dc10104b553f68cf820ca9c30b2c01b54d9806a07c29dbc1c5276d50a622a941981f6120a208c5d707f610428fcc15b23f14f3e33186baa78f0d8c35d53c1863e490494c9292a77f0b2c16691a8a7770fdc208539f87c20f029bfd38d02225362988c6e90dfe033c0068138a4cb02049cf51618a7a2d9281dc1e503a140c640887d10ad9409e07e90258132) (ReplayFast.packedGroup 6 0x216e23b85f090b3121c29891248f9f58243e7924090af05cc0c147ef82e6149c8e042d7a2320e7ca1b41c3adde194c1a7831d03861b0c16b864906d61d9c3b2877922261b3c913923723ae16dc3488a2b14fa2e7c15a8b9d0be618d4b2742d7864e5b72124c51f28c6475490d9119073e50e42f481e70926598a0e1c1c304925bbc18e834f2e4a0dac3b29113244e286a124d6ef063a0d3cb2d893483870c74b778653038618dc31a8249069e0b141b58765222648dc97f82d7155d09264b189bb067e39da0e1c31d069e4f8c0e19725063a0d3cb7782c50ca648dc53982490ca60b14b77834f063a070cb92923705ae0c9c8eb823f056a5d8415381971f36182e7c986991f2d0b5e9eb833f0a3e29ccba9824983f20dacb5d830a83875bbc12481c3135d092618e834f27c5070eb7787ef12c60c9c4db885b10ae0c741a7923723ae253411f82b5038607e4bae82a72ec2267c0d7852720c25e9c34c90888387475c124965f02ee05d41a7860b063a0b143418653061656f43a5848b0e86070c36482d70a1654023f7d6ef136e0c741a782c50d06194c9eb833f0a3e39dc4d789911376216418581f92ea61fbcbca894c8fdf154418e86530ef21fbcaef9293090e166c4df963f1351216642c885d063a1d2c3a88753232a1b444019275252626a44df9783133e149c894575384960ad4ba9827a973f446c72181ed25ca16945cf931514fa092c15a85f704f255fc12d82a7005a53f2bdac197054d5ece319831d069e4cac3b2836aae4b0c741a793e325fd447eb9285a5223d5ec625c849107415ace2cd9592acf359e4913568d87f61ef20e1c31d069e0b1432981c28e93141c98f41c3a63e5acc3fc87f722261d0c3a491d705ae4884186809303865a32bd7c4870b655eb6319931f0ff24cae88986cf2656475a94cd29924814f1610a93c4ae3f18acb8f47dd8d021f72b3fc3d72cfd556e076955aab3303b4acc4e3d81d638f2a38c52928e14cce2ea9332abff1b04aff57aba29202240288464a81f0134a0757a98b4a486abd3d0692106066c7cb54ef8aa6177ca775315858a4c5491b517f848e45fc91b57a58c224532bd1c59b25795e861f68482a897091ca25579f8cc21642bced55510325b222dfc7b50f761fbc8ef85bf06755e6e23b845eaf3308d417b46438c861a6abcbc1cb04215e563ac9236af270a5cb6f52bd8cc24b342c8852325795e468ca87e2af1f16942bc578d80fa120abc5c0e308cd5e2623593baaf0f1f042a256b58d0a1ff49eb82b504960cfcb5a53a3821a4e8abc2c24706695d5e3329756ac5758ac1855435854e0d9273bc6410d3a43ec0f68e4325ca39dc2f5936f286a09fc127959caf071a143329479266a0ef42cc82cb277e16a4b568208af03166cb1f577f849a0822bbec37d074154460cd9510aef717fc8a157798a5a4b12bbbc52f225151962359464a63314a498c5775a23626c2a76c15129d90c46026804b06215da632484b709760e64bb45395aac24e52acbc1c52b2d5dce2a885d30d06179412387bcaee314eca3355938c6e564aaf7c1e32bdd39de73b943183da50c497256ad8d0a5ab2bb7c365036d5db61f484beaed7114cad1576982660222bb3c389097d5d9631a85d30ad55d8e18e830caec3092c15a82a4ad1b5a343c452e7a5ce04babafc52922854f160e093c503bd4bfe0b992feaebb038c153533787f6176c99b575b82e658babacd63b0eb5443e297910eaeaf0ef4280575584960a9a968d2d10eb95d4eabf82a6aea3098c2e743b58b4e19941da8590ae9f572caf5574d8cca16942c8574b87de52baba4c69306695d1e0fc830aa67b198499e5745849a565aba1c74505a94c1e2a8930724815d061db8386ae7f014c02881b0ae7b1e1400c573b8c221f4a98ac1fb0eb21d3418540d980fe036494746af901e20243f791b726290cf6357833cae730aac117928eae6f05740a4573587de120ab99c3a715b55cc689e82a4ae5f092ca1a563b8d0609141fb963aae5b08bc107572b814a05f2b94c0992b3d4e6e1af85e5048e4e6ab93c0e3237a173415457258b4a17cab3ac3fd2ce95c8e07181b8ae430e541c35457a1fa44cca2b4817848a176440b51e7a3ce1a3ab8fc6150ab2458c17c571d8d32416ab8dd5b72c5217dab8cc6630c5d5c5e89080ceae2b37fc34c8e04ae270b8c317530f84820ac49875711a1fe4692b87c5d92be54bd68d892f4ae1b0ac4a20570b861a5c2609b84faae0f0d5c1ac8a3cae0b0d64b7657038bba0ca2b36c3572cd95c0631086be8fbf154c2f081fb0fbd5bfe2d29334adfb038c15556fb846e4bbab7cc0fd27e9587612582b52c395bde836869920d15bd61ac96f38bca462441186d3224d5bc623b85f4addf0c741a9960b27c15bb62f29188ad0f11dcb4396ccadd706e40da809f01c91faeaed87eaadd317941ac935123115b9e29a8b1eadcb1764af556e3811a03a405b449589f613e424a83c0adc353d40d94a7786a229dab6fc22b05791f762a983fd0fb95b761a29064adb7145429192ccadb3166c2c98b98adaf05cc26056d58b36164ab69d1b106d5584623b9610ada3091caed91d6ad9f16942fa56cd88ee5902b65c53f237f11dc8df51618a7e4582b64c4772d8f0ffc21856c5a5324c7ab61c1b10d6a06ca4fbc10d029a27dab60d27b02755afe1b196bd8a7e))) (q (ReplayFast.packedGroup 6 0x18a431586230c2a064c0c69268af93156c2ae97c8b01b15642af826f301708c40f858098c521854c03c3e9097560166398d090aca33c2a8fc11d2a3d600e2ce8d2eb0030fbcb5d57ff937616744df51f187da47c2b74c6332dd15e1e7b98f8d04b2363239bcf791b2209647c847318e621cdaa2dd45b0fed4dae24791aea1cf121c9b550d79cda111486b50dfa1ce437c2208e74a39b149c23591cd2f0d5ff68e88806a39b465436791430bfe49527b1c05700a20ffc8e64ecd9bfa3d8c0bf8ecc9537178c54d530b80de01cc28947478cc259c216dd30b0e8e0b6aabdc0452af55fee1f193b509ca00cc1df428f84820a3abfcc65906ae4882bfbc05300ae1402bfac59d26f15fce18f836aa4ff49fc067571dae3a41e2bf8c2e128f1048602b81208fab07ec8c087d5222648dabf7c3ff08520df423052d181624b4497157eba7024fd2b3ac68128921824b3a47db8fb6161a146c5e105195d261af92a18bca1d52194c5dd048a176c19446a5afd6466c0b983fb25425d6c28c86a52e914a8612286812eb6176c30492a0ac6b121cb1a57ed8b4a461ab25c3e10785460632d918097e3197498a47dd8ab619941de97570c5e1664a108bf08d27101c06f84668667121c341964b06661f7220cc6930675104e20c85b508255aee2ad85590b5d57ceb5d8808a73318e4af947558eaa5fb43009398afdb46242fd8754afd71764122875d102605cc346860106752e068cd88210f76477c1a98b80a43f16642c983812be10a361ad923703f6487c14657e9846a07c2bf3d561017d1c561fd8714afcb08b49c457e38c920bfc17d823325dd1f7e12082b10fbd1c5638a8518afc309645d657df8d824fb28c0c5df230157461fe95d0afbb190434e574f813200da96ed2dd0a315d2630685ff0b7616c4ba455d98c1a18142ff83532b965d3caec868cafb706d404f81b8afb31924022804305f95f5e23c94d296ff2db45bf56178c9201e4022804300ee585a959c5a52566164abead1db2f095f4e1d18b94af370ffcbcd57d18c9e194c58257cf809a1eb2be6c60d0a395f2e32883a70bbe1e72879c65121e55f261f283c08b0717842c157c7838e09529b2c5d126c951ae327946aaf8b1b0c2fb57c3813602fcae457c18be217cc08384828a9b11a42a65071863a41c2b6fc0f905325b7abdfc3a32f3d2b6656c96ef16391e762ce879ca30707e48c1536786ae4d9caef57bd8a5e2c72b5dd0fd23554b068db92c0a25f44bcb5d57bb876e117abdcc5e30bca291abdbd6ef12e95e9e1ab87c6af2b46944034b818d5a1aac2dd8b8088b3173422c82acaf07091cb3a508da11a3fb2bbbc78b0e215d0e2e89176ae4b14fc35c570b8772523297ad2f525014b3e99a85e9259d460e15791829cdf4b8c1588e6ead77178c29a86a6ad57117cac5c3e307852d1e283880a967b14249734b3587de562a596c31f0c6e19d2403c28716791ec62ed80b1100d1e7e2a283a32d550a1e1438b2d0a0e1e7c59a85250f612c562839100958f46dc42c479fad7643f458a8ac7050e2cb4320851f28862d1c29686570d4e1e7c59a56bb850e2cb42838ac7162a147c32096bb28862d1ab5dc287165a14b45a2c7bf0a8d2b1e5a28ac70c662cf41438b2d0a0e4c7c3fc86cf0d1a18cc59e8287165a141c98f87f9232a16d43f18b34acdb121c2989176acc714c4904547b8bc648ca143c28716792a6e32686a6850f2a6c5a28415050e2d1a20ac53d28f50a1e20a852f050e1934b3686a696432084368977695372a6c5a38287082a14bc32696dd0d4d2a6e20a853d0cc61afc319834d158e2cd446bc52711a7123c3478653063a203c404874d0ef246dc98f91250a061834b854415ad762d142478ac7164214ec46988d72e4a2d1c34386632b1e0d34329831d0c66598c59a93451022203c3c5874d0ef219dc28184fb2e8604dc0a381a908d211dc1868b15057e0b042eb8415153602ac9339338ae872b1c5909725168e198c29d831d0ca6563c1a68b3d0d0e5aec5a2848f09f604dc0c981a929e649cc58a9105101e1d3418682bf05824ce454d5725958e1964b5d8b45050e0d5c8c496dd90361b3c9a256bb958e2c8429d828728f62d1c32c8357231259b641186d32cda2b1aa2dd0fd2e09294632c945a91a30ec423242878b62234452885e50bce2d1c590853d0cc6563c8a68ac7069a2d143298633063a1a3440788150e9a1de4369931f0a06123c27d8137061e0a1c1b756638c66068c0cf9273162a44144078779263e140c8dd48d58a52146489787c691a35a8c5a385e3164214ec0719273162a5a8c5a38ac70cb20d5c59a84c3167a14a4355881b232a450c2ff860d091a4cfc41186d310421b4440e87790e9a193446a88d1158e0c7498495df06160c342858509043604ec38291c70a9203cc1b7479f8bba178c59085e514a214a43cf92d716291e7e2dc83ff08ee598c1d18b952f221e7ab31c0e308c1596e11581cb052208223d6c2150f594fde381872727ed593e04680ccab7b09ccac6550184de08a2a1cc3e9008e014407c91eca6b718dc3a2877926b6589cac9543782c24542973c155021e4b9a9f1c6f9025d470627184649cef1b0c2f94b9fada649025cec1c3130d29f61ff8477085d28ae03e81348e1b150c82d460f8d0249d4243860e82f31b243868178929b445c0ec9743101d) (q (ReplayFast.packedGroup 6 0x130c2ad855d099a134467a958b19e132ce026821b0dad2a3e5f18a8f2c9e4f0c0954ca598fe33ec338948519e9328e2ce8cfa993f0f24c2783d1191b605c67842fb8c561854c0682fb271d31fe2f58cfc98f703ac1b38c4d17c631de0cb8ce0982709d4aaa4b43812e02fa547c0ab151e2d0c0c68c4c97df49ac6784b43821630b4087811117f63054021805324cd07f610c830703f92a3e2e38a8f16130ab467682a8951f2f8c67088bf011a03a454786ed0e4e004c2ad855f042232045848c15022204341848c2d17f607f410c8215195e1f246384b0997c6338445f810b0156014c5848c2d24ce043c0218bfa9613338430e81a10d7e06041a98b0786ae28ca55cc8bf0ab615741e08cf1088a28dc1ae8a46917f156c2af8281051622fa547c55b0abe0334a4b8281117f0844640480d8c7a18ec51245638b8e014402a82ac830306042b188bf101a39dc1a78a9f062a0d1465548bf8ac606041aa88bf307e060245fc181069a171c2ad88bf227a0a9415a982e917f39dc4068181069a171c54782b5054a2adcc0a88be951f39dc315861505f20d1c406c80d0ac60604547830306ce32346768ca4951f203473b8cbc901b1ff42b18181069a39dc31585590ab620345478ab92fb2201c5a189fb06aa29545838b09301a32ca584c5c70ab62c2467685eb28be32e463d917329612c262e38cc305512c1e18e85629573203454f855f0ffa15640fa880d0ac639dc2ac8b43309227ea547c56303020d3473b85590abe2d0c4fd835514aa2a3c0fa9849153d2a3e2e3862b0c2a5c7c17c982f054920360c0834f0ac72a3c406856314860ad44f4982f068e15645818e770c56185455c4a8f901a2c1c2f58615101a1ff4c1789e90ab22c0c73b862b18ee31940ec8a8f2a2a0bf2583c8c329c634ba461c55b160e15642ce8b02901b156c58385591606060473b880d0b3a22fe65c8367194520360c0834d0b8e2adc1528a430ac74fec0c0c8bf0ffa15642af81810c2a1a6c40697e90ac6304c63289e90bee604c215934e917f39dc2b18181182631942ad8b07117e230c2ac8b03161217cc2e886390b362adc6778cbd191a490465282231022203c3e887792c1215a43278323063e19cca9c83d50db203ac0cb8bee982706044069831010a60aa406c1810ac6156c583855930062c0a0c0ccb70bd631fc2ac85631606304c5848cb70b36490440887d12c12074c40987130b8e09e40558977101a04a45659651030120362b185591606304c5848cb70b36490440a86d31cee18ac30a880d2c3e0daa63fcc13068e31fa609ccb70ffa17ac2b189e918fe1a6464f82b11826290a63fccb70ac615645818e770c56157c30a8c7f16121ff44f497e915730be455c4c7f8b36156458187cf03a617ac63f4cb78ab6158c5838559160616742b18cb729c62c2265bc6890d8531fe2ac8b031cee171c315861504ee0be44f48ab9a43a2a3a2b1d84d0ac62ae465b8c7e99db156c2af822b041932de15a834698ff2ae42e3984d196e31fc67682a7032e1b0c6324ced8ab6157c1068ab700fe020c0de8c6299875554c0d4cb795726052659c5c724ba18a4315855b0abe157489e82f3054e0a9406e81a903464dc2656c0430abe157404f8117006d31fe2e382a5156e33b2609c2af0b8e15642af97e9156e0a941539555032e5f8255cc31d0ac639dc2ac8cad18262ae465c85f30be26034a6194b103862d0a55ccc13156e0d9473b85c50b8e2ae45ee82a70bda60c465983e508c232c422081c31649304e34c8e77196d2ae60cb8c64956f156c2af822f0419158e73b8cab1986158c30a87fd1cee171c31583652c3e0be4b8f982f2f6a31222b1c5631826064c6244563b0a639dc65585c70c5615642ad855f0c2a0c1c63f820d227a08bc8ac82f918de33744ea8ab715722a7c2b19678b0a739dc18a8caab0a330346118581182d61361b28e77063a32b2c24c31503b231aac21d63d22e139dec218e7730920c9c2ac855d07be0e84a3195070ab645cc3fe86290c2a0bac25d94c12c212e765ce8976b09339dcc2198472a0a18a42ac855d0c2a4e0c1d0950728c66124c1e97eb27ea0bac03f93df097561262ad984cb07b61246274e77aa0a1b0c73b983d065952f62ac855d2979612661f858118c540c62e8863920624902c21d849308a610ac27c3d707ba33d2c26cb070386201ac23c55b0abe526ac21d8493086611c3615843b09254142f9980d0be2041c11b93830ab2612c0b598431229612e3148615097961269b793f51891611e34c9846a9c7538c66e58478c52185425f984585d60c9ac21cd2f19fa159463b5841a9ba318ac1fca43069e2952c1ec16718c960ee08293f4b07303fcc1bd571227d60d61f89830b06708ecc00583184725aeaa61c5ef298560be2ac855f301560b62e285590aba541c21983a0b05745c46324e77846e39dac13c5590ab608ecc135829a8ee0e82c13c3eb0b5d60965d68c4104b230f2c11c55f0aba5a6e03a969ab043193c9e057e1afc230f2105c22f041548e691c8bf2b03f01e403a82bcb03b020403f96bab037323c6358259176531a610f822318d131ee63d85811961606621483a0b02f156c2ae84e5078533466688671195560562cd8e76a45f48bc92054dda9ba30f2c09cc77194a09645e74c0598ee32f41698c04b02308bc8ce580f8c3a) (ReplayFast.packedGroup 6 0x18a42ad8c5d18ee118c62891730886313c62b84a318a653cc27b84c916c931fe2ac855d013210b497c959c94bf014c08e8a5e98ef52f462b4c4d801231dca5e8c4c98ef063c0048c770946315a63bc0c9001217142ad8c7708c214ec40c4c7b8c5215642ae861507d660a263bc55b001245cc6278c53185a15642ae8c4918ae31dc1d0840b18a211041ec8bf302aa03b401d80490ab2156c63d91f3042616ba63dcc5108820f64076804918c631442fa91f3301a088461e4c7787323194638c6990a4130b600484b1185a31342588d20989b063c62b4c2d801212c462b82fb11d3148c2e284b10192156c231917317f612ac31485230c3a156c8b984f7022e011c2ac855f0aba345c68284c916d223a48c796210742021c1f58d23182b16041068c8897f7110c2228d0081674e940594befa8ea05ea5f1c61d0c52014c02b84fc977b044409d4ab9861221e2461c0512625167e0b29576801300245fd859f19fa17144618cf70a4210c40048bfb2a1a3132547c115231d230e67b8699199122fe21595b68e3b1ff4290459f989a0bee0b0955c85df0144656419d8ab61574b25412b941202c45a6400980123132005c2892a4900260958c9705de32bc0ce8009177a03f40958c9705de32bc0a9855b0abe06340c98197033630b460a8be319f2043c65b813b0e0a06f43778083041a38f46404009801600240bf8c2d189a0634177812b192e32bc0cec36719c104ae17788bf195d002e1778caf0252088c10f8c9705f631c2004c00b05de32bc0a98009182a04342cf8bbd0e3a04ac677819c8e3b0bbc65785590abe0b441698c71199209d40fa459f80123054086800b19e60bbc6578153025203c40ce812b05a20b4c63882fb299617d20cec10d009633cc1778caf02a600ec2ad855d0de61be437f91c7079253fc1e68cf10786130c09e8307156e3202004c00b19e60bbc6578153025200ec315855b0c2a014c2cf871d0df2230c0048be300921b5c38c819d18e20bf4169953f025630b4085801303b6077c52f8bbd04b2325c4af8c7f1945297e2af855d00825d3a0cec00b19e6230c01d859f05de32bc0a9800917c6012436b86e30e3a1be402981290ab2157c2ae804505f60674168812b021600340878037185a02645de80b304ae5fa42fa419d85de04a417d8c97009232bc0a9803b0ab2157c18081f51902095ca5f4009801633cc461871d0df2167c02982ef195e054c01d85590abe067464b800918e20114a8f8c2d021e04ac1688301299607d46648c8119f6095c13a8cb3177a1b8c54740098e3a1be40ce8c97001633cc461859f00a60bbc657815300760b4ca9f812b185a0024009951f0dae010438c8bbd04b2076a0cec2ef195e04a417d8c712a7e067461648c385de32bc0798c97117f3294626471d801633bc38e482f84560a648ce471d8076002c679859f05de32bc0a991c7009a32041778caf0ab21c741808c7105a620ba38ec1290c56156c30a913d05f9167e1e483d9079a323467a400b85de32bc0a98129007618ac30a8a5f117e30b4087800b05a20bf409582fb0df2325c2cf8be3009203ac8e38c4d020a06f40b4815b17dd167e17781290c56185400582fd05f6325c657836718ee31320f0c4e10a25002e62682ef195e329455c8c71117e30b408782ef195e054c461812b0df21b9c64b800b177a0964547400b801656dc2158cf68017325c55c8c71117e30b408782ef195e054c461812b0df21c7437a8a5f0ab6095c0f09363284e3204005895f0b3e2adc67d459f85de32bc0a9803b0b3e31ec36b4ab9917e30b408782ef195e054c461812b0df21b9c09485590abe0bec0fa8c9704ae2a3c5de827519912a3e04780ef0165230e45f8c2d05de32bc52f8153025200ec30e86290c56188c2ac855b0abe157430a82d318e2332402282fb03e6532c92381f5060209d464b808719f6095c6408bbd01de01348ad86e50db64f6c64f8cf129be49a245fc2ef195e15642af8c4d020a22fc16882d318e207cc04181bc917f31344618bbd15720bbc6578153197a2f8c0c68ce1117e2a3a65ec18b18992ae61778caf01de329464b4a5f844e088c67d85ed192d0bbe626983b05dd230ea9d8cf685df31349fa925d192e611c6408cbd19c2171c15282ef19de1b8c30e85c5010203f407b8bbd17c634bc04680b302fe30b40c4818f182a33e452f86bf08c60c2455c88c319f532f6c238c8124ba325c10b8cef009a32f401d818d185a064c0cb8c1517c605349828e3c9a5f15642af825704b24dec6384cef99e603cc07680f1192e2f8c5de8b43199132f61e48d2e85df611c380803b190201346778c15029a32f473b86d705de4dc467942ef99de305408682ef0e020fb41f0921d19e94dc60798c9724bb5bec62642ef99de3054380810d0c3a18ac311855b0c2a0bbc67a94a724d64876aa08cf085df33bc60a870102d60bbc3f44e77982a156c2ae83c91a5e60cc67d83d119e20f0c26187e897df0f2430e862b0c46156c30a8cf5079e529c5f74d2f8ab2156c6974cef99de33840c98c4c9a5f5594a7f4cef869a330c6778d2f14be17d2697c195189933bec1d8c4c99870574a7b4a5f99f2338430e8cfd1902171431485c70ab2156c2f495650bd633cc1f283f1192e0a94678845f09ee33d414184c9087e297a65ec2170436325c63f8cfa996f))))) (q (q (q (ReplayFast.packedGroup 6 0x1714a444a5f8abe15740288097006e23a6314862b0322062c093456387d62d920f0c61d0c52156c40c819109f5075e0048a5f03ae078400485c50ab21574474856302c212c4a8c83a12a1610ca5e7c5f116cb60c42fb45638ab610e48b98bfb183a0324023861d0c5218ac3118615032a063c4158bcf0ac601bc934482b8c3a18a431586230c2a01b407e92688ac718ac2ad843922e62fec60e818f03362d94314861d032a13f406480470c4618545e7926900e601c4427883f0ac621144158839074e0d6c6714bcf8c5218545b28c8109752f1e68a84411a112d9625185c50ab215741f483a127ba10ca4cdc94f2dde25424ccc83f2dde20e2474c00905f652f40828c9e8b4305349d14537887214bc29b4499977e11145e541e18ab610e48b980470c3a18a42ac855d189e11042228c5118ba0f9ca5e8bff07422eb4205803901d2126437286f703c212ac62983cf11d2302427e84cf2b66269410985a12d76318a474c0c900a604540d0926683c318a430a8bf309761e24604815f03c1075e52f81d711d124fe2168c5691d300242ac855d11d20f9c5ff83a1081624fc9d38bbe927f15642ae83e70742156c23b917291d3032400488e90b8a03242308559001226641f5855b0b5e03242e38239045e326464182a7050a24fa4ccc0c90b8a15642ad88e908c2266468448e98b8a156c61b41d794be032400485c50ab2156c1d181d711d22d945e384611a2a26664cd859d13312f1e2ac855d07ce0e8420593a717fe52f45e34b658ab215741f583a108160e8c06485c5274e2f3c2308bc1085a0e644219551047208bc5b28c9b050a32125e7cbff0bd22f3a5b2c5590aba0fac1d085c50b8e11845e0842d10860e6449f8b652aa123a62ac855d18a20f9c5ff83a1175a102c9d341d78746297c06485c508d211840eb800918ae0e8c2ac855d133223a42cd83eb2a0e30844ce48e98ab6266cc1e8ced0be9075e00481d701fa32041cc81bc8ad310b4a8c83a083af002452f85c507460324234846103ae15a4251818f0c3a18a427b8189182e264a2b4c5c508662fdc474818f1a41075e2e283a3019211a423080091086011c9338c0703ae10cc5fb41d780120e8c2e280c908d21184421804724ce301c30e86290c2a18ac31192690ad2042c07680490946075c0ca84f71a3226544c985330302603c35f41d78012128c0ca89290ab226641d1861d0c52157c27b89930992300caac821303ae07c463a4c078746187431484ab022a13f44c984b11a2e133c60f45698b8a11842ac89990ffa267431c85d10ab6266c34688110fa216742b44bf78c5215642ae8615300e0e825b2c22f054d297e0048a5f16ca2fdc62b8bff0ab2157425184b1085a31ec1d080811892031c13985f497ef2eb491c8b718962315a5b2ca5f00122dc462684b1001203246268c0716ca17142e380a9008e1874314862b0c4618545fb812724d2608c60ac06f03792fde064804700a6056c5fb8c4d182a1714a5e8c0708c2128c30e85590aba603c0ca86bf030206f404083a12a0e102c1a38257185e05fc9d78bfb180530be5e18bc11796150c29b4c15980e128c30e8629182a13da5fbcbf702fe2eda603d4bd008e1714314862b0ab6015c8b9881924ce118c25884f1024d2d960048c4d297a30c42518c350192011c30e85c50c5218ac311861508c230bc22084b116ca13f4934920d180d2d9661785c5001252f4230804700a6499c0a38009297a30c42518c3516ca065461d4b658992150c5b24c4d87324fbc2e285590aba0e842198105249618a430a84bb0b8a15642ae83a105f610ca1ccc0470c5215642ae8085010601bc03e816907320e825b8c0c9001217142ad8bff16e230de8b98819185b14ec2314b718012313452f8c7f001203f42ac855d16e210b49f283a096e303f492585c517fe03242308c2d01fa2dc40de80470c52020c0378399aed218a430a839909760584aba813496e315642ae83a1010e0fac61b861d0c522dc460ac19509f92dc668b8b7102e62c6c2678195183d2dc6691855b0abe30545b84c7f8b8a00245ff80c908c230b430e86291912323425584b109ee30dc63f840b1a0a00242ac855d07420fac68b85590ab613245b38b690b3a348a63fcca31a02340c63f91092ab5328e687811b0de21e6caad8d16991b03f46468c9fa496185431484ba991b0024640c0fd1901322607e8d21190310b438e80c698ff03b49c64c2d8ab2157463f8c2d17fe10b46874c7f8ab610e48b98441189b31342168d04989b15642ae8c2d87420214a854bff8ab215741f3981894bf032400485c50ab630b46268c81191a026412d846322e6322430e8c8d14be18a42ad80090b8a032404c825b08c645cc2808c7f17fe348468284d1183d2ffe2e280c908c618745ff8d211a1e307c3f48705031a1bbc35f8ce9163656641af8180991b00242e286290ab2157430a8c8d30120e8425d952d0865325e0c0861d0c52156c8b9850116da2d8e5b18536991b032400485c50ab652f4231917316d632265fd8c1d9a2211046834b6b8012128c2ad91730c52187427b8189182e15645b38b6916ca167400484a30c5218742ad917309ee15645b394bd0aba30741f5950716d6308631c9364983b34a468a85431a35305e6108c1d0992133460b4c1d9a06134460e4c81989a0324004861d0b8a) (ReplayFast.packedGroup 6 0x1d34308859b0cd2164c0fc95e712ca0d34910471d8c82261432289830c621744346880f0ef24c7c4b2447185a63ada00cc64912a2193418f86310c224f049208807101e1d343bc86750b36164c0fc97f912c9004e00980191812039c0de808508e1004e00c801301ce00242ac855f18461c7460c80ed01e62f4c6078097105e4d84606941118151c7600c8c090026297c215871d269d297e00c8c1e8a6f00241c486290c2a12da24cc42b0a4101660208a5e8033016400c80e700120e24314861505df492c25e40cb84e60d2a02ccb670033004c24c82ef184a044429b8c25002615642af819d17ae03ac0488c4126c217b461e8ced00322f5422881b280330024627837518c60164030803f187e60f40e080190d8e1e143929557019607fa177c01305de2d0c62842ef802603b40798bd7188206741778c02968754ec62b48c388a22f5229bc0130056050c62b449998a203b40798bd718822d0c624419d8082157c2ae88c2802712640778ba3174a2da40ce80131932303c0778c9d099e00241ba80e917b6310430e8b8905de309c0888199032e2dc429b8ca0971300241c4984a80272e945d18b69033a12640748009071215642ad85ed174e004c67696fb18122f5c6298c63187e60f46278309099e312c5c494dd034652b491c89a480272e9c24c80e901ce004c41793f517ad004e5d38ba50bda2e8c5b4819d00be018c030800917565bec6298c3f307a313c1ba84cf075a550c3c180132a692eae5d285ed17462da40ce849901d2156c6048bd330a2066460b8ae6974f2e945d185ed0bde34725b4c61d0c522da427e4ba59746126407780e901e231445f38c9b105e32146868c190c3a18a40cb8ce503320c2468884fb0d7e133455f835303012e8e24c8ba301e23144077948519352e8e073924b093203bc62088e98bde319224cc499177e2eb447494c103322e8c0768bc1033a2da61f094a691d312645df8ba7175a1874314855b0aba2e9427d8b6907c60f044748ba301d652145d848e980ae2eb430e855f0aba065c47480df01c62ee435f8037246a06025d2cbcb0c3a171431586230ab6157430a819d078e49ac5e08463237a021c1f18197233a2f0c5dc8baf099a150c1848ae296d32eb45b3c16116cb039c0de4499974e187431483a316ca2e940868b670a461404268852300120dd41d18bad0c3a2dc424c8bd9174514de35f853703012d9e5e58bad16ce06645d14b67975a039c07680eb17822ec40de85ed179a059c0b48bb30ce22f0a5b2cba716ca130c26884cf17962f0c5b38ba301da167c5e04b6580120dd45d38b65178203b45d182ef175604445b48bcb087e2dc25b4c0ed17462d9e0cc8bac96cb2eb40048375174e017c0318bdd174603ac5d885ed179a2d9c5e5818f1756044409d87050efe0eb42c08b6496cf17b45e68ba3074618742e286290ab2156c29184450a02119c5b3859d16d12f765d6800906ea0e8c5d3861d0c520bbc5d5811116e206645e5850117b314dc0c081970d7d08060e080610e561c7c10083192a5d2dc602f806316e12f562ad855d273d2dc65b8813a97a30dd41d447298e5204e25b8c7050efe0ea25b5c55b0abe084c1068c7896cb33b45d74a8f87a2471a49fd1212a391bc6378879b08e920ae22891728f5b014c547447181065aea0f0c3d908e247d428641d780e25aea04fcd1b2a423422004c009013e075c0f083990ad303dc0de456392d65bbc4be41e1813e075c2b180090c3a15642ae95192a0e1b0c0cb81990d7d075e00481d7013e07843d68be90ab215742b481d70012027c5f494bd17ce20ac5e885c50ab62e8c0bf8bd5031e2fac2318b6b22e610fc5f247ad97d252f4251882b17a2011c31485590aba1854a8c83a128ee1eb45f0893f02b6059c5e98bdd060a3bb249fc1bd020617d2415c4b117d1078604f80090ab215741f583a103c212c45b295128df70444a7641e18012075c2b1809f03c21bec1f585eb17b6609c5ee85590aba166c02386290b8e185463d84bb2a0e1eb45f082a930222f6414183031482308451f47ad83260634c07882b18291bee2518be883c3158c00483eb0ab215741d0809f008e17143d6893f03c2128c52f843283c300242b1809f0f5a24fc1f585eb0ab2166c30e85c50c52157c63d982d16e25fa40cb819103321afc27d81e10302117c60b8c97185e1bec650825918e92dc649f8c7b0bd6171c2ad921504f124fe07b805107d617ac2ac855d0742011c2e285c70abe058425891c90866555411a80970ffa09dc01b813106891eb62f485628df7282c6108a0e813f158c0eb800917ae027c2f5982718ee00240eb8bd716e2027c1f596bb188a31041118c5101e62fcc0a9803b0aba15641f583a100a2011c2e2855f045e08d461f8c3d295601343d68c53094610cc04b8037021604bc37c86fb238e54e48ab8307302e30223d6c04d188203cc5f9803b0a060f6463d8bf70f59027e63b8b7118c631441ed8bf3127e2eb407885f5013e054c0aa8c452872314a04fcbff187a20bc61f804d18c6088401e80470dae1bd404f93b11849027e4178c3f00a2157c2ae809f2a3e00dc604810b281e0c240d18c4a980718a431581272b7a312249fc93f2afd2ffe63b85f5301a31225fdc2f329952fde2ac855f04ae5fa4c12456380122fdc2b185f097ef0024a5e8d2496cb)) (q (ReplayFast.packedGroup 6 0x210643888690bca210438d85d70c9a57aa438c6390c76211a434c8410e36175c00d88750c76193444193191109210600d92348e37006c434871b10fa224c1ac88df11c6174400d887d2856231238dc041008e5b2442088df0e3617441ac801b10fd210642085b10ba2211c31d8041008e5b2403b807500f201ec46f88ef120e14bc9a886ac9083010402396c9108222543458898908318ec32692b7108121a600d8045008e5014434887d11c60d6431c85d127162312434c045008e501443485b70b621744467917b117121a602080472d92006c4348871048e21fa44bc247254121fe43f868b110521c6ba488708eab0d7c3aa487180360104023887d246a5b243aa85e310fd21ae443887b10ee18e4b874869918e1a2c465484791be2272420c01b0082011cb76918910fa178cb64887e906b0114023978e904b14a45c0975e8e370d5c45c46a5867e218a00dc01b0e3622bc43496ef1189006e03b8075008201e400d9225108e21ac19681bd116a02c418e8d828087012c93e401d8f9e4614882401b803621a445b96ef1199006e43485290d4a209400d85030a0e00745908a9a803b010c02388f111ce1904926401b8036209443485290d4a010400e886711e220d432088e1108205f405888c702e635ec34c8d7e90cf443c88e8a9a904b209435288710c6a21a43268043008e219c2cd88b1116619cc33a8503112e12f432486411761225e434848f112d22ce43485290c9a21c402180470ffe1fdc40087d125821b449998485116612f42818546916349d494890f290cf219c41288690a521a9432688c92ebe4b048cd87bf1042474447592c511612326434864d10e2121424388b111da23248e888ea9193207c40e87d10ef22322475c8eb10d123b643888690b3a23ae1a9880690cf209443488710a521a9432686ab103e207440d87d10ef24654889975f24ea121430688c90b3616744588866919318d40218047266619cc28184bd1167192432088a4916321a499a889791925bbc4594867a89e201a412c8690a521934912882523362084355923f10d120964348529244a20941fd851902e62192352c6a5244a21a4431c8632dde219241ad22510cd1a9643491990d4a231cb7788b08d4b21a429492db10e21214434918b23a218d490488972dde1a9441a489790d2201c46497710a064c24455487191be21a445c96ef119d1f3e2978a9a8e3721a435188f70d8623dc022911900ee011c03c87cf0e36244445d832d20e11c6e434864d008a446402080470c6621c448285d12d921c6c34588ec90e321a4319864d008a44644388897244a1c6c5dc88ef0a5e23ea38dc5d110d21c6c47588fb8bc64b2244bc63310d2193444b85d126321a2c1ab88b0912f21a447788970d1521c602080472d911f3e43492250082011cb6488f7008a44644388bb90f9e23b434588fc8f9f011488c88f70082011cb648871177218cc32688fb0ce6140c3e788ff0d1623ba47dc63325b11f3e0229119177218cc02180470d1a1f3c38d880f10121de487e90f31536239c433848f03b212f4324889490e3193402180471216244443888f10c6a14bc54d881f103a1f443bc93330ce643cc452850311f6192492648f780ee010c023807b0c8223da470c0770086011c03d88e091ef147c470c4b9286612fa434c8691755237e02280470c8a15ea434c8692d7e01dc021804700f62f62434cbe9120618cc5f5848f0c3e18b402288e111da239c47585070ca2149490988df223221a447797d924820c4ca3448e197d6187c47085232d3923865f489030c662fac2478045129a23d447e88f724264464470494d97d2240c4a68beb090a18b4247804717e618cc30f80450af621a25f9c6332fb20c4c347880f10121de48db912511fa23cc28386510ced2fae4a680770086011c03d84bd2d46144a4a6cbe91206184431886490c8a5a8cb4e852310d223de47a88fd11da2414243974290d35a7429196a310d223fc47788f728e6225e9128bb890d3490440986d110d24b1447348698ba201dc03d851300f24894197889710d651cc4344897808a225c44c88f303b20c7c2838fe6912f17448bb88970c1a0c7c4a64be98c8201dc021804700f65a8c1b18513097a187c3e94903804201ec48588f12d460efc47d85070ca2240c42c87b50f421de45ca83a712325e7c45d859b063a19e244dd13110b1225e44d8895112e2f9e243944897cb3a3c6c5817f1e552f8618e831f111d2f7631684be97b7184430f84be97b3184430f86630a2612f25ebc62d09792f4e90c8516979b3a44b3d8f2c9797493c7eb4bc38cc24f1a5e0c8cf0c7e23625dfc8b90c7e22ea5dcc5d10bb221b25d9c63328dd2ec645d831911492ebe04680e90166593a3cec6350f392eae46081c311b91c6e38d88fd0a5e23aa38dc5290a6a23b231fc63f2d411b9607782592b621c8438d87610dca59fc00880b6974f0f7cbbe4ba581ca00bc01680a101464594b3583c0974703ec1f084532a620f025b8c039009253aa5b3c07f010652dc89f4b438d0a0d1252fc49b095a18ba334c52912fd00663228983003219044c240198cd200644c3482f84ce4b5238ec53928cd19a632089850c6219144c185d10d1a203c3bc86692bbe2592334c9810e3a141c4be8641130a19244a8831f0c8a260c31885d10d1a203c3bc9293100e) (q (ReplayFast.packedGroup 6 0x242e00d9190892f006c24b4909803649a2483c01b24cd241600d91fe9207006c8d448ff8036464a47ec01b235923ee00d918e91ef006c8a948f58036452201bc01b006d022600d808891e7006ca1748f18c525d9c00448ef8d0e5c62476d2170a2d23ae00d83ed23c1239e0a7813891c71494a3948d586ae235203dc3d900f5238601e97ce91bf18d4be548dd86a239ba46cc6532ec5233e3409782918318e4460487b8a7621ea466c3ff2fad232e1e58bd081c3101c070437b842a0dea464c6c10be5231e074964e85f3192417c42ff8c920bfa462c64927711b8631b86e0918319f498346af8d021aba45dc3ff2d0d22e632e91dc8fd718ec3f548058c66201245bc637266122d69a68f8c91670d5cb05400382a2000a458c03f2acd22be32494588e5b086c39648ab8a524432453c34f25fd229600d83f1047247fa451c2f32a012276138958c9133053408684d1002253c203dc54300f5225eaf99254912b36347e68893881a3ee2448c3eb073e16ba447c2b52aa9116e22d85ce911b09a4aa242fd8c920bf2445c3cd07b237ca444c5a90be5221e00d8b3480231bbc3bf80cf00220ea2442c37507960e3a441c163254921fe01c80e90d99096e12d8143097121f61d38b9490f7006c33283bd0b325e2c34982072352125c0a3850090ef1de43a686530632564c185859b267921d61448285202121ce7248e410506397a436c02f006605f2435cfb306ce3e6a432c0fb2799218e1ea838a908f03ac0778d40908305440a7907c906b093c05d82789053006c310862d2fee5d0401b47418c920b3417f46a582a204ea070c25301c202a231fc75d23be466c40a851b0ac316d4348432f84fe09ec0e381f2850f4bfc8f2962e80f70554266850d241e1fa203cc01b00a6484203bc3052a39011e8618de9081a42ea010c03f081a0f4c94f401fa46e476c882401b8036007c431801b003e21ec43b82c5008e00842e88639255e210441440478036007c43d834f10ed007e03d807900f6011c00f807710ca4b94467802111560c745cf407b8042007c1a886332c2e0afcaed978480ef01dc1a8807986aa22aa03bc8df0562008403b88cf245e0c74455407784820ac401085d90d22007c404881522661b4c19a8369057e0c4cbec40218042236400d888b1176091c352891d11be24448eb8759063a18d419740758b9a10c2022c8070b36592200fc0750042229400f85d1108d007e03a8021114a18cc00f8691101e1de4aef888e803f01d42cd8045113a1a94453801b003e01e42ce886b114501d601086a5003601dc03a807900f60a1c446891d0ac2166c022891524822024899954b11b915e6243851a8ac30084352891d063e18ec2bc8913106a15822bcc0210d4a247431d9241101e1de4aef88c08ac31a94010891d1236193c9ba8674808b01140238578850f18fc31d807900f60c7c3a085610ba2490440788150ef21b4c143859b0b5e19d4302865106d60d34af296a70a7a239c47a944911e50a1e18f87412482203c3bc9293101244cc00d886d12122224aa582868e83011402387410af21d0418f886d121e193c00d8887119e22e41a893148e83006c3a0886391be221a3a0c59b11be233c45c954b25c2564a31fc02100360114023888b0c7e244441a85791232166c9148bbe8c7f008418f86370036222c46c954b0eb20cbe3bc802125262464436859b2bbe22ea020c2c32a961d0416a402180425f7436080408043010436080410036007c010807b065e1984966886329190cbe197863f00f201ec2d74871869e2fc2197c32f00360cfcc0f85f290db006c00f807910d70824b24432f8082006c00f802100f60cbc330948d0d824534431d7250a7a0efa197c07900ee0cbc020863f0d1201ec2d786c10be60abc5f0886b10c62f0444888ab100e1674914486397c2218caee888e90d701ec31f80790b5e006c44388890b3a422a431c34f226e48da146c247051921866ea82591fd518f631e932290bf1944307447188e2418a020c85f0d4a01dc03a81bd0082006c4468873303e0ac47c386991f19217e352885f114e0cfcb03485f85a201dc03a81bd008201e4197882d863e182a020c6a500ee01d403c8041114e0cbc18f81bd1f350106352932f10e6006c03b807500820114c0f81bd0e6d205e0bf8f3c8e370b4c6e146a5902e0d64352864d2de51a9640b86a52c0e1c6c4319643055e21d238dc6a5102e581c38d886d10c11c6e35296432c0e20b415788170d4a581c5f095dc8d4b1a9438d88d90c9a205c2f2871b06be091c9cd939d057e0b0c45297d906260daa352c6a510be21ac34c869711c121ae40b886b055e21c443ac8910c9a0c7c1ac91ef2dd921c640b886d105b205c12385e5105921ae40b85e50082011413c85f3047e166c4358871105b20b432695cd113121c640b886d858619349cd486b902e1c6c5e088910c9a18d418f945b0ce921a61fa860290bf205c1ac86a510c2193418f90ff2e0921060b98882902f006c43b96ef10f51d561af88968e37210400d88df0e3621ac42f471b90821c6c46f85d70bca205c43688cf04821d5240bc8410e36175c31c881723a6219240bc639102e490440490fd235622aa420c841008e4b9438d85d7003621a443d88cf0bca0d6431c95eb0cb222aa434c04725ca1c6c2eb801b246a225c443939910ed) (ReplayFast.packedGroup 6 0x261c1ca881b0d9e20743bc87e1248224944c18e430b3618ccaef43958cb25bb43e3893b0a5a33cc4be40458b0a0d8c49d82cd0596259441f8cf10c560afc3138633063a01143de880f124a49549208979130623fc97285cf072a17f2022c31d0ca61d343bc830b2bbe07e40fd80448f7b4bd41b1893a8bfb093c48a458592fe230449d86210d7e17f449287bd12f6161442c853d12f9161649d89650f6e466c3ec88132482260c721859b0b0a33de2d288068f7b1884b5e45fd8a4625fc120853f12f509062ec82410cfa0ff42f385fd0f7a1edc40891250bfe4a022fec6090bfa45da460c97f12ca188415f96bd2d4625ec4be898107fa197c24387e311821edc8cd89830f16204c67b87e1124933de41f92e503da0e2467b89790bae5e22679d6a30cd2261a678ccf112ca18841a6835506ae24ec4c396bf2d461f4c4bd897f12fa26044c285070c664c7c948885899e3188415f8cf119f65a74b5185231a0233f41a7896b19e625b2680c62119e20d343e94cfd869e25d267dc34f06a224e267cc5df254533de16582cd0c56189c30c88ff2916173c129891499eb23fc2184cf38c66121c32886af268933c61a7835312ed33be170914e99d3121c946885899cb19843e94b2196421f3a443c167020a221a31ec2450586445c4049133066a203c3a288110e6618f41b3925899c71924b89450f891e143c25e4bbf80a22efa670c0e911313326247867f039e18ba65ec26b196f071c0f74cb387b21bea657c5c508c10eae220811b28360eaa656c57329b2557a652c10107ce5652651c2992b4d32860e2805507d615cc8b1975111fe55a264fd3b7045e303226ac4d506d53276018802b04a9326e32f8976993307341064bd382e62f4a504c6a3142228245094a1b934614cc4d54a11942214a42968a069423286c2928a10992f00c409a4c8d836206d4071854098ef0b0c63b4c8986b60d7c56b4c859662149459c4babac1a2eaa641c17f1d1103e607c808899030c1c9bf4c7f9c0e3da40bf8ed298f7521c0dd81b501ee022263bc2c115852f0e02a822f01112dfe071928e96f74cd45404b6d839207d25b1c56f0c5e4aec0be4a098a66282253bca770a5214b45524a77955a14cc5534a27956a2abc2928aaa944b15943a84a23841a0ab250ecadb06ba2dea50ac03f007a00e46cc4a0bae0e29dc5a04a0582e6574242bc71310ad278e5b689e28e5305cc39449f5aae255d40be49e396c62dfc5c948578162215a4e5cabb05822a42402c5dd2465105e889919502e6575c28b85c1082d1e962da85ff0a291e8e2cd8b2c8f230b2c0f8475193c61d4451396ef13e91d464fa8a150f22282c2438751144a20144f147518d821d423c8cc770ea331ec29e8a0b142a28742438c7b0a461d44511853f140a177c1d385070f221e8c234859b0be11d463a88bc313951d4663d853f140a14f450589e313ea1e943ea875114451e9663d853f140a14f450589e30f4a1f5451147a593c631ec29e8a0b0cbe285450e86612c9216642cd83a3063a141c5ca93930cf11d464f1835518f607e4329831d13ea0b1429e830b143a282c50a87510ea6141c24387a510065e8c33c4c7b93ea278c18e92cd14461af41b18871139531de3608a250c661a3c40491332d46272c91b89e298eb0e240044c51a2024b849a14c4d83a60c4c17c4c4b8632194c33b4c3d974e12f261dd19f041122ce1ab8659058a22ccae588090d2123561fd88d4986f458c613913c986b08d411d82fc986311f415b85f6985f175ca229274984f16942ba4c25aeda12ea60fc24d20753076125977e983308dc119827e981f1b042f84c0d85f20b2c10442f5820209acab082f4800b012c00283cf24f5302e1ab90ff2f4d301e841869920c1300e32685290d4d2ffe297886697ef1e4c3c5912d175e494a5f9c42517e35584acf48ed822205ea394cbe10a524ae2007c5fb0c0a23b2006c21727ee1bb4066800d001e1ca25f5c1b5171606ca5f4c3e108a6506219bc60d066d2f864108bd98a524cfa5e8c17323cd2f060b9890c922f1a142e7490d8672477c31f88150bfe1a3a480c173133d239623e94d291434484ac240c3aac2030a437c8fd0c5d213632084bc8f0f162c89e47118d025a32387c401070d18ee09a803103dd0b6e31d82da8adb37d46d585811c11061e6bb8e05099e37da0c2c901109a00e401d81870b6e16d44038173030a1c3c8db91330a36105e306833a830f15b42ff8039007e061c47283fb082e1e1c8db975b100d061e3188187122e518c28f87110c6a2432388c039007e00ec1cf91191be23b1413a82f32c2a00b40188a2b228915b60c38917007200f401f803b10de061438887d10f1615b49a0890d11ca518c28f839f223237c47628f5f05e6454403e927090df05cc4034187807200fc0c388e50bae2f044804187914221bc2ec803900761a444098713030e2132450c03f100e00f431990310d1e2434407911b0e8a48b44504bc187f61a448c684168f5b083c1088087006a0f023c8c65b074e177c29883fd090e1e44223401b80361eb25dfc01b23e12ee600d980e8243006c0904bb180365da25d5c01b2f552cd600d931a8493006c1244a9b80365ada4a6c01b20fd247600d96029237006c8fc491980364efa48ac01b29c1244e00d91ec9223006c89a490f803644aa33fc01b0cfd)))) (q (q (ReplayFast.packedGroup 6 0x3182670c2590ea1289612c8a24999303ac0778d32816702ccac24cb5821a04f2643d69d01c9318648a8037038a0bfa62fc155029a3b8262dc55f0c564c5c17e4a8f809e2a3a62ac0eb01de34e2619c2830512384a60dc37d006d2ebe2968525135d0d7e1af876d8eda319a53bc11d2791289e53b8a2696e71fa49a587888ae30f8c2b8490182be144a2b3c03f253d0d7e3b6835f0ace1a1c2e48d2d0a86278c68f846302d215a22b3c35f0d0a159c3b68d270a42102c69684c30a86347c27284a31a1633fc21f954c8edb1a1436cc6870d8519be294852f15b1159e34386850d86189430d84fb1a4e492c2e486850a42128c97e43618c4a186c0ad816909f50d7e68985670cde062c6198191032e339c68986870b9246f41af8361069e2bd40b9897686c3344c1af8c1b0d0e18945658c8506120c14bab8c8725f632d21afc52906be2b041b08a4a86bf0d741af8a3a8cdf344c2e484630acf159c293852f0d0e19ae57a81c31671159e68985670a522b622b3c68716e62c942b389011865159e3438adf164a06341a78ce687231ad436141db8326076c1c89579033e06a47e28f2f1c6a04540ac84ab1f76052426183768723076c0c98567033e06a47968e3301da024422180cf0dda1dacabc8fc3072210fc1fc84ab1f71159e25381da887b17142184391822a0564261814883b7064c23494f319fa0e440ed8d011fb6150c7e9439198c2150c62a41db88d233240c994f319fa06a408a81592946067c25981490986340c2a18baf19c23cbc71a809106ee3f14a4e82e703b63dd21bbc4410236506c46541db81da01242a18c5f18b60f6416882bf05c23e640ab86cd00d61b6437487610e3e033c066866f0cd610f423588630722005c1bb856703b63f043b64d0383263e92680c4b3022a0564a518149091e0b9434c88ef0d8533f67e885431fa933ce7d485431f4933260c98cc9007e33cc67e84ab09623f4267ecfb9094e3eda67dc64905ce18ba679ccc900763a3c748803f0076128c7454cc98076150c0c98cc9007e33860d68fd509623eea664c1ad1d253206640901f043a3fa2640c21f04463f8a5d7c193175d2fde801821720412ebe2a181ad04262fdc9bb8bae97ef084c5fb93771f312fde10f82231eea3e3c0e2916e975f3e6410c8f80967b3dfc10c8f9691834fa4442489b822e5caa1d7c4cf2a8250041d7489984560822433c66509f92186294931d180520f69188e86801b0a14006482b888a2262414c2890612003240bcb77163e298c4388ada8fcf0f3421f88988fa3111467047bd8d72066c35d47959c961104820478d82e623723a9d0df088610fc734473d9c36110476446099d56386c7418e7d1d3e053c64045fd902e37022dbc46b0a4e15143e187c10ef24654bbd86768b43149c44d40af8b420114057932f0d82070a2d0c045015e4cbc9eb8cf1107225bc36084130a3e259c4b68be1233649d44b585a1164225a22d0c2cb059a18ac31086270c32240c59a853b049e33242518828815f02bc0228cf10c420afc30484130b42248c12283350eba466c3f2972512d625a442c896c8b43011405786090826186434e82dd072a168431091d50bfa5c9449445a18c42453429180af0c321a7416e82e5072a011467882d1057e4754b8d85b70b4224b42fec31d0bfa51022dbc7b70f76477c19a97850b6e16ec122892f17ee249a2d0c3fd0a32449442c81770bfe0c742d0874b0e9a1d4c6ea91130ece200c913978506d21cf4aef45a1863a23642d08eaa8c13011467886a303860afc491896f048a0cd48ef88230c1102be0228cf105960b3415f86c108262664057892312de0914326833523be208c3e791a50d5625a44b985230a5a240c967896a8c132f644b644498a5226821cac2e3008a186434e86c1072a104e0e18976872b0b8c30c86a113320e5428f89670c9a25bc173804519e225b45f083fb0a522f648cd878d0f2a145440f92750c1225ac2098939220e5dcc49181ed12e1104e3de80450c5a186414087d112d2219c23584492c76140c5d784bd0712104a3e8c04519e218ac313891910f64c944b9832912451ef62f285dd0bc624e44b9887b12d10e5617186190d3a1b04057c1c3008b33c431082bf12ca01144c2865313020c743de851f12f202bc49295d5130e0e543f3881f103a074c0f687d10e9a1de44c1830b25265d940fc96d5100d1ef602289850c32510c350898705c61f9a057c25712ca01144c2831d130220ec41e8cf105960b443108619081620ac43087e7130e1b0435d914d0d3a5c6c0d382e505ba37547a383691d563fac81080af0ece45bc3bc90030f7a085459e486192ca01144c2831d130233c430c82e30d3a1b044c391ef072920ae2058965008a261418e89810ca633c43168621057e1864157886105c60b9c34e86c1130e0e5440e881b0e9a1de48ca88d9061604dc0fc897f24ea5d7c4be85ff263e577c281859b097a13f427d8593105617d2430c045130a259418e86190fce261c360869d05ba17f23f3c965008a261418e89810ca633c43168621057e0e5440f881d0fb21d343bc88d9061604dc0fc87bd0a06141c4be84fd07461f9c4c186352526577cbc088068fcf5fb48c388070b361f9a3dec31d0ca64c7c33c86350b36461c4c145fd84ae5c6c4304045808a26022c2c393006d01166788965008a) (q (ReplayFast.packedGroup 6 0x48ae2e8875095a70c1c56952258a423f6290ec40301c90a4e14985cea433298453152138e061fa2890d121118d1f461e687d087570f341d54f5d9d8637b40bf8f5c8bfb17f475245c98b9210c24cfc99f12f65bbc4b452118a7a4b32907c37507960eb2906c1cf006d3f2671c8fcf1e623ef41bb8fc89cff1fa409d81111cfd3f1eaaa90250375398e2208fc68ef71fa4008870480030cac36d80010d9a1bb43bd80cf1196398a8ffca3b0a52290a5dcc19717711e76327879ca1bf4bec86f51f98d025a42053c0a702f9220e08c888290ff012443f51f5842a4ea214fc0a1053d47c60a694169d933b248bb4cb5829a32d2656c23519592fce2e48bf2922f156c48b51ef88025c823eec53b0fb947b601d92e6804303c401047df86aa1f7a54dc6651535479e232917b08c6015c48c51e18ab60f028eec089122a30d28abd56122ad474e0dc961b023a00da8e7d1d52afd46f6aaa826d2a9d3d4e0278f52a35b185434d51a98396071c11e519d924a5bbc49151998cc6571a83cc53b0cc65af40d49552a087410c1b39078a32737ec2218d40a32306c427081b6a31f38cc7488ee31b1a228645087e8a31b0a041b25185a0723bc4182902090d721ac7c847ad8b1a1eb2886c685221945ee23284d922ef1714231510da21a05f28b2c53b08c929868b2852f0a5229828b2ca730a4e29928b1d16322ca267c2948994a2cb149c29789aea2c726dc4cb85351355456e7c88e3901d64422476c09111d93ba618283031dd1369e1428da68dcf03c43735157a11644fa8aac5cd03a2240a508d0d1210e0d9c8274a0994122844510499980ae00dc47e837d097d0a7e14f915490bb266442e515386b250b28a8c9fb038627a28a7c38900120a84b1951498aba156c2e296aaa28b2d845ab853316992ebeae081b29437014c0d94449889226dc5d789a88893286c5d78448a26f4f7463f513592da5bbc4bf513185ee0e548af50dfa76e084416582f8859f55cc16781cf04ed435e1188e189127224c6c64d79a71a56146bc501780aa07342c24e198f2207da6a0ce191a8205fc7144fdfa7da5b827b5c1d111fd1d4e3a990d721bd3ca61a3834504ea0bf276ac0ed01e6392a736d0171cd93a36746864106893a3634d83449a17087c10c8fde999333246854e0b9ed63b540bf8e0a9b133ca46c48e8ca25b0fb421b50179e32405c183907aa257245417f511d87d2445e5d3956908c1443e65b85cea2133e4471c91091dca00347c2510d8ffa15ba884cf9b1dca0c1c7c25107a3c64a3a87fc1cb0411422e13685cea10b18543158629121141fe2199071894610c2831c17f1bc919ee30e94150cf540ee12682789e2f3fe42c24c1d983a4edc13c4e6da08a405c83d8f19207639b2735d0431e2e03ac735503b81d6053c006503186120c1c8364eeb9e1e3bac1818ef8a01b08648064f179e2e410a80ad49903613e262568a5e9ec318840934ecb84e658a243ac02f005a560caf0487390ea21cc7c490369bf73b2c6fd817f1ec13fde17192b49fdf10c42904f179e2e41e480a8e6b1db7053c76d4c87990e06ca7f5c40301513fa60a481ba993344f464c82fc9fc35f6c0be81b49f8b08ec9ef4f5380963c4a75bcf531d6e05fc6f14fc18b3257840e691469f7717142174f9986ce3e1a3c8c79122bd161647f85851c3d1e463c882f69f1f417c1b3902c9613171c5844f8985163fea7c0c15f024d23ee315862911f53dde48a915e9eeb4f640d184629ebf12249db921e95cf1944329864f15cd3cae8af82f70c56122276dc307001931762ad8c5d188a313c6048c3f307a13441838ae697db0b2c17e4bc7978e2fb2769c62f1cee20d448a4a5f94be0b9473440f9847203e243ac87510e53b26a608cae9d8b0bcc13c4e9f84563262745c2670b9d3a262e3827a9d07026408b817c9cfb1a1cb294e7784d2173a737c3e9074136260bf8d889cd305949434e49abca5cc233dd63317b519e604c95628bf719e42fd867a9c8f245417e407780ee1bca720c2ab055201542e6825104a6387a71ac90308c138be7f0901d05a63a82715cef320aa0c247ff463d95ee2b0c4f0863d15f5387e01b88fd070d347e68f8e869c3b416c75782d31fdd386e0af95809c27054ca844e09a71e08c413792b50c5d34cead493bd1a6537de18281389a23344473c814f1d090136026804b1db537d669286da9a9300ec01e80391a9137cec2098250ea137c643b87589a530f8c8e74d259a4a34a2478c61511e1366618283092001362e29f94f497bb18645ee4d819afe0f0247dc12711f535fe2ae922a9af703d404b8c869a5b012c6964d07abca4a3a67fcd0701e633fa699c55f0c5d34be01e856507ae52d2068c87f0dd203422c0c581151534b602680491c3d34a67f482212109349610f82271fed348e10f82271eed344e0258d129a43015411580889a3f3e4c1698f709a371bcc37495849a3300dc68bc915024d3456128824b262d344e0248e1c9a23054c0a68edc8dcf1be4373959081f3014407c41fd80aa02220e0c1c103f9343e6fc80ed1a7d01de37f80769a1b08c411b82f69a1738ac0748d808e7b1cf407880ed1a651cf66c480e91c5d182639e86089a0f3e249c38e469a0b08c411b82fc93ef0c144fb4d0383261402680c25324da0a9a67fc0eb1c5d33f611982fe99cf199489e4c6180aa) (ReplayFast.packedGroup 6 0x1904342816f26164fe49f884a3094e147c34c946f29160ad407183410d26148c4758a211f6605ac15a886d281220142f68c5b262e02947234805856a21b4a048ec90be20294b29940b122a118417e83f53016309c1a98b291666201440348eba6164fe4ad588eb0be11a4e07191d32e4615c434946d5ac8a199a130d4690c821a140b793f10a0651d41a681a7034645ac34d948724e649c4289816b02ca23c4a17972b2ca64c4c8a281230c96314451393d705fa28240e9824504c21b549715487a2d64fc498e516ba8d251d40d1819f0c821a149fc93f10d3217e4289814b02d617dc2f998012ca645ac8ad5475a8ea4fc4a435475a8d24fc434c9474a917282c7d954879f5e529479754758bf24a544355473883a173a805c59f2015361e2a089e31b0d51a69f894692629402e0b2900aa8d31b0c9f88fad0a421b0c9f884a328d25b24a37c541285951a6ade953b0bed51162a089e31f514c0ea2296ef17364c0c576544596522cfc8738b3294432e1c5a08b931442121c1229444a25b44b40b28512a607439c57151618a7e148ca34916116fa2ca457183fd02e64c0c4535469a8ce51a289dd13b1346265c4b78981128a1f544d9513ba2762ca4a34cb1f15862ccc403865f1e9144eea338b7d170a44ec5715467a8b6121c0b9851728671eec8ef8339867250caa2dcaed14de2e3c3ea8b6ea8b30afc91c544f856a17daa26cbcd0d3220f28bccb29162245e45995449949a29bc3dc8a688d5b0d4ca5986aca88b2e4c28b96b116c150e628f9640a867597c51e4f27ab7a03fca3193aa9e473d8ca7d4d879faa129c6c74c839e4e320c6c34e85868a0d1c16581e305f9360e7428d8302fe3c8a886c099221a4092a17cfd50d323ea2a16c9e31fb5509eb44883ca837129c8595071aaaa20f2817d0712911402ead585f49cb7396c8308f03205e3b6c805513b858a44ea730cded207203bc7304edb81d63b6aa0bd04d06ce420a7a4c3a719d1338667090229d5b3d24756817f1bad50462908a109f1f3e3c8494e61a0723c3c730906d1db6404aa07c36720c950164818e1ea7ef370c9f7cea702fe3cfa9f2cb9302e62d029edc0e926fd3a3e62f8e8ea79b08641118ffca787088c0758e12a783185431494bd097910f60048389087946be47e91aea11f5ec48d75029a052423c1b3905a9d133a2467d827ea77f00ec01c8d4ea77b0df4aaf53a38a0e2a92846c50713dd365e18a8e2a8e37353c38d8d969fdb4e8c7e94ce1a11a3fb46708dd68b5b16b42d58088a773071cc05539384524e4a97bc4b907ce4bda9d7d2b122ba10d29d4c3eb1785438e1ee83d921c5030e99280c2a74b10ac1af9414a7473f6c2a18fce9f333e747cc8f9291db23b4a3a938c91cf0c1447340b3811a02ca9cdc8fd25d600da86bd56927353e565888b612dde2b427c5c651170d3df6ba890d684e309c486b4107820e4e92718c1511c613b7608093a32b6d38c60ab8edc8adb15b47c58e311f2a3b8476d8f7ca74f33c48af53a5ac5a3a2c9d1d2d527a94d8e7968fd11dc64d8c7e18fb90222232ca0086a4a73f2c9c6424cb7845232dca2f539d8c3e12da9cdcba708cd0b3e167862ea733195c32c896aa72732dc153456d9f1603ac7184185807215b40c2538baac252529c3d7c704aa073c17c537b87ce0f841c3522b8bb248aa9bac5cf2ac25f1a712ce2513094cee319933a955343cc5545371adde201a9b2d44d297617d29b1cee31f86133c7e852bfa57e2c529a6c8411dc54d0e89e81c7055609529a0cfd11faa150c7e65333890211fc0445331810a5e32991c24d006d4c764f185411fa921fe374887e81870404061531b922a0bfc98cc131026600dc92c92d2a62b1b0c7ec5313964e2d025cdcb9b167d4c1e591846b162d4c1607d97a0a5ff57ec9a14d038a7a340c35f4c73801234bc4588c72a5f7198c8f3c64923cd4be632485af25f212ac179857aa5f3192425f921505f94b9eaaa80c52b6e027423152db8a424a94aaa9272a5b30c7460552c996664aee0e18aeca573092cae48278a56f1724b2952af8902042268bcd170b094a9629084a32d91499e13693d5295d470629d890311c941be7b68e0d02fe3b5a79ac0bb0b093cbe5a081c315f93a6e58796ef159d0c0612582a704f217d40e295b906025d3489e4e93a7aa17da713cebf1eb205fc6f44e25af6e27025cdd2671735385e2e594c90be5363e7498d8f02fe3cba4dbcd35136d369eb738b329a6b25bcb778980991341bc7288f4306ee41d2619cc3319120a0c1448d349913369c69e4c33986605fc644828305123892644ce27050a3cd2619cc331d360a1470b4a5d94ba322458c517ba38245ea951c8b51f2d4a8656d853515d94a4657d831915654a365d396cf22e549f6b9c85f2a4e30fc41f685f4a4df3e340778d8ca4db0aac103c207040a4a3a935c3ed285117e61f883ed0bf144b61f4912ca4d300241eb83cb1a112a0618e831f150116a62d49334a4cf5bbc57d4c878d0e5b0c9378c8680030f2c220800086530fec194525d868e496615c82bb0111494e158828c8f4b1a443d2868ea49f176c3ef5247883a17da2b0d5d906a614a45ec8b81103614543678560a47f0d5c560523986a25e12467d2410ba2233c4085235876e5e6a3b4d1970d1e20248db90fd0ed148ce18a8c0aa463105c1a9881b17b1))) (q (ReplayFast.packedGroup 6 0x26c2135d7af12dd07bebd6896e825707bc32082610d0e49949fc93f10a0604aca2186c1094e147c1fb836327be09ac29f91612f42156c2fb962d057a360caea94e484d71b04343826b22990fde0f782610d821904a21851f094e04ac343926527e21f4c135c61d2c5a425a095c1ef0c820984343926502de510c36097dd0a3e4eaca04886d02560d340d3836303464534966861d014a09ac12a85cf07ea11d41fb8ae314d21e5c5c1447596662b0c5268b1113e6201c340924e87ef0ce43ae919b0af2284c23a82b114dd09ae36092cd2b16453430e816f0d0e5754135846508ce0fd41fb82af04de17b48c388050c7e126a402cac3149a43dc54c8807167631dc45c463f88ea121ca19851a87ef5754464966f0b36074c31e83f725fe2a9a31ecac3149a2a64914880687ef4bfc5568aa1150e121c143426baf42540c8ba85f6825709840f786c127f21904a21886d27be5f74932851f275605bc34385030fa6339435e864b0c3a562c291853f2f42540c2fb85cf22ea08fc1358b2915c604ac1a7831d1b8909ae1358b1121ee27cc4038b1f01620e9c6e4426b84d6121c28b87b50f761e848ef84d3114e5ccc402426b96de284c5ab8aed171e176c1fb82c529dd07be0f7826127e2140c31e834d06c609ac1a388750c7e14fc5c348758d0e49942ad92ad0a26059441e92d5161109ae130863d03de1a1c9f888750a7e282413592a5179a167c0b28fa7229256ac7c486b30be109ae932826b07c60fb4bcd91492c5909ae98593f90a26057c0b281b301be55fc47d8f8308ee099c13585f5223216ba504c26110ea14fc2818b6127f24f7c0f7868727e24ab4289815f02ca06cc50492a517992826abf946107fe11dc13682671e565b3c2fa859b141121d6130863d0a060d8c1a681ef0d0e4fc431f855b255a21d4289839102ca425c7d6827324ce17da31fcb6122762884a2d81730c7d21d6932855b259a19849568901190d18f60f782610d0e49949f88b9310ea0d1c61385230c7a2e5c41e84a71f4d309e0da81b7293241c25cbcc490fe92e4e29f86bf036a184430f815f0ae25264289979b0a42309243ac26103de1a1c9fc93f10a064f7c5b08b930a4618f412582b52ec249c4a688513264a059422b8875041a44f4742827690eb194433085910b3616942998b3f17222bec5cb84870aa218d4b57463d8a062d840f7826127e221d489d94670c7921d693292ad0a26057c0d8887501c92e4e93281b5036e1afc0af95c10a2600ac93882b501c92c26063913f1dba5054b19809d085d2826328853317222bec5598b970d02121c2a886e0918b2c245c841ef84c24fe49f8940910da07bc0d38363033e552450495e1118a560c1a38b87a5b63e9a504c50316c221b4a04816f2b162824bcd85211faa3b8c2688fc294132d8431f8a0896c32e1459497ad15c518fe510945b0c7e2c262988b7894432ccc2988b1e8c7f0ce4a2d84870c7d231643694090ab64b3433095e12c9239f4ac185e90bd6192446283451ee907be130886d28121a1c9f8850303de148c0d2853f2b0628248f48b09068e3e9c25296530d623eb2504d5e1227618f4a33834f15c518f65618355149907be9fc93df1c360984436940924ca4c2c9f897db2bca1afc0be820d2b161844310811714120d1c7bb8fa71f3a07bc251857b0c7a38ac1828ede8c7b18f45434a09afb605f408b956310da5d84b75979b0a423e9c25f8c25068a0e8497c8e42900b597c57c4797863a21c23afc2b50496392413c449b95c629a41468b8288eb29bc576828d171d09864db926527e2098423a849b0d0a43eca3184a7107a031c36ac0c10ffa558224dc47527e21e6223ad3f104c220143cb80bf1b0e1904342926526164fe423a8341057a03840718a210b3e12ac0b2849b05e60b940988ec9024218bc36a940488eb361c34284750a060ad43fe833f04ca282c7c18a09289217948c4881d0ef2440454c8a270ebe2ab2504c475170e2d045c98b61156a4f94243975b0c6e0b0cb2340bf8d0a3b2c05f82730a3e475404e85ef271631d42174797a3d61e5a475d26526162822402c26127e2201447592710a260594510d44d212d11560d88455036923ae402868524ca4c2c4758a09818e44fc96a851f005a00ac80588f1166a4c72475c8050d0a49943fe826d2c5a147c7c1931c900b1e5c36197c509323f623ccc6c31f591e5e36190970d27129c7ec45338c6651b49a244758c9a3e2a130c26127e251a4bee8475034e14ca23ad46904c25f7434985eb24ca518c9d593f11f5617bca2284391f3a282c14080e30e7a3e8c1ed84750f2e1ba40698e2c8d274fc4130946921f6129c43686410d0a05bc985850324e2144c0b58693069a069c7d4931318920294b298f770c9631445134693a7e20984938851302d63e62130d4690c824fc413081a70d261a6c299d42f1e5e14cc964469384c2069ca3493f10d323cbc9648fdb0a674c4c29981c315c50986a3482611e4e4fc440286932d9a4c72349c6410d3617ac2f794091e4e1a14932930b27e223ac21c8693034a068439e8ec9014a5cacab1810b022e12fc6128faf1f9a3f5c88b85131226282c1ed857702960a0415a84752b8a1e643cb82d10dee1c0c374812f01a638446fb8e148d2721b4a0493f10d26282c7d748eb8a82278ca17480590da5024a348261055e) (q (ReplayFast.packedGroup 6 0x2362135c12b132e268c13089810d0609ac4d9865b061e0ccc4b789ab058a121c42c849b0f6e1ed43ec932d0cda1fca199c65b136a18cc4d584870a6248244c6833912b60ccc2ec85d12eea24ba199c53107fa121c3198691101e20248db83330a390ce62a9868330420fdc1ad426b84c204ac4d1866104d61b049e3896f128a26ac91b91e510b109ae09589b50256268c4d5863304d50c3e1b189450faa25ba16bc3550e6107be8ea83a1109904ae09582610d8207bc29f86bd259a4fb41a682d716522b0c4038a4d21ee2ccc24391d50d022c441fd84752baa2a6431b8c772c610b5e19c87590eba466c18782d7090e2b8c18e857885af05cc34186c10a365d6c2de8447063a22dc31f95d523aa0b5c52c4447a3aa2b42187cb8f15da1e5c53741ef84c204ac36081ef16522c7c5998a21090e0ff48ea91790f6e1ed439987930fb20c3c40383a70bbe1fcc223859b08d2303a187c6c123aa2c44561831d16661a04672866106c61ef4526968513e657541938a99188622da0f7c26102561b040f7830f15c62df418e88a702e647542bc875d27da466c2918aa6861f098409581ef0d821a1c187836327da4f1c291861d09a6121c0b985170f6e1eec8ef88a723aa2ab2269cb6f171e2bb42ef91d50aa62d5c1c18a132eb2489a1c1c2b523d25d84992957f227a59ba187cae706720c3c3ae919b18b6216418e881683df1b0467292cd06c6148c19c875d233647540f78b7d02e62a9a0f7cce5069a1b04966852306721d748cd89b1048e19048ea87590e9a1d6c39986610d0e19440f78a31058a0c745ab830b2d0a07e450996490b3257542d383bf070635fa0f7caed03de2b6a1adc63728a107be1fe84872dad04ae0f78b3f06b62e645c2826102562e440b98afb058a134c29f88a7063a1d745a6919b1565134e5c28b91090e196c4628b7916920e9c3db87b50b7e1f643d087f30cda134a534c4cd09923c4a2c3d6c910325e6a187cb8f15da2dbc5b08a6f074e177c0fd96130eb507be319868f101244cc2c3812b03de184430f82610c661a3c407877910120d6c187853f16be201c56190f72bbe29a4949859b1676486c721852116220d1c973965913e52d7e29f91b722660ce4559c0e32d960d8c29091e9068e42c484990ab098a0d3c576975b15a10c3e319835b0d1e20248db9133061e161e5948b7d114e2b8a187c633061e161c2438c5b0b662882556c7d915f22b6c56885530bbe4604b1d81f92ec22782534c345064e539482e9061099a132477990592946206425e45878c660c3c347880f10121de48db885918b628c45bb831d2bbe4a4c5ba430f8c662e3c5768b6f074e0c749bc8ab30b3616742908b8d0d1e19142ba880f0aee4ac49ad90a120ea0ba455641ef84c20d6c3198ae703de5af4b5f834d14d24d14408880f10121f643a6877918a243dc4038ac3149a19dc0fd85e1061e133c2c341ef84c218cc0f78b97165107be130835b0c662f04b4e852316be2e4c20c910524821f840f78b82978318cc3478bc1172628825e0d46716bd2e0e1a28aad063e2e0a20cd21708312e0e5c78b6f155a2acc1d3937930421484850859b171a206493c4b5f96662c7c5aec487242e4492559cb8f16de0e9c9bc859d0b362d72534cb2916fa2f04534457996522e0c4388a6886b715e45c2812b04c219441ad866115f60c745c884870c92156c3438b3f069e0b144538173050e1d643ae8b5f0e9a466c1868b492ca614fcb5e86b9093a3d142668f4086b70984193857915f62acc59f83452bf20d8c1ad4c5b95c6216456d4877858221da2bcc6330d1e098433085792d7a0d34b5f8809102a1b4c62890f706d5314689991b716c2309e0b98337866e59522bcc6330cc215e45cbc68f172718cc40788090e9a46dc89983392d3a148c20c8b7d15da0d3c2d982c52f5a131c46c433996c205cc19c441982e6573c20c457996522ccc2bc8b9296eb511c5ba4b93acda2c7a20cc68d101246dc0b985190a2e17043068418970f04c40934b49918a2d221adcb3f156629d457d9291169a481c1ad8df1246d2d86537923715d92d7690d8b8c918b23145c24a2194422ca25a6cb3f14ea2e644388afa84c309844db4b49970a2e44b1a8b78956312449754aa796fa44445a64aa18162298e7068e070d323782518c48710b2450c5a44a01873e1914b0a482381da56249c647b9a15e3c1426690b48e635a14398930e85af2b445ae925314010986130812b0f722d0459493131666121c53194630a3e2a9c558834105ae2cec31a8ac3294a28c440e881b10461de48ca86d32d02145423b8aa095632ca45998b410d0a1ff4992941f07ea51ec58f4aa78a3e121c5a08657149a282cb82881d1036208c3bc91950da62a9c54c93d7224e27ca553c31f165a0da42cd8515055e5bc4550c3fd163d298e3dc931322f2466c4108a3196825e9c56147b99e5e5bbc5768ae3294a1ee2504d2e509624c822dfc6830b7d26c65378a6914c605ccb1a4875890e5d6a402d2732f3a5e6a31fca87146221c455845798bae174458897a9167509869818f2e83df284c5ab911b171904ae09589a30ca20984281898103de1904a2186c10a3e26ac4c6896f090e0fec24d8363128a48dc18e875d10e2466cb6d89b289371b0467286bd1366148c29f8f49132d07be09589810a0607bc4da43f7a88e) (ReplayFast.packedGroup 6 0x4fdc2ef81830c621a3c20c8809152a2b1c5494183a7ee177c1578a6f04ae3fe455487a50e26204c40a85cf2ea210c436881830da6596c1268e970726151c2a480f106da34b410f80370a12503408588e10dfe239c7734aa9a336204c9a24a6fa7ee177c9df840b1c323a5c10f93451012204c8db86d10306151c2a480f10a121c4c2e7965b1a5a47cc42c87ef15291c4e1fa95d315a107ce51093f1105a02ac0f9842b0c6217d42cd8183102620043478aa883071b44389854703064e8c0b992c5152920be07f882f282920b69fb8b4506ce3ab20dfc17f1d65046619981bf023220b41938b4d031a1af2416cb6114de0c9c4164b6194de0d141938b5694df0ccc360834514dd2b4625d8421097929be1998119037e04ac0c68a6f0d7e184430f93f12fd60c7c830905d0a86416c82f82fb04b7109c25e4119864e04645a68333037e04645378ad127e2096c406c2fb0e1b058425ad1710bed096e35c861f0c22284a08cc327066604ac08c880d16ad0466199880d16c20ccc359832714de1a1c12d82fb02c206f409a84b501fa04648b684a1096610da12dc33327e20c9c0df8687096a0c7c83093f720ba096c3864b61866620340df8b6f064e29bc19993f10d0e2e2435f861116c12dbea5181610ad206ea5b0ca2127e207cc5afc31f27ed06fe0df8327169a0c9c0df8b57105a0d125abc31f1f252d3618f8f9a966309cc9514b078d0e2c1c13782651ed645d2583c69b0d0e17dc464841d08fe109c2d78e770af52ace7558f4702fe37521ccc3991f7506fe199819b031e5fac9f88a6f037e184430f86b123aa0d145098161037a04d408180ad281e4262509d47715663d520dfca6f037e284c568d1d50689284e0df8333101b1b041a2471b9d4658941b38e26837f0ccc0cd97eb096a06fc35d44b5863e32aa0dfc33314de1a1c0df82fb02c22d2c0de84b3096a03f421b41bf866629bc29f812b031e06640ca819b0d0e12a451097eb27e206fc07e956104b6566c0f981bd0c8a02140a5871b1d16099c568471ba3d255842fa90290b5e3d7c8a08e2f21fe03cc6cb831f08e33934779800d1ffd06fe25497eb27e2148c0df932908e217ac90d913916ae1c6a238cb45272620345a641f3a8ee5584583959a837f12a451097eb27e2148c9df8a130bde17aca8c8103057a486c0de814b08e24edcba881f31b2e115c0df8b3116af0c7c9f74b319a76378c6ed8da51bb203b4a9b44719ff2095c9df840b1d2e1c6c70e827d08e203c4b2d824d00ea0f6c1108d971a5a0e4ca0686d7006e1bfc371810b02725b8c7104a13968a2d3440693b71b2e30cc5098a38901b2d14a3191191d2e09fc38d8259101a2cc484684192bf2277a5a6d05d06ce42425a5c161250d2d2641e8d1f1f4e55542128488968b3a846d8817f1e712cc64f395f913f12c9e11a910e960f23f412685cf15a32e242129633097102de90580b69567418c75c4a6f94de04aa12dd56104b52a7e557846926821a646794a6f94de2a7c193831f1f3641949f89081152e17dc83d8ecb22e2150c6ea816121123aac0c7817f1e8d2abe7e686991f452ab635e90890326133477c4a6f94de1b041994aaba0c21c3482e4aa7864e14942ef905d099a3bca4adc3271f52256c7c94a9f866629bc29f83270d0e1b0435e86b90c22187434e834124a258b418f8f9b1baa06340de8f4702c205fc75544cb864e3f6c4ad8f9a898b13142654a97a6625572537c3270a420d1418f905e94cb14a42968a008fab092c15a87d486670ccc0954a278ef2440a510c06d182916fe0bf8ece866728845138a21066628842df8c85142516fe51086510c6e070c2df8af4942719445094a2795562a7c5578a27082e1f04962433386662cc251bc48717a528865108a27146e195c96287c10f7e465487e933f0d4e16e41a987e3152d29663828138946f2a549188aa4944328845188b26944348cc5108abf1463193418f82c306a6515c9f04a218cae284a34fce8d0d3d284e58a92e92589281e9608b4490c305cc4304a01940e02c45a549b382fe3d9a2dad0f317661fe42da97909363166c1d1979f100d26ae0fd901893471a647b44997a46e476c9a246af890e1494357498d864e42c482f895b8a4a177a497c5070c6e312a19dc64d067509ae1358b0c918b141c85690ef0d3243a23abc3cd23e516fe24382c302e616fa19dc245058605cc3ab833a916f18cca3648a781c647a240bd0512036422473a8edb1e411fee26484d11dfd16fe2df94c68cdb065433647d5a74a09ea39ace591e02417c398d02d1db64022397c2af25451ab60168a0089ff13fc2f84681836a528ca26466d8322118a2dec31d0b79196eaaa927325cd18fe2a985e10e21177e18f831d150916f61aa83688b670d542f0930e8b4f44bcae8451d8a3a450a2bcc24504be1cbc8db91330ff5147639a96848a370c7455d43f78bc605cc1fe853507ed145eb7789de850f05cc14344d3acee09e2263d4992846126e30f84bc850f0d3c143430f869e0c3a23ac15d28450d661ac8b06888f121c965430f8c660c3a1fbcb812f9a1ab21adca652dde28da187c2c5061e5eb219cd0a3213e133477e433383862baa135d6ef15990986130812b134609ac4c0896f0a7e0ccc18e86c1259a4fb44d9887112890cce4b782c5136a5eb4319834f061f16cc99584c70e96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c34c8bb3864e3e625ccd44d0d852e1602683649427282c5c2854885070a0c5094a37a0aa28dc8114b97a00a408c1428e54971b0aacbb09554970b1efc5c690fd0c662e12309cb89097a184cab046e59f3e1b947d541199f4a04647d4456d9c6215b25c9c54317c92e4627c84fb171f19941e046e59ef63dc43728d84971b1f043df86cf21fa1a3c5c2d1fb23fa588c8d58a5297070c9c1ac93fb2c3e19ac52a81731e8511b62a1846c921713e402b890a97030edc06f9545049a2b1a30bc6110c2e13ea5bec0ed08864e320dfcddf037e3d3a5bcd0e307b643aa5bbced91c523cec76d8f3696eb0c9c5b688731dd20c7c51645a78bbe587c2d38a8096db40dc72f90691e163b6c80845358a6a177a19dcadb07ee2b0a18cca99063227845768afd06762b0a5b0c305008523c647884d689b3138c26c4535950214d4b0f4b5f9db638b25abce331efe3b8c7cb8edb1f192d3662f8e8f02a239e2237c04f009211bc73286711ccd2d265a48fcb07aa3ed25a4c3d907a63eda55ad173156a10c4040925e968b59bc41a903b183610c2583c211041e00b403f80e4958f125c33f8f61006d2ad6b63921d086129be07282552a8927561e783d521a9274e537902a93a327544e9852913a12ab61ab8659240a2942554d2a115f92a9e4c687130a862a967a68ddd02fe3ac2551c3d907a6426a54ccab5150e5bbc54c4a93a0aa38ac238850b14152a0e7df8fa108821dea537d05d1dfe395c76d9006946f395477d8edb2009284e1448e3e931b3d2c757817f1bb520665b681c92c291cc62618e871dbe3e8c252814d1cfe13743808fa50dea57a2252cf251c5a3e7c1bb8fa0887b08947438e2d1b0a3e9462f8289118e0f7443f435986a60d621b6d2d5055102de5ea843c809b1b0405b800f0a7a198c35f96a3009a003c2478327068a3e9c2548197032613ecbab9485041e1cd2199ce590e623c02026c00f0cc614f435f804d031a0cca026c00f091e0d1429e86630d7e1a1c7d39519032e064c68184fb06da4f74a969137064e0d14026905e86db12b47348d7f23c102de007853d068a198c35f96a30d0e148440c80b724e651f40cb81a3035231247c19797064e0d147c98f7b1e4a3b7c2ef830702e629fa05bc00f091e14f433186bf0d0e1294007853d0cc6123c26585210d7e0d1405b836d107a06a42158327068a3e4c5408fa31f52110c71640b7801e14f4331848f0996148435f81970326340c27d952d290a492c9ee85f5205e54f41938345016d2066007853d0cc6123c26597f70a420c9c1a286bf0d0e20649398197034606a406f88fb16912066007848f0a7a198c3438819094b067c436955309f60f8c2528753078120661938b57001e14f4331848f09960c9c0c984fb27ba2d7a3a9c55b2ca5132ea5184a709f511be02780491c9d11b61ec86dc86db06cc6bd883c86670d147d341198a863e8a05bce5b27ee01de2ef8a810a4e5392026d193150100867cf8fa31b0a0134010400f825601dc0078119016e0c9c265836d1f3502de03b800f02320ccc291853f016d061e1938f311f36177c0b9831d14fd02de1938f9b06da177c5408859236e1efc962407782560ccc03b800f0232288425493f1131a02dc96693ed041e1ae435e880d0c22188430f861d031a065c0c9812706822c1c4268819030e119c2329155080a240c0f294ba830f1af40c9819727e25fac54b875315462a045568ef4816f26341998077001e046429f818f033206540cd880d0fa6187c31081270c221874bf584a923c64fc451086870682095c8f4820f1a5a2c1c54b8c0f0bee531442691c91d9609bc8ba92b1029658dc0458d491d9a2acc1b68a811a16061c236846b08de02da4c6c33300ee003c4c695fd0d7126361998077033657fa03bc34500ee003c7d64077868a01da0f9c6210d7501de03b8521001e42ca03bc345001e0ccc0f986b90d7a4fc4308861f031a01da4adc2c5146d07ce0078333031e066c35d93f10c22187c03bc80d1425003e19986c1068a01dc007812b023207ca318d0ad099e3c0a0f9c3270a42417c4c6836c80ef0d1403b800f025604644ad832706da3e4a03bc1f3286e06240c5818d001e04ac08c97eb27e249cc3188f03212a3ad4830807723e11e96a498e4483e7003c0958119064e07cc7c9895b06db0c7454141f382564fc4199800f02321a1c1b683630d66065c0c992730c6242c43d28cd903e51e969f8863109520c9c5c487a5105e4e9487f8e5a8c632a9c3188aa48f4b0c9c9fb85df0c621c4e7a88eb502fe3782318caa70a4e2a8a1b6d3f10666003c35f8b6f06da184430f947686db0ccc00786bf0c3a187c3088b6f2bca4fc419386870b0e20b408181bd02b606ecad38ad10529060e0ad81ba801f0ccc360812b0666003c35a8521068a04647d397eb032a4fc41b6400f868a102c19981190d6a148c343832703063e9c7cc8f9d18923e4c2f785eb105e58642ef8fa31f5636141ed8227007203c4318816f034a06840078d131c5a3b7c0a7830523e62a0c220867119d118c641e84a70ce23e920c1c32702560ccc08c86b50d6214fc2918687031e06640ca93f106da060c5c485c505f65434284c4b108610db682f90931e0242ac18285071505060e0c181f389662d2a0c1c4a914424fc40f99519020617bc2f5882f0112486c9fb814b2c32) (ReplayFast.packedGroup 6 0x31249c542cf83965a52105c58d041505c61108d2e815b1a14232400d97a602b4167817106021cfc0c490fb031650dc2548341064e47a460e8b7516da3aa47288ef7203e3154800814d1b32003239fca61060305c41678bd30d0a02b4026800f031a068c7d3869706820d943fe97550496594c673827882e305c416780ad009a2f2c3978b6f009a02b4167817106021cbe1938c7f0c165892180cbd3001e02b40b8804d059e2f2c87d819705f60d04180836488e322442fa417182e2013405682cf0952063c0cc819b08e20654193834123d230745c18b6c88e30c9c7c7417196ee0b3c19380ad1f1a3e5c2ef926f0e5e0c9c7cb8bcd29463b8c0a7800f0a762a04026961f04463e9c29184c3069a46cc40d91952ba205c409d87070e7e0d0412b918d05650b3e5e980ad009a003c55380fd2a324f740de8145059e185c27c847103165ca49e4910d24e600cc5c7447181fa06f40a293dd0c2e1a8427c816114421a1462181bb1f8e01641368b8108e253d45c693252a7a17d2621c0fd037a05149ee86170d4213e40cb868506820d943fe826d2eaa4c9423885f52c5a1004a014c15878213f2167c04d015a2f4c55380fd037a003c9ee818f033606641678be5028a052c342834104da09d42388327001e130c5c18c81206e3c2c7ac8ff32186431c0258111027600f437f95ba97cb2e0c8494aa7815a01345538bcb864e2f067ea860b1f2d2dde0d38a61815a2982553cb77001e14ec5e98aa70d2e02b402683410d0a1ff45308365264a55842118bb3891e12fa5bbce83001e2f4c55380ad009a2ddca5186970d0a06c4aaa957f0ffa09b45b4963325552dde29d83410d2e1a143fe8365264a55845b492ab0847108cb1b4b6989be39a2553c0ad1f4d2a4e6cc8ee91ded298619392a293a7486453093ac90cf185c978482daf0e2f2c3a84713a54e17d2238cb6908cb4f549ca436d96ee3d0a197c5ad24350b3e8f4836c815b003c05682cf19561a6434a8465065e123c342804d28121f7431e84a9031a062410696fd03160c9c3898ef31d4e40747268e2b029a03ac2384713864e587c1ac8a368c7b0c9ca178f930c17177cb0f852929c90cbe0078cab091e1a5434280ad065e156c3328b62865f32ac02682cf08ca1a64197800f182a2a5c05681892a3218f492580e703160634254832702de07dca04820d1de63a9c0a68c4288cb003c655848f0d0a0b3c056811709961874b9541e1881a0782197c32717ca3ea2167cc15015a31c45d941f7ac3e19342d340ad83ee17a41678c15001e02b4197871309525464a4085210d3220b423283bd0b5e274c305482d832e2dbc416460b8d3219042f482cf009a06ec30588670962128c515caa729ca4fda389c2cf03ee17a40568c150a421a64a268327094e2a7ca728f92865f02b40fb82cf182a0cbca4085210d321c4c4e9d4a3032620b2389cc15059e07dc056832f001e17a4a8c85210c7a129c34c94810e25219e2bd939306c918f624784f909f64a34332868110990cbe026800f0c7a363c193832e8c7b528c25381b3036a13e41f297c92376186c332925f0782173c0178033054228ac07240ad982a2f0405684a7059e066c1938c71105902b60078bc12a3207dc60a852109525aec0ca86850c8214ec2f480ad09de2d2c62540ad978206540cd8199001e12a460a8327091e31c429d852303ee166c167804d10ce13f4b9c864b041e18f44e993f7064e523c0b081bd01ce2a4c056463d8bbe587c54085a702e60d64bdc863d26aa11ac28d4bc198be06bc5e04c5f982a003c29082cf289a12c4a5181f718e20c9c34286410a7601340d8860b18be13bcbe4914b250e020c95a857b113e2d7a62fc2cf03ee30546388521289a12c42f48aaf001e130c252460ba60232120fbc1f7182a0134007860b0a42317c66c80db0bea0644925976a99b34cd43428641091e546425485f52a5a246c17d93c1109a13e40dd90d724c215dc642910e8d03528c253948f252e13e2305cc150a42182c0fb82cf182a003c340944d0352129c27c8be90be9182e0fb82cf182a06cca51944d0a410cbe29a8d8283ef3054007853b18be33640d78c150a420b3c638883d096249e419385f52852021c19781f719c23e1c1b3860a99b30b3c60a8c71107a129ca51800f0a421a14320853b19b213bc2fa933116d24a1a66cc04d059e3054638883d2946129c007848f03621484193853b09fa17d430e8685266204d493185cf107a528c1b2829d16bd0b3e1678699195730542904c758bbe587c54087692c310b3e63a8c150a421a141678c878952546407e96bb2c590b3e60a8521001e123c34a868518ea17a4abf94fb009a32ac0a38fa3189258b4ab09683059e06dc64293d9190e58348e081c92939321e60a800f0986321a167c00f028e1a1427982ce99573054290800f0d0a31d42f4957f009a130c0d981b10a763e8c62495612d063214643c4092c6e0e042524c85ad5a0d9263acc150a421a1463a8c77a7ba5434acf8b892ac131d660a85210d0a31249ca85f498bf2a5c2fa4c5b946e31461ac93fb1486070c52a4c4b891e213494684fc9767063c0d38bb298874074715847096bf3e1c7bd8edf16be182a619c05309d613cc278870f241a18ba60dc36503691c4e02687130a6a4fda60ac04d26f92f9629a8f9297a701343614bc1809a)) (q (ReplayFast.packedGroup 6 0x2aca29ad5190d0a1904340869a8a33150c83d4501801e00344178501279e061c34284c3091e475432097dd112212a429a84390fba169c34f818903165ca4a04820d0a321f467558dd51df2228472945198c16205c869826528be146234fc1870b4e2884a8c84a9001a003c9e7882f150221822d3d43716dd14d64488a212a3212a4006882f0a021a7c0c3864123aa003c24793cf0ffa1a1454b86810a6a05bc0c4818b2e5221b45b1864b0cca169c1e090891d56375477c907b1ca61f4483b4535801a20bc0c3800f279e14d4540d1cf2aa205140dd4891801a061c280800f279e2242515c03b007e3b1a280c98d001e0034417818d0ffa061c34f85012a8e0d94b568bf3101a2182280c82f0c8200344c6869f001e123ca8c8193030e1a143408a2b0cc648446c08500945720bc00697dd131a063434f87fd030e1a1429a80fd17e6455a340c55d0d012636007800d0fca061c0068890895b0c248014187801e14f4291818715323cbc9198a311585061e006882f001e14f429d8523030e0d048328a810bbe587c91891d51642146a0c3c00d105e003c29e81870336063c256917102c24754bee8ecb15663d7415a8518895b0034417800f0a7a061c0cd81950332063c261898d2c3e40847a38ef920da394c08893fb01d6024406686ed0e061fa43528eab095a4d5a4c6c82f001a061c51095190952066c0ca8199031e47544c68a2b14c317f455983671eb928ae3fe868517e126360b0948f2aa200c4993820906b239820c3c00d001e14f429d818702de07dc7cd41879f360c7c0c347538ea606c41b294a11d265d2c2fb4535956614d483748919fb6182c7cd482f868a20ba430c00d20de182c559482f801e00343f2882f10c242d2417c00f001a1f94007853b001a0d14417488f9e8e3be4729811108864e3437687030d4a1fa48408eab094e421a430c60b20c920be63a90648ea73a4cabf46958d2a38ac77d830720091cfe24783e107ce13dc308850e8c7b3e6c7728f311f662d247e78fbd1b223e14088803f01e2086431e472f9dca1fa474a46d5873e191425e46978962045c053843080030cac8e380010e0a1fa231ec14f16c10d861b090448abb156c3328b4a8423083c1088083192d12b634284ad094e46b45b444cbaac2422c1c0803688b31a14332875286b70d6c52340019e2a3c4471180011e310ec6bd0848307ce21321b0d0411c9640f41bb8f3c859f2e34a7a405980b20822065c2cf183a01664448210809b3c7c80c9087209e3b6c739402199fe3444884400d864e003c00680cb290a008402c8189286e219c00685ef004201640658189001e521427c9519286e040c0de83610bd6185c02686c32a6606340b7940910da123c5c4884d09f6541c3258665230e53f48b995c52ea211641fa83b129ca282c82a43b19556587c2ef85190a524b72065c04d0042032c5e04399844e4032065c04d0d861a64010863c80b30e6400680cb00b2008402695150e5d0e66007800d00420164065804d020617bc0de83610d8643ec1cc811280b3003c00680210196040ca4284a9144254640448145009a1b0c34c85ef2a2a0d8427c8a2b01fe15742ad805922ee0f02065c0cb009a2e64010800d009a003c2658053028a1a5c0db83012aaa55fc92c83b12f3503fe07f873e8d2f00340268365056a0d04a4a8c490d861a14ab044cba246306a0c2c48f0995032e00680212946448c5c281b480430c9c00780cb031e00847cb816f0a7601340fb40cb801a06140108697179a013406596fb0daa58940cc834123d2146471346d5804243ec5e946978042032c007853b001a0134a5195151f4e06c43618b4306820c6615a87fd2b4d0086193800f0a7601343618699004205bc0c781f71f250086007804d001a1b0c34c81850a76148c2f780210d2e4fdc4c694630632177cb0f8a8107fa178c23588610a351a5e02686c30d320614994802101963ab49fb851986b2587a010c00d2a2a129ca51800f009a003436186990d0a032c29d81b12a5631247d295a70b9e0374a518e31001a003c29d8185009a17ac36186850d321464b6f9463096249dc89c840906e63dbc00685ef030a008234ace2b060a0c0c7734519a652545cad34185801a03fc2f781850a3206f45e9868502261a541ccc3992fcd1a56007800d0a3206145e98685031e14ec18080cb009a1a8430a938b23d22f9228ccbd30d0a06140068fa718ae5f9a180c88f29e90616007853b001a01340c29519290a06543618685022620bc2ae855b0c52187460a4185801a013436186850d32044c624882e82271a1407f86d52c51032e193800d0bde066c0d780cb0e7a06b40d3834d001e14ec29185eb009a130c1808f971f4e2f345a183910d2e177cb0f8a8107fa3b8c7e691b3029e206c8ca91250a321214089813b0e0a06141e98b790012137c7c441859f2e053c0258fa727a606147048d251b3a2dc471d41858cca13bc0038185167a471a180c3010d320e42180c0cb035a069c006819b001e14ec2f5804d107a129c1c886850d2a0c0441e8365052e58fc62492870526123c042925f09f90c060d7800f09de032c0d3819b001a17bc41e8391155e130c25884a4819700342f780cb06022d0cbf38ecb00120e247dd40cb801a0c0434c80ca860300340cd804d06020e4239fc82f2c590c063428365056a) (q (ReplayFast.packedGroup 6 0x1cba437d34b23e121960108346895b3bac18284ac8d2f2dc434b47538d0e0034324960f001e1ac4a0a8fd88cf3491c2e745bf8b5e17d22b7c4f3293114061ec89d489c3172c44d440982ca34a4ad5859484b717342e59375186e0aaa026c4e1120100860068649067e00841c886c30d0e1ac473e804d144254642548195033214f429f91e927e2096c2e784570ade14042908421083a29e420488ff2a2a5bec742456f8d0e12a4a8c8a21067e09cc23296f92aa222442fa816125ca16bc74295e08a030cfc361850105e6545413c4501a7e228842808403080224542b7826f2df60bf22b7c6492cde078c1674501a7e247a42549519152e102413796fb23720bf2204d66f0bea078c0f695e10b5d096e9f88a21067e1924126826504da09a41278385059e148447e825b0add0e1632482e510dd0b3e47e84ba817b37fc2df8f64809b003419f80210d861a1c02680bd04da2dba05ec04d001a0cfc01086c30c921ac473e8687072202f42e7852107fe100c200853d2e7e2454317849f11fa124c0f196011d0a40ec65197372d8502f6026800d067e008436186490d6239f434383910b9a0934132824b049e148429e973f11fa18bc76982cd05ca0e4c2c28431097a219448096c2809b003419f80210722013413980bd05d64a8a05ec00d067e008436186b1009a09b4343908b04e611942fa956104ea192473e839104ae3f347c680f30a7a14fc4488e9916620b743178385081202f423a81b129ea0b3c140940311ee2d245a68f5327fa3dca026c00d067e008436186490d6239f43438bcd05d60bcc52f8f97009a09e40f9c5eb00ef3f5c3388fd0809b003419f80210d8619243588e7d179a0bac1c8826525450086026827304da00843438e9311410086026826d001a0cfc0f9802101fa5be45f981bd02c23ca431385ce804307cc006833f009a09b4139867900420b9424f807718ce14ec00686490c5e13cc3a9407798ce14842a0800d0c9201dc317402183e6003419f804d04e61924290842d084a02ec2158c670a02493427084d709ba0b2c16682dd202e387c02880208a03003419f804d04da09cc28085408cf307cc006833f009a19242908e83279610b433c8f29097a106463384d6883305ac9fc832c83e701341398fd92df2066c5084077a8c2199a026c00d067e01dc02681f304de10640c7917114425464b7d8199033614f429f81611d0a0bf48f18521059a0f1478b441983e6013403b8687001a0cfc324841905ca127c317914711de1adca4c917521ea14841ff841d080604c434b81b12e7e569c14c96010b0910660f9826504de013403b800d067e425c00685210d0e0aec5b884810be2222417e41f3809a01dc006833f03e65464254819b12262dd20f9c04d00ee1a1c006833f0c9207cc8fb82e5093e223a0f9c04d00ee1a1c006833f0bee148420e84271cee106484b404d80ee0034026826f1fb245c4b7d819b02c207cc17e404d80ee00347ec818f095206540cc819b220e478c70582eb041e01325bad1e30d7617cc97786210c8e16ba447c88f0c5d284e37f88e692270bcc17d966f0a1115beb37903b086223f41c98d188a1314242904419801a192441a817d14f20b342b784df2aee05ac17e407780ee0ad420c8a132a2a003419f8077056a106450982e51226099415d864918ce1484305849f0a82173c317840309e6536a5b8c5cf083a1482509d0972df6066c5598f5d06b24fec18e8a4292273f648b881611c15106603b82b5001a0cfc0c781a70a463ecc1ac962327f659f4319841914a922262e7972b0842009453c83f11225120631381232e5501de006852300ee12040cc819b23d220347ae85f7067e11a4509448180ee003419f86491fb2425c17982792cde17cc2e5824d049617dc12783ef0a42491424084272a4e0d940d8973f02b204540448e1f18662224ada4077801a0cfc0c781a516e2148495792450a82123c32485f7084e2dd425e8a7905e601da5bac5f708fe137c28896531c2e27d25b8c18f1fb12dbea0a852096d34f345fb4b6389ba11825b0d7e7248915b62b6915a96971934b744b4389664a1a59ec14f02ae3b82480d27112012c864588c4e95575ceca214aa7916231cc6844a99a19e431c3389068950311342e7498d91ce351a478c02d004600ac1278b34815b4e5c05648a1ac5a0404a624891a1165584211488f8d6e21aa430d01320623c3a40bc6b11cf91b96b4c86e48fa310aca574059839601623d2c64111e24daa34fc51102d908f614e823c8d0317d42c484608c273cd4290460b8506148224dc6110935169e47e86d48abb09fcba2827a8a6b2e24a0a4501a48a3c8c2808521005a00ac62c8c5716691406928924501810a0eb6484b12d9907de01592890c25061e14187a4826b1934a29867680ef20d40be400f8ade4f22006c327131a003400780772a8e10e42808187098604d40c494370316409c0fb860b0fa107de76b8e751e4222847064135801e01dc4c684a9001a551c2808187105e1a1426191d50c824d3c43094a302c20bec2d3855d026a45c40de81970062039c10688171cda182c4474077801a003c4c68077031a4f3c2809027031606240b7882f030e14d426191d5152e07dc8448eab1df2394c6ea907b0fd2110c04680ed2e2d01de4c6800d105e061c280800f0a6a47549a7906f00ee) (ReplayFast.packedGroup 6 0x9c9f8819909525464510818f00424bbc001810322e20af40a581610fea0d1c03b86c10d3217ac2f78541001a0a0421c96cd01c2350405e8dfb009203b487180d30dda035c324908f03ce0b3a06bcd491be901de010800d004e063c001810309520af48b8816125de066c0cc81952a32288403b853f23c61aec64c83c50c42187c15682fd024e17341288253277200dc8f78387242a5f0203bc54100420034013818f0006040c25482bd068e1fd48b8816125de4fc40cd81991442038403b91d50be2192406b82fd195a30dc25e82ad04a223f206bc6490c5a0b2c1668915097a0df471a4077804e063c0108003020612a415e87f522e20584157812b0336148c23484770bda113422885cf047e0a442ca8f5d0a921f143e087bf0e6643f403b83532ff901de8a8825f16b6105c58c4003804e008419582fb0bee01dc0068027144212a40cc819b06560bec2fb8161037a0bcc172953300060aac936928f01ae17d42c58384800715040b081bd01ce546451084a92aa20bec977812b27e2066c0cc8195031e10e42fa800316da21cc1b683592cfa05cc52a4003a5de0a4c2858c81041e162c8b384a100060ec48218507063a32221d8d0bf2176011c458432b804e066c010800d065601dc25492ef27e219248f186bb0c42187c17e85f3242a12f2195c02700420caca9983b101fa4d3c96a872e876312a4977819b031e1c6a195c02700420cac448934e8657009c0c7819b052f12a49778a60800b454c52e400399020a4c00180051b9e39447a18ef710824f6a002c15706ce3cec7f18eef207e00f40024003a17e000c7854293a18e411c1b3907c847b083c10480310ee907ce9db8bed0411042630f93f3097a109c29040278042009c014c685068d009e010829300ee00a401080272aaa0ec4149800d0c921b0c34c944d05d60b947cb84d7035e07cc95140db8d320d1a014c2930052008403bc6c1068d00a601080272aaa0ec4149800d0d861a64a2682eb035606bc7cb8541191a036c95185eb057a4fe403b4027801a009c1d88293004219241a386990052042476e938b047a0b9426b933928f24aac27981b106ca1fd403f84712d0508f69b587a52322137416582cd06ca1fd403696832ac21612084c48f0c9223bcb41956105960b341728bdd07265a6c89f4029852600841a38699001a009c24783b10c92513417582e505e63e5c26b933928f223bc27981f3001a1924955944d026614ec0d88365005204242fa93a916ad00a62f485770052106c2e7829d16ad00a61f383a1090600d403f820d16ad009e14980210762003432480270d625b0ca1080292ac20cac89f40298526009c1d896c300420d1ca4c944c804f0a4c01083470d3200340138edd017e15044758f232d0655841ff91cb1f065fbc89f8915078e12848d781c7111d009e1498021068e0ec4a26901507620a4c01083470d320034a2682eb1f2e04cc17982e5035a0a5c9a680270bd617bc7eb873d044e150421c8e331f9a2de46bc887f1b19009e0d6800d289a04cc32485410872009c5ab81090bea08bc9d488f526c5009eb6685e9150211f423d85770812187c25b9365004e00a40178255047a0222204c4a110590a5e9fc92651f12144c93882bd052e102433343b187620a4c432889b0d3212043d243b1834a0ec21e3c4610d0256bc2fa43b1801a2194149864907621a6401083c7204a499474184ba878f003443282930c920ec434c83c7113612ea013c3e7006a009c8d4933307410f1e43282930d32008444d81a724ca4fe40d0800d0c92205c1d882d11c663ebc0248c250a26052c0b58f97254617ac2f782bd1fae1cf47e680a50502089c1ed817d0a82042c21c80d301a21bb437b8703025e26321d8c1252e550a4e01082932aaa06ac0d783b1001a425c7ec8fb305d60bcc25884a71fa63e6c50a8e3110ca47541e384551e622d246c88ee51f9e3de4078804b02220c1409c821f24f5115607d97350ad90f1eaaa81af0356115422e845b25360a7c31e4293876200840068649052606b41e384f309d618bc17282dd068e475484b8ecb10d50f1e14983b1004221948ea9499212e0314063802b065701f40a44293852600841e34293876206c4010800d05261adc1a388f713a90a4e1d881b1004200343248293244a244c17284d722960cac0628ecb018e00b404d807f28f20834a1a432b85e60bac2618fd91f361d4c7e9866509625aa42b68fc90bda0caa2b6c6711fb90cae2b685f307de08bc2d7429380425a0c00689d505e60bac19583b11fb23e6c2538b3d0962150421c82930e7a3cc471c8d911f9e2d247bc938d043e1ba4a064293836211342e7836505260a742b649d587620084489d683212d23de32482e50c5e127ca214889abd24fa49ff475788821d5a3a9d09705ca4ce2397cf830a810ec644d80210e5e14f41d89555013256f4812807f2812069c3a9910704a90f1e8ea834687631cbc01088650a7e21b40d391e3078e4754a8181a1034a502400682d10fa6187c052972b0b9e042c12a927d056e596c1d8873d1f663b947c283091d2a38e4954814d11111cbe01088650e5e4754b07489196c21502447d36f05f91cbe0d081a5034e3ecc44784c30e5d223e2a0843903423b9400681a505a23a546c88e39029a043468d812e911304bc98886f28e5f4fec6c88e392242)))) (q (q (ReplayFast.packedGroup 6 0x47d3883d093e0034324801b09e618bc013c2e11f31006e00780010342526441e400f8036009c00786870a7e02a407f830104a102a600d8027001a1924000945d001e0a4c34380a91b16555499284251f4d02a601386870036000400796c3015217da149d57f0a420946b618fd8815302647d3400f801a000434386491d064f2400787410d6222742fb82f520e5009e0b18027003603fc05440c581da1d5a013c0a900360004013946308565f12013c0a9004e006c000800d05a255fc0d880c5091e14841b280992c5a17d4b418081190a5d54b9793d92ad21e1c67d8730818b006c062821ba6de58b2062c027003655fc0d894fb0002003410d83652c5a02047d686c32ac2031498c8541080a5ab210dd4fb000200343cc915f05960b341b2854112065ab4b4141638d0a1b0c63340bf805e56ba04cc101085658b2013c01b0002003474193c90e82227400d8099000200340138e8310da4f240128f77024a0b34a9d80bf0d0a5f1205fc099000202fca319656817f003432485210d864914a3b84d70a81009e000800d0c92009a00dc001003600347d68fa7017e17ac41e8133094e53dc084cfa52d2e3e4a068c73d2d3211ca05fc00100363e9c41e800d0c920344343849f026602fc170832d0c5e08ec35885f2817f000405f8f9881a3006c05f80d1001a19240008fad0d8620f40b1832d04760b8417697e527063e9c7c384b128c606c4a1486e481a300047cc40bf800202fc000801b1f4e20f400686491f5a1b0c34280d105c2058c176836526de4e0c19697e5035e01c411d8d01054e17d42e68251026212c4a318e1f08a2120a068c01b00023e4c1b281af0502332406884c31e4a38b476f81112a4a053c9ac40d1835e006c000800d0a823e9c41e93291f5a1b0c09884b116be1a143248055186e0a7417c82cb166902fe35a8fac8037000400681a70152006c34395ff0a4202fc44d94091a1a1a1c052864902fa1204ab1874122be4f7c36a8ad12ea2602a05fc01b0d0e069c44d80012bfe1a1c0528001001a19240be9653102e12043a085f722be08cc9ef8108803702a400d81170002138405f94630d86337c34b40bf8a421a14b95401b801a000405481a501a219247d686c30bde2abc2f58fab07b61cf4686868510da1204b29972b05fe457c085936f270653dc9ef814b017e58e4140801b0986452c7438edf150638b200dcd131f5a17ac7d594450872006c333857d0872163c7d28edf075e3e8205fc1ed017d03460d381a5199200047c3800d0c923eb43618f9d2812034422c8f9929363dec7438edf1c5a053441440d181a2069c0d28001001a19247d686c30d0a3e74a0484812ca60bfc8af866704664f7c0f885a51f5610f47c340d1800202a4006827b04fe07a412781ed10da12040be915f1f5a1b0c9c193df017f541c53c40a980023e9a013c6a12629006e7bd8e2d1b0a086c06840018036065400d802702c2542c000801b001a009c0c78a21033200a60988906804f00042ac801b0c56157c00680292df2009a014c61d0c5218ac3118649031e0082013c2fd04ea12a40f8402194420664484401b804200040138029017e17142e381a12476006c0d580a88053009c00087fd0052315c34c825f917e17da014c0010042003401387fd0b8a171c31585590abe315c34c80030be617dcbf483ef05fa006c8ea9429034202a2013c02723d60004013980d0042003462b8029068e056402985c524b2142423f85208053315c029862b01a6341417e852102ba4cca013c0210002315c0138029068e035e00d80bb0a4100a60108001009a2e22013c001001a009c12f8346804f0684010c0010c3a00343248021004e0bac01487fd0d82510c3e981a7247622fc9c18bce8053003401382eb004200040148c5701ae47ac06940d78002315c30e85ef0d76069c91d8273117d00a601380010ab2156c014936d0be900a600080270006003417485c7068e09e462b842b18e1000e00185f2804f000406b980d004200a43608ced0bd617bc00483890b8a0d1c139843118e2009a06bc001004200a4360839101ae17d455b829283af01cc0eb42938b8e0a9431592a301a63ca46c58e832d85035e01080290d8200042f480d7000a004c00485c70ab60d1c29f8bd50a42102c2158279227a31e4590425f8b8e09e4179923a81af00a401086c107224a8a069c009071217147f7402998ca0002013c5c500120e242178559188a3024c20889515a630fa010c00118ca53343614005988a053c6044003b06617da000c0210052009c001853d000254cc3618005290a54549b54005804e000c29e80010d8654cc01084a92a3200149ee80fd306e05849b54005804e000c29e8001001a54cc291818f032a06640cd853b01a612a497786490e360b9417d816109ae1924955947908e24a3c11e88731cd62db41ad846b0009000601384a925de000c29d84c3033606640ca9519031e0084006864901ae4f7407e934f2b3660dc3fa92d5005e02740a5816103e60af41a3891707821a6c45f842d14562da473693571daa0f64000860881af00340108027032a000c29d84a925de035ca42917102c20d1c12f85f10c92123c8ea924d195a0bf431084fd22e65fb45d3425f8a7603868ea8a9681af009c0cd818f052e0bec2fb40d3a5923cbc96c833a80ef38144d98ed08007) (q (ReplayFast.packedGroup 6 0x2400185590ab62154425884f002618cc920864f0b3a140ca36401397c6075c02b80530ab2156c422884b109e167404f400980023122002c05100ae32bc0eb85590ab6212c42788430b3a2f1a001c015000a004c004800329f2334466e40158012000ca8a800911d2002400182f5000a004c68e8699068e002400182f5000a004c68e86990b8a01aa002c0130012001430e85c50c5217ac2f698310d720f9427b845f04390026001800905f617d418080088027129c00140099892535c001801305f6002406940139892000c0d680090b8e09e41a340098006543400184a7093217d400294f3000618743148261030a13dc09897c9033a45da001c009000652145c440038012000c00a87fd004202dc00940218ffa22fc01040158006171c00a827b0052004e009825b192500a600a80290bd2034a014c009015217da00ac4990bea002400180050b8e18ac06b915f299609dc32d800d0099000e01486990be600a40028699018e1ff431585590abe5fa400182fd0029031e34c87fd04bd00a600480050c3a00a405b85f301a254ca05bc301001102a6254980080531264010c3010be90026624800929ae0d1a004c00911d21ff40698c490012001413988bf2aaa45dc01080db0be1008630e8629306a5f24a7984f704c100266248c650d320d1c010800903d2319434c8029001208cc00285f5093214845c496f1266602dc0af851129a23172004cc650d3200a42fa84990b8e09e400483890ab237ca014c029189101362e3862b303a09dc063955505fe00241c4854f0c4615642ad86150a6a0fc4a0396bb2a1e08bc4b0895d12b225444aa82a7119e24da014cc650d3217a406980290ab2157c0fb40298c56541417e802198ca1a641a240158b8e09e430e86b91a563014c0989d0800b0014077938f001a00a405496fb0042005402682fb2a1d03be014800501525bec010862b05f6457a014c00501520654b7d8ced004200542ac855b005200349c780ef12ba257c4a7859d19720a7461140efadf65454a87404da71e1564149895c8053001405496fb004218ac17c982f0ffa00142ac855f0c56008405496fb05f24d848af8199009a00a2054cc49004300142e3802122e2063c67681612a220a5c139984280d709cc2844021800a23a400a80210d3217c2010c347000a09cc0694015800a60c404291710bd63192002c005002a0bec0544015804200540358c48815300542fa406b8d3217ca00ac5590ab601ac0108c490ffa157c2ac97e90c3a000434c85f7117e31940cd87d3002a0602010c00500420bec05485f481af15642ad93f501025592054c301004101ae25495190b5d0136a4f80d28043312400284a7000a00842fa88c318ca0004004804d015206b4141806b01ae22fc0778c7108162a9a06bcc65072200142e380d7293e09e20d6c2f30689035e2e3834505e609e40a180d7012e06c2026c1ad04a10086632800507221b0c1a38bfb0b8e09e474180d7156e0a946c581b0802b604c8ce4005971200149ee8020800b3124a6b80151712001493893e7009a17d429d818f0fa20a5a026c5230b8e18ac2ac855b2d76559461a8235045e543c41782772a2214ec4b08921126e25541208958802b00145c494c10c5218ac938804d031e049c00a81f5aa5a17d200ac62b2d7630d411a832b0691004e31585590abe086c0fa400598922e24a60832d24d20004004803f0ab617cc19d827518e206842058013000a533c1ad913d18f24a7c45880151962384c5fe435ba99e0014009806b18e6318a13acb89065a0ceca6092690002002401f861d0c5218ac311861506b617d4026827500260014a6788fb1212022c9358b6b08161b5c37180b517590d6e2e3862b05fa0d2c13c84990be90cee2f980090712171c2ac816b04660e4436192710bea144cac787d104f237ca196cb8907e25aec2ac855b2aca01340028013042653040048c6518e2102c590432b8b8e157c30982788043063c0104301aa3212a4b5d421b8436457a17ac23727210a761838c8a852f18743118199032a4212149c00918de159466e428380120e242ac804f300a212213ac275117d08ce00483890c3a18a431185590c2a08cc1748d3284b700242ac8bb718de289466e40ef988203bc5d642518b8e134c1a3421d93c634aa10dc0090712157c119931680d701ac634821d18d502a60548c5283ef09d4bf441ad80120e2431482eb069607dc13981430be903465dc86be80431874314862b0c4618540ca80208153055c622406b98d2323a013c48926e9006e00686490002006ca2e8687001e0684013853d2932014c3248fa701fe1484a0a9561120251dc31688fd038e0bfa013c83d0a7a526200dc1630036000401380ff1f4d009e007806b035a000400680a909e6009c99c40a9801e5264035c01b001e06ac0d080011f4e01ac2158425085a3e8c05484c309e21292054c1ab035a000400685411f065bc4a1f864905ee3cac12d406b8002003c00d81ad04363e6200dc163001e06840008fa7107a127c2588053001a1924054801b0506150427884f30e1e18bc48a8403086217bc7d6401b8152000400781a11f4e20f42538fa5093e12c40d5800d0c92006c27884f30a4218bc67d869d05c228542f785eb155e3e4c39e850108de055c691806b0f3619c40688e631c6d02a600781ad0342) (ReplayFast.packedGroup 6 0x5549d847f583123cf40ad904f094e12c48258195207a064482883d51c9606f417d80fd208a3704221840d0a86208a2adc55b0cd51f565f780ce8fa30fbc5e147c5844e2a3a043c08704260efc1b985668f4b54a49588e4b1daa10e49c6479b84e255523ccc1b5036653d4150825a8f0f114495844dbab82136c10d4775994e0404214833a8eaf02146538729a09e050e0a188bf0a121f422e0c10d27a60b4c9f1406b9baa01ac72945b9af4a517219ec1730e522f84302860d2336575c2e085b906791d4e5bd8a8a8273044418481388e830c2449f94968e7f0fc4044823b2f311cf60fd901a8c2708ac3094731a5c22cb2397c86f0fd109762ec92812bda0972389c8b70fc11c3e02992568c83123c32083488dcb14f413046bb8d0645fa35bc53b0a7a070c9648f2f15b60fdc69a463d9406276418789ea8c5f32dc11482312df909ae317826b16a918be4c4863d0c5e3f6485984a900024b349f68b51041e2b344d58a568c7b2624290862f0c7a295c31893ec8d371904a2146978a5248c233dc529140d19e643b87668c7b1b04566831d161a5f744c4887100024b345a8462f8d8218bc5864631800213f2317cb530c5e295c315c363159a0d3c315462f96a618cc1a88acd063a194c162932b2bee21c43a58b4f16a20c2c2d2933c8c5718cc18e86532cf20b1499589fd0e961d9412591d9061518a640a86d310221ccc12e8c4d06d1183e2c991830be51646298893b038624e228ad2170a2914c64a189450c52250428385911272197c49d82c5123e121c29891d5127a183c93a85510aa61ed44a389490f42169495e45318c5214c22c8c5910c5314f433186bf0fca0d3429e8663127624e4162891f0d82252c311d32b2f5a123c30ac74b0a065c2446c45918d8214c22bdc62d093e457a27ec00d0036066c0c78199032a13f42c886150d0e57fc29e853f152e188c15d9171067605842bd4623a7e257fc29086870c924b4c2fb85f50d62321c13d824f059e23f47444615ac3a1854b7d917102c20bdc0f681e326c218766288eac8c2b12a4b0e92d325de082462d45919442006a27ec01b2d72006c9a7819b09fa15ec0b091710a423e3a2bdc01b031e14840df44fd803618540ca8199031e066c00684fd0c925174350934f0af63cfc6e18e4d27ee415407482fb2a2a416c80e84b115460a242a090572a4a10e4206910a8af71924a2e86a1095215ec0de9171020a1644b6785f50f2204c4258861d24da0aacadc8e408c3b327c62d4591a2e21924a2e84a9251e437c62d457b8c921a74a2e84a92a324d3c0b0879122be3ab45528c510b224a3c2f5857a8b2318842d285930b2252449d08457122d13f6006864900364d3c0cd818f032a066429d84fd02c20bdc9fb924d195a2a942bdc6711d6d13f654b864928ba45c427e8665287644f430e44fd891e1924a2e868509fa4a3442684710af617d444f861d8556316a30ac01b001a066c0ca819902d234a425493f1290a14f49ef86490c2a1a143508233094e128c16582cd0f22390461d8c5a8c2b1b0ca084613a76e3032304c27106c9173e9cc8c9b1351171e0b0815b10cd1716b53958f078516561279322802303b422080108b1f06cc0da836301c9162e4c3834f12ed0e9e1d380048adb1924b02456592065eec01b455f8bae17445ac455b86a648fa2acc5d90bae27fa0ebc1d712f1153e4f7932f152913ae275971a8a6f25fc0e1896c8a6b3614b148f868a63252c4a0893b123e24e4bd7894286730ce43fd86308a170d140ce8346815b123cb4f4003800602b2284c00311e10266001809881ff000c07f446580061192240c00309011406001867889e3000c5a144eb80062282007c003001d138600194728037000c00d44cb8006132a26cc003164d135e00187d489a7000c26c44c7800629ba252c003211511d600184748943000c26344998006455a244c00316110e0e001838288e7000c9d240c38006030a238c00319f5041e001810688df000c745445d80064ada22dc0031f11009e001802688b3000c7be445580063a4a226c003237910f60019174885f000cb4144238006508a20dc003091110260018e76880b000cb2943c78006338a1d8c00319410ebe001972a8723000c5f94385800622321adc0032ea10d2600188ee8677000cb16432d80062cd2052c00301490cae001941e8603000c25042ff8006569a17ac0031f050a9e0019560852b000c14a42a5800655ba14ec00329390a5e00193388527000ca104283800622ba13ac003284909c6001932484bf000ca0a425b80064f52128c003229508ce00184d6843b000c2e7421b800618ba0fbc35d12e907d632481e70af5075eb778966835b20f4abf8e2c833b092c15a8ec52651061613885f483030c3c4a840ef98c2580206bc35312c9034e1178c9881a3226438940c7ad9a4eba05bc2b5257102ce3318d0280b3596c02c40a98c32206204fc3ed0e7d01ae07480b2809b0274211402984c64ee2010d1d3036d00560288a1a8027186c33d4009879e0eba002c53119d1000e0028003001252140fa400980060014c0e924a8007000c29b400598ae000e0028a2100050016001806f00da01cc01080150026144c28f80090a765e840024013800600840048012802b000c00a802183ae015c02a80530c3a18a42ad97f72616305cc1e88f8802b))) (q (ReplayFast.packedGroup 6 0x277c91a85948a6714cc9a2853f2b1e0d343318687102a1b4c2a697f314fd157e99a871d0b36140c2fd454d901e1de440887d90c66123cbfb82810c920a5c1018919100e1784a35859b0b3a2b1490d821d157608fc2eb863e8a67563c1a687eb048e123c33184c308721a1c9a2880922660cd415f8607052e0d243228a890e522a2c3a9871d0b36140c29943f58a0e14945ca87e30a8a0e8c1fa846908bd097655f9345185e203c55d87a12fa65e6a0e6c713039a097455f83b3a68a141c292880a84bb1c4c0e6853f05021a1c1a8890d0fd605cc4a7896b0c664d1432885070d5e14946178487101e204c29982bf0a2a259c3bc86d10b360c4c1fa8587100a11bcb7841cd8e2607345608ae115e218cc573824706a2141c299859b0b3a2bbc322825d2436277c5678e430bae50ac54241cd8e262b8431981cd0b361694879929915dd0736389853f05020ecc3308593276e18cc57095e5069a546c2fa8aef055e45bc920922f039a203c40985df0ef21b4418943b3850219842c993b715c2141c23b951b0abe1a4440986d10a990c4e33087470ca2141c87986770b360c4c2c9979f276e0ecc17e82f9026649742a685f48e53490440887d90ba217842ce863f18425534b3047138c662b0c123835112de1c3e5e88aec84bb0ac4389962704b913262f084c88dc71494874465d8c92245410d45fd849a0872264c65d03f61f6a022c045052d10fe08b83ae8757257c4b9892f13490e5e24385250a390dee081924286c3100c015859504390c2656b81c3163108f60588ad6842b0e5c2ca420784c2081c3f289b6840f1b044db42038fba468c99a82cb254d07f6bea868c827318449ce4121918204b2021c219060e010a08dc28104150326a0e938c80ab01547c840b581f6114c5d2405785ca086a02ac7f51de20154828818f0332066c79e8e4b2072044405a8ffd05560a2c18480570dda1c0c39388e72a3a0dec8108ea51fca0bb4006859080af1fd4778805520a206640c78f3d033640e402b80b51ffa032482581691c960a2c26195251daa55dc82240c98612392c14584c302a2133c09c90410e0e1c1439586ef2a4a018476a8203208a15f4ada40b580aa41440cd8199016a081c02b84c30192046c9f3904a8237015c3fa8ef1099e4104adc85f2819302d414080570fea3bc402a9051031e3cf40cc8e4b0336208c1e480c92096133c82083e107ca0f7c8229053207a3b5401f95250dda56cc1108fe51a2a0aa2064c05520a20664411818f1e7a392c1f683e907c6411481e904106ea56fc1d540b580aa41440cd90391046083c8f18c5080af0154828818f1e7a066472580910fea3bc4088819b2072015c82586a50e0a1bbc05a90451daa046ca4b9525019e41047fe828108721eb402a9051031e3cf43fa8ef10222015c82586a50e0a1bbc0cc8e4b016a411476a819b20720244a4b8ffd2a4a0a048299347276e3f9205ac05520a2063c79e8057042a412a02bc7f51de20154828818f033640e40cc8e4b104605a43718057020a02d202bc05520a2063c0cc86e31e7a1fd47788823208a032402b84dd2b86115c6e08121207a103483f826a824313743d284ab0dda484c75240c980aa41440cc90451daa1fd4778818f1c9641041b0843f079a1dec40c40558fea3bc44118055209605a40648e4b00a203dc5df81210112411482083e909a240f464a87850e121fa411e40c983fa3cf402a904b02d21fd477888230192130c268904100ae0f8c09095c301ce0984292852b209e23b425385fc819303240fe805520961324371c3ed07d20f8c1b044c98fea3bc40fe8f3d00aa412c0b4882309920224a9680e7208a110c9c686ed209e1c0c3f48816899307f43fa8ef11e7a044402b806d2082111426487050f2a4fd481044c98dde1dfcac2811b119637048228775207907f602a904b03fa08f675284a7209d07f60c58e4b03fa41142218ed5031a40e402a904b02d21fd47788823029a04343f3904100ae0f8c09095c31b82561437686f70e06239c81093d1270107f60c690390316392c02a904b02d21fd47788823020a0fb405ac1fd01123ff4155828b157101563fa8ef1099a08f479e818b031a392c02a816102ce3a943f4807b0e021c1482286e30dde02d43ab8dc0816b3a9481c8ef1104602340749585118e1d0421c82811ffa4cc420580b508db07cc0064055aa32288411e8f3d0fea3bc426681510096208c2648055037a554417d80e71b82411401c846c847b1fd477884cd027e411410ac7f51de2044435287010dea05bca8c82fb0e521e24752413f899a150c659405580d206343fa8ef1099a05442648055230a04fc38487af05f64fac2864055899250dc0c6818b1046329c3e48cef1fca088410a90531ffa015444390450a860984bf8927d047913260c690390316392c3fa8ef1099a140c29188231d4a043403d9045020a132404481fd0e1e3ff4155828b110120a6901850c8f2b1fd4778814f11ce04ec81c84d10336414221fd0410f2a10fc0cc9050904712a47c8481989563a9240bc4a71d491ca665387290bf9132675283c907da0f9c1f0904b207a41040aa8375088a13241d4877d0dea1ff6096812f0ff70b4400647f58322392c0ad81bd0fea3a940c48f3d032a414407380fd020a37042fe90450886561c9c6904f207a1bb425186f72096) (q (ReplayFast.packedGroup 6 0x14744c241d98c92236c0ec821b01be080c1968b2e895f2a7433c85bc85af073429f92cd27da201c52985e105ae2612061d3f924ca0af200fc4c52d4e563c14382af039a007c06189f9141e28a450f834f063a141c2578871139912be29f96a72b1e038cb7e8d0724da526c9fc90668187007c29f84c52d4e563c14382af039a1a1c15884af167e2cbc529850701c60aa4b7e8d072e4e0c7493685cd04a64d0ca4d93f901863f9c12c8dcc895f59740e6401f839a007c257801f0562131415785332d4e201c29f86bf0c22563c0e68a4901c60aa41558d07063a55f48cf83a32fea2caa299c53f0d7e1844b5381cd100e0c7431987e1101e1de4aef9293263e166c2838a4d1676038c154857704a64d0a00fc4c52b1e0a1c0e684f7003e27bc4f986330867141c21944f78c7a09aa00fc1cd069e0b1429f84c50d7e192cac782af063a007c319830f2656271c3a580e32e8e0aaa262c287098a14cc2a7863d039a130c31984f72209153e29984c506c60d3429f81cd0872153c4f789c513d6194c18e8633220a198c407874d0ef24c7caef85030b36123c4f684fb03f6599a2a7c533098a0d8c0e6854f04d6007c4e3454f898a0d3429f81cd0cc6153616286330c4514ce262834d039a0c74b6987e089ef203c3bc931f0a0e0982262c363069a0a1c0e684c50562294c52d82c5244e09142ed8653063a1d643ae91df0e9a1de48cd830b11b204dc27b8a6b14e2294c43a859089ef07e452986830a7e198c24791a314e213ec53d83fb0a06154c2e1857f0bf513161b1834d050e07344fc89cd14060b1491b8653063a1d643ae88710e9a466c514830b03f228648d18a1f24ea283a219d6c524a90ed63248297091e080a143c53f055e073436085b911924b3435e954727da17dc2cd972d069a11a4130834105a20ed4143826b0866299c52489c7098305cc96844338562153c3cb8a0c850f0a1c15884330a4a256c39e8806886727c43cb8a16850f0a1c4e48a4b058a091419a8507063a1d643bc85fa850f121c292828712b62912143c2870f6227121dac591056224943cb8930872f19847e041d984361974165970a839b14fc0ec93ed039a0e5c3608afa872f14fc0ec93ed0d8214fc0ec80e32d46073457496cb15aa2bcc196c5070a4a49d43da91b70f421efc3cf8b9484bb14fcbef41d9839a14fc34381d904ba0ffc23b92732f360c4c3608b0515f60cb4ac7866303520e5c2188433091e128c27d4397948217841d180272232123c58084fb0a061e72196ca41160a1784bcd83a307fe161c57480270a0e1e7488c8b00862749cc1ff868710b61af4922954704724d7c237858684bb14fc020864b0cc6097436085b90d7a0d34130831312ca259c4b6896b0b22141c93a928b06590c4e006833f062628cc55f8abb13ae0e5c5604313862628d44ec878d159d0c4e1898a3b13be5a149a4912686270fec0b992d11386277412384870a4a130212ec1cd14820104331864b04ba14fc0e68ae915aa2b2457d83130a0e1e84579832da4ea14943dd90ef21e2470c8ef84a72cca3bb476b425d839a198c5748ad50d660c4c3d081cd0cc62ba457d8ac90c9614fc196875d23360972196cae915f6141c1a88af30a4a599486690c92386129c7768ec086272bec56a87b504bb49d4579404183b214fc0e686870d7e453457d834d15922904be88b0515aa1a0c12385530bc2010458086350b3a174c12e86df07f62bca12ec7d70ef2160c879867307462ba428192f2847f1cc4aa5404194822b545648afb0c8a097411f821b06262a34b0c954b0c6e01043ac81d30ef21e8c2bb431394822b2412388bd05960b34196821513ce176cbc2875b0c7e2bca10ac21525c908fe564848f047d097615f9207052e08fe5748af307f61f8c3dd91df2cca25d20ecc66103b216942c993b72a35076629f92cd0d8207340ec8ad515f6198458085510c6a2bcc11f83b50b520ef499a848f2aa613dc2f4815f175508fe0e68ac915d249d442f87b5236e0afc90387790f7e0c4a0ecc53f259a1b040e68afb2f3651f41d18ae903b21e845ca8af283b314fc96686c1039a51f4574979b07720e8c93980df15f6290456487470cc21d643e1954b151a192448a92b316022bcc5ca87810c6a1fdc18941cd8a7e1a240e6823f03b218cc51e825d146a5e6cb3483a314721e845ca8a3a84bb08fc34481cd03b228f451c8c2f1475076611f826106c6038c8f4853f27da5afc33096cb03b208fc12e8abf0c5627742a6881315c2215c4b5425d84ba18cc07191e90c921534407880910261e843bc91b70da243cc1fa859b23d21534408873313be2bc42ac82450b3a2bbc2bb968f227a17bc155425d84ba2b020ecc23f0a7e1a2419385332d7e0d8c07196cb0c22192c8f483430c5e15340ec880f157e29fc5138ac283b319f4319854d101e1de42ef81d929ca2b8c54391011952418416184c483b3203c3bc874503b200344a741d9a45a2cb40ec91030b3615dc57245df939e278458a89dc8a9b18cc940910513b114ce0068689039a164211fd6a30d12073451996a32b1e0d3443c86630d0e4d14404881522661b4c2998297057e246419a823f043914ceac7834d2fe628b20e6c1cd2b1e0d342998ac10a9a1fac542454d8a7e198c24797f72b1e0d343438297057e0b3448c863303fa175c2ec821d159e) (ReplayFast.packedGroup 6 0x51721b8d6a30c662afc5949105063a203c3bc95df0b364414407877910221e2c2eb93ed06c64f1c29f91e30c222c6c403978925260e242ba8b2a85b7102c98385a11645076e29591a08083292c0208a49149a149424385070ca2151c33d87c114aa465493a822f148a073c523404183b62954020841514a5076e52681db148e1a8c29d935d06e212a451992ef18a20c7416d906a86e31a8c62881db148e14ec7d882db8a52292a0edca4d0a5e4b645194041949a123c52580412482205436988130da220248db880f0ef2121452a863303b64a4c403855f148e08bc29386050a9219d4234859b0bea0abc1b841db863a28ca020ca4f268a0b6c40a86d310221e2c3228a45090a295433186890a42076c8e68a472b1e0d341b5831d0081076e24785d70cc6140c25b92f107121044bc48a472b1e14e40ed84fa85b7121452a9345101e1de433186870c66123c32297a92232486c1a4880703a6166c15f864f0ce6140c36a812908e20b6c51744858c9a18cc52588ab090a14a42d48a4f0ba249043458809148e43f429d91d10b5b201c0ecc1d92ee116a652585290f661f3c8e88a472dfe201a12dc26d04b5169eb858565068509de86f913d049609dc8ac8e9f0ad91696006844883b30ef40ec4595853e09c22c3c6330b690856193936f27ae0cfc28f833b04f5003e00782148b0b003c32e4361801e0d822bfc00f0e7d159600785948abb003c2b24559801e221a2a7c00f0b4d0b3e00782ce8997003c265432f801e0cba2a6c00f158d14d60078b448a67003c2d6451d801e4e6a28ac00f1a2d13de0079258898f003c8ee44c5801e4552257c00f1eed1276007912a892f003c2c2441b801e21ea1fdc00f11490f7e0078bb08493003c12443b9801e24621dac00f12290eae007955086df003c4884369801e23ca1a1c00f121d0cde007867e865b003c24b432b801e2412189c00f12050a7e00788fe8507003c47e40ff801e45a201bc00f006d0226007808880e707e4b1f407188e6096c9a0406f801e12c40988cf480db167c5ed40538d0e198c14b4051863a25aa021c0010d7900560b98809236e44cc19b400f944201b40378071001e01cc4fa400f802a014c028800f036500960a78042802b01bc03681bd0029008e125827701fe09f200ac85d004601bc036807100e6009435a89f50029009601282832fba2152012c83f05062154037806d00e201cc41c8025104e0cfc418831510ba008c3a38363109e21c42c84025907220fc01192270eb61ce442e874706c6213c2d98590804700940118a2102fa5cfa146c507074d0a0e42e8283108a20e4187883e850701bc03681bd004a008c29e817d002909762ec87550b2108fe1fe86010c1a149c28a422f8a4e44920ecd33507e2468c11786652ce2123cbab815f01125834247975702be4cd4332967107e2468c117847d0111032e00f8363114d01ae0e6853f00b21af40e7801f0d0e032c18e9251067601ac7cd880d031a2aca065c1cd0a7e01649f686bd003e551c0e78687063a1644928833b069a01ac0ec887103f625e44c282d7055e032c80141d9934a26f4187880680d752e4977922480b31a1c0e6801f0a7e1b042dc95d5259a551c9f6914d0c9601640068591063a073c928833b0d7a0d34193825700d60abc003820720060da40fd87670ef20eaa035c4390bee113c0354059801a164418e8327043a10f402c85f30b36400c0fd895f047e201a0e7c53f039e1b0414641cf8a7e5e6c7b192730d0e0ffc00f85fd05ea14240e781d92d925b341ef837d0b2a171448a81a90346182c47e812683b3073c29f979b1ec6007c1ff868705ea142420d826d08de5bc41f281d906fa4c6a0ecc687003e142419583ff0bfa14fcbcd81cf08360bd413681d908de5bc41f284771ec629f497295650b5e3caca1d84a9094e19fc08c826083b31a1c33083b9050624720e7c01f0d0e0bd40ec825d04da073a12ec53f064e5e6c7b19273003e5b24b6683df06fa17140cb81a9068a182c952816d24b21574b7841d9863a07320e7c1cd07fe14fc9398477003e1a1c19585fd01a20c9c196401f839a14fc343801f07fe2334b65927308ee0bd4bcd80df06261b0414f84c7039e09740ec8343063a0cb67c981970cda1a5212ec01f2d9614fc93980df0d0e2334bcd8313098e00d4b1c938304ba5bc2189c01f0a7e0a36966831284bb17148e2849c83b35f1c1a382f882df1a6483e401f803e09740b7401f839a05bc00f831d0d820154c21963d29ee3e6a0b7c16f0cc607340ec853f051a0d3c2a6428d82de551cb5181d9003e073414683bd266a17a483c9164851b51044e6828d145105be0b781cd03b20d3c162801f063a510427b82d706d227343b291132471080e86f869482df07340ec853f003e5afc1b180e30c960c741a782c506de1d9c3b2874d22260c34185813703f206ec156816f258d07660e681d9065a0ed44f7820304c10ed60e681d9063a007c3f088150da60dc2196c1d90c66073418e801f2b1e5a8c1a6832d148a4bd44f5432d863a0b5e1b491b12209080e3198507263e1fe436787e1220a13da0ecc53f003e2c5c4fc8b3f03b2563c597850725ce26141a380b11b623774a42853483b30d8c5298b1713f20b5c359834d167e176c0e6853f003e1a1c92d8b3707f61f7c40384af03b212141da8b2f0a4a))))) (q (q (q (ReplayFast.packedGroup 6 0x3042064c05b198e00f460884c3099e54a4665406780b60194663405b80b6019c1158cce80d35504a0080c880cf016c2aa8551071e077466683ed188e05a40828089042601a45fa83d70796019c66d8ccb0e4a1564abd871919520c9463641dd8aaa154402d83d3071a10345da93dd188d01a62a8855500b601a466d83d7071d01a62a8855500b60e3c1f881650aae154403483d307963334665836f1922311c03381050e4a0224abd871918da077c0ee82d104ae09645b38bb480b7016c62340c9899e483a02dc7770e56016c033c03d1822154c1ea83d307ae0f2c6678ccd19b6332c0b481050fa21564abd8c7d195247d4636405b8ec21bf401e8c1100b62fd402fc7890ff647c202dc05b199e129c669405b807e1dbc02d806719ad016e3b887a9007a304402d84cd00be1432033c03d1822012c2ab8555031e06646148bdf0222032202fc54305f6333201ec05b1742155c2aa8551007a331c623806719ae017c5fa81152932130c1008ccb276a13d42768ccf07aa0e3c3bb87710e3e1ea42868543199a0f84a47891b05a211c410983348403017c5fa9499098600f466385530aa2483c3be87711109017e6238189185200f4663803f0aae1554087819117be012404886c50ede08ac02f8cce807b00f466b8067832a311a01ec067199a07fc66783d9007a32440798543188e064c0c88cc117be0a2422186f12b31019e0338ccf03ff128c669406780ce311a0e5d5b90b1a072c930821c81930244362406787ce246c08281891852084c0ad803d1922155c2a98193032233045ef80eb05125494376872703fe31f411693a906f232a201ec03d188d01962588cd2807b330c65485530aa20e5c66783e907f60cac0648cdb073208c463e8c6d007a52640c9819117ea33045ef82d305164f1201ec03d0aa61544032806704021e0a1cbc10302b6330c6548397011208e41bc439787d60de63388cda84570f5411543258aae154416981de845715542a8838e819308ac195406789ca332c027805b00ca0f4419240658aaa154c26184e519960f441d6405f8aaa15441c788850792332c27293e680b7311c03380650aaa154402d8189182205340a78bf519520de439087610971016e02f80670aaa30a402d8ca902ae054c0a78ccf17ea30440ca949919ae064426184e517be332c02ec4450191016e614839717ea0c9c0a68c11021e017c02e805b00ca155c2aa855105a2064c0c88cc117be024436386cb0dd61c7ca92949703be0a0463e93b718d90e5e0338ba10aaa154c265877d072e3044a4c94a30986192417083ad053a332a1cbc05d00b6019c03285570aaa15440a88111199e55ac1cb87170e421b143b08091011e2f7c5da957f08160e341dd44cb80ce01942aa85510e321dc41cb94a3182212e60a8838f199e0eee2558cc6872f155c2a882d105da0cd21bcc5570aa250dc3e482d1066b077c63643158cc61afa185c0751fd50b5eb5182d7147a5a8c29e8663229a29d435f8a4d0c665eb4247834d058a4cac30a42d783aa003429e86630d0e0b5c1238351229a0a5c15f94590eb21d343bc830b15f618cc387430b891e0d4418e865311b221c4185813703f213ec28197ad2db217ea16bc1d5001a1924b51853d0cc61a1c5618355229a2cfc319831d091e0a5c97a82bf059a0b2c4f982d7078e0b9416e8315100e0e5c54d84cb049e029410e96250806148218ac8b9261a2cec2cd857685af2b0c18e83550c92198c34382d7100e437c45c81fb261a3ffc59d859b054a15da16bcac3063a1924343839715360eec12782a7043a0da420182af05ae2c420eac26103aa1adc4c041d5936e09840ea86632d3a26042c8899712dd0b262958b5c850f148425c42078a4a26520eac207136903662838633268a203c3bc931f12ed01464be896b00a2269c2b189a9058a0d3c31989970ca60c74b3c932b0a6224ac3a583632e8e5d82028c563135225f40288591062a01644c940518ac626a4360897d12d601441a791d52fba036449595d5064e0d8cb7b40d98d82095ca2082af050e4f1c1b188c90bee5cd433080d8812b175431a8353048a17742ce91a52e061aa432a881b06f21f34889929d0ad64b8c19a88cb03aa0254164973c862b179c27f89572a961d643bc875b0e720d44360896b062a21c44d286612d66183a27fd5d512560ac4a20896a896f5c142c84243872615920bcc47709fe4912049c093048605e2242d4890379104618e831f129d0b6e7ea91b51f51076e0ed82db0a8a0b6c0ed96a3165e12142838549082212dcb2688068a930b6c24281db0a925a8c59745498a5615160658b2288235a8c29f81db090a0b6c2088b2e85b71b0416d404592a201144be448585b6076c3608b3e83b7076c24296a316511216b51848503b6441440787790c662afcaef859b063a20443c585d706c6032caf28b1b100e11ac9dd9293071249e4595448583b6441440986d10a46032c8948b1a83b7121406586330a0e44140ed880f0ef24c7c55e448593020dc6261812a85b70dc49f68363278e121429191e30c220b6c40386e50a0e5174000897b096f11ac3f8878f0a89121629f93ec85b70dc416d8b3701962c7459981db8c66141c0ed42db81960dc416d8485185e2c7a242c6332cc60dc216dc2db167d104616d8b3686e35a8c1b88b2f12fa4fb400680010c92) (ReplayFast.packedGroup 6 0x2fc857410b802242bc08580170f7204b6782804f1d7204340a686a50e021bd4af487fb025903261f380c8817f141405f40c9842603240b38088821706647d640cf819e0dc40ea40cf802242bc00b8f05009e3ae4086814d017e033c08582130a1a1ea437a812f05a251fc7d6410b817e004485780171e0a013c75c814d0076012c36e40cf817e004485780171e0a013c75c814d0076012c36e9065002242bc00b8f05009e3ae40a6850d0f4e1ea437f86f5196a0c5caf440bf802242bc00b8f05009e3ae4086814d07b20f541ee83cf017e42a484e90b7214a3eb42ac9065019e04f438086f5021648f48f8410baabe109c85940cf802e3c1466f83070396403a008c0171e0a004485a804f1d723eb40b4810b001a033c5b9410b82d2005c7828011216a013c75c82d10e5e033e26184d1214a01a61f1851280bb03b4a924011819e01a402e90a9002e3c140278eb9029a3eb40b48d29214a066472e8441031e00447aa937f0636106483240cf80d2017485480171e0a013c75c810d029a012c04783d3021501a60348fac811f00eca8491c7001a1be49e8406980ba42a407681991cb9004600b8f05009e3ae4086814d0986137409d90a50e0a0f34008405daa5a3eb202dcf55009e3ae466f805b2165013e7d6805d009e01a47aa808f01ce3eb4081805501ee397407e8de50072506c85783d9019e10e40408441214a0efc01a807f02a6549471e82810412403a0a9cfad011e03f46f2804f00d23d54073810300aa03dc72e8039283642bc1ec80cf0872110485292b1213a103404083bf06e61bb43b98862819f005c7828111271a1bb438195b32a82089410b90a5019b42dc8b3900e811f544c7d64069a1663eb402784a7215e063c13085432169013e7d68069009e506c7418de5002e3c148578151213a130c0c7818b216a397402e80e90a86110c0f04069809e4274a0d90af07aa005c782815109863d5408886a50e121ebc286941b215e01a485a8fad0a860172034cf5500d2429485984ef09d2005c7828111009e4274a0d90af07aa130c7d6816119be13c432484710d4a09447f8870505c241945b293d280d33d54027909d06ea005c7828111283642bc1ea84c31f5a1a94a7680690e021c143b8877f10c60e3c465840b0b3a10e423590b721520414b9a405d85f642a2027c4b12165005e7d681df216a013c85480170886064472e401799be01740c48f55022a005c857804f21520f640ef90b50a86023c26181911cba03b49c686ed0ed61eac85984b3291e12c484e850d07f2055c852906505c20a7202ec017215e013c85481df216a3ae40aa805d032239740768443031200347aa82d1021e4e3437686f7025d017600b90af009e42a40ef90b50a860752027c2fb03be023c0c48f55002e42bc66f8eb9013e055408790b300b604b40ea86f703123d540ef90b519be050c0c88de5009e397202dc14320c5013e04886ed0e165614293817a802f07fc1f6891b03123d5404784e709ca130c0ad81df216a06440c98e5d213208ac00b941b1d71005e72e8091020a0fb48528129009e015414480eb019a005c37683d10dee42dc2ac857f046a4194006953f1fe1013e852823707f63434690805b0b2e419485b900f247a0c0c2c04017807639740488213009e033c02e86ed002e1b6c0a99065047608dc11690b7030e1cb480741ff83123d5404784e5214a130c85481911cba0ddc085d09d094642ca047c15b029206247aa81ff1bca023c08a8eb920c6042c0ef90b50322397407482008457077c85a8439088a5fec852420183aa014429585250fa907fe07e815b0379077e0ca8fac8193419410f80c91fe1077614f84308193419466f82190446089c8079033019242da0d2d51b29750326acb83b1059a04c48af40bf879e0f54852837d2139023637393b081170dd41e5838a80f70ffc322839f243601ec0468625097a5b2423b865b2aaa022c230913f09ba02fa046c39f011a01f4b6492d505e90236322839f1e66486c88c80c92d8e023465e82f4811b0e7c90d86451e660234064c3ef08f20222046d21b0b560e7cb63911903ce01ec3228f33011202e42a7808bad8e55541ff926516c6196a03dc07b0a3e19141cf8f3322320ffc24f84a707365b2423b865b2aaa022c230832f0c7660e405c924303ce29e41738037076e1b6410d86b10ccd022e03e81330d5a44fa03dc39f14f9019e0e382692fd10196273829680b708c4195403da6e22be2004c5550aae00f4608806717ea0434032804b0192333c0d286a50e021b1c045805b198e01ec5d08553011a10e40048ccb06fa114c2258bdf03ba02445da8c2908521c8ca9d92f7043a0934141408d8aaa155c01e8c1100ce2fd4086806500961b1c02d8cc700f60f9c6528bb5011a334c5ef84272831077601e8c1100ce2fd4086806500f6012c21c845317be03a404681dc834b130c03d805b198e00f40d28c1080cb016c663803b00c9069626684cf19ae1e1c665407b80f6333c064c05b03fe331a03dcc47199a016c663807b00cb01945fa407b80b6331c01e8c11009600ec086807b19ae069426184cf0192332c5ef92b101da10e40ee8091031e30a20eec5570aaa49fa0d2c07b19ae00f4608810d0076016c663804b0aae15543f487010d8e022c66995a5176a02340478bdf034a30a203dc03d00f6)) (q (ReplayFast.packedGroup 6 0x475a035d7250cc201aa0aac7e50d8225844a896a30b22265c4a741538b3257c42c9414d8316004a0a4c387006d050e34384ea827b1a1418c40e9974603a2066c687019904ee0098d40816b191405a412d8a520cf2090c1690b8d047e0aa812e821b1004a1e410b85ae098207ac2830a2903c62e6868081d353d455a40cf80924f0a066c53925f50326119917a818f129479540b5873a14cc2ba4097895a2182045c0190aee260a027ca93019900e696a8488802f18645eb40138116064462c8039002e022c027800d0c9202d404b80132aaa4f5cabf8f291d0a047c14f80be80275554136957f002611d205fc4a52aa9025e00b804f001a022c01c80b5012e55fc3248bb325e2123c1c984e70b0902d6aaa800d0c92025c07a957f022a0b94a4c848f00ca0d241ef851d18a20814b0040398116064401c8fae8117013c00080172aaa013c01c957f036a02d47ac8ceb1e164334045825b218502d605580e3007206d400b9555009e00349eb8273012e03d49ee81bd27ea05847948e850c425a7448589e3282d02ae01c81b5002e5554027800d27ae03d4a7a80ab037a4fd40b08f290c421afc62840ab807206d400b804f1eb233ac78590cd089a430c045d3dd027e431a036c5292f7901a61da8296809f005c01c8fa7009e01a43438c5119d501a6abf94f507fe555400680f5037a4fd40b08f2a809f005c66a95552afe0034027809701ea1e6c2ca84012a260034166849d22be07a4977404fa5a60a64b004039802e55fc04b80f5032e06bc0d4802506ca065c7d38017032e55fc0d781a90072038c3cc914f05360a8caaa825718263dfc771800d05a23e347dc8fcd1ee60f4c07988e1029e05347cb82eb1d2100e60cb8c58804b073c2c74017802e033c7964017802e02ac7d3984501563e9c000808b01563e5c0128fd102ae005c02781a91dc604447d38fd500da133409d8fcd0e0a02d401c83e100d102d60d484f907c2114c2618fd102ae316400681a905e63b8c27c84951ee6044409d857d0e0e1cac05f91f5016a3dfa045c0ab004a3f447d3804f03520004036808b1f9a031c27c866508a645cc9308434818f02ac02781a9004a3f447d380011faa022c0368fcd1fb21acc23b89e2811702ac02781a91dc604447cb80251fa2055c7ea806d099a04ec7e6870517d200e67e181571fb236342f785e900723f5c93787c480db3b8c09f8fd4804b02ac7cb8c591f4e013c00b845b095606a47718111029e3ee401280c71f860dd41e5806d098604ec38087050ee21dfc04583a9081610e4982406d8156005c7d384ab18b201b422d40c787da138c034c0c717d1009600b80ab18b23e9c22d8165004a3f0c2718068804b02ac00b804f03523b8c7cb802509a206bc7ea40259f9a3e9c2558fb907a610dc01f814f0222012c62c845b1b1a224c078826b004a137c7bf8fd50216539a05fc281054607047bf40ab832e013e0558191002e03a405594a305d602fc02792a3294603249eb96de815703a406780ab1dc5042e10f82231ee6228c7c640cf819e005a083c61b0c4a13ea074c00d01d202fc7c782990c2503a600b80bf045a220c178800d05da4e22066c0cd202102fe00b80bf019f05842b440cd95263c2c1839068817f005c0068fa705d63e5c62c804f01563b8c0d58fd5022a0bac17282f3017e03260ac811503561b0c35f8663029102fe45a81ab0bd617bc60780bf00ca4d0454c93e506a643da05fc26113c64d04262857108bd02ae09b80010369013e00b8fd9009e00341758161011f45c450840639b5605fc74e4017979a064407b8e0b00c6005c92580bd1cf6066463f81971d7e4fd409f96251bf60d9c2f78ea2802f382c5e6819100c603dc0bf924b017a35c40cb819918fe4fd409f8dfb0bde005a031cbcd01ee35f474081911db2018c09480ab179a06640068c7f05a213343974063a49602f202dc69926d5005e6dd8de906ce373a008cfad00b6039c66f80111cba03b407480eb21523794819833b083e041a008c05b00c6004485780171e0a023c0c5957f1eaa066485a87b9216610ac85485430df5023e00880171e0a013c75c81990f72062c7aa906316e5016e00b8f05009e3ae4086814d0ffa004485780171e0a023c26790a50986033c02d90a90a8642d41ec804f1d72053401d804b19be1be48e380bf20ca170410c8223044e3fc48079033216e07142c6820b21ea0a4410e40bf802e3c14025804f1d7200ec0a68011215e016c85483d90df2471c04784cf214a130c7d696fb00aa089410b80cc811f004485780170259016e00880171e0a013c75c805b0f72021e5b987fb0e5d016e7d680cf017e023c85283e1002242bc00b8f05009e3ae4086814d0096337c08284830816016c261850525620efc22b909d06e6021c2b3838b043a02243b081670dfa41940978223044e0b4491e9033216e098c26c405b802e3c140278eb916e6023c85283e1031e016a047c0bf0216397400890af002e3c140278eb9021a053402583cf105642d40478fad020a032484e812109fa102c3fd88888243005c782804f1d7204340a694130242102c2d19735216d02fe0858e5d002242bc00b8f05009e3ae421c80bf027a4294267877a827b10e40858e5d002242bc00b8f05009e3ae40868cdf07c211443dc86a521661c1437795850286379205fc0cf0022) (q (ReplayFast.packedGroup 6 0x35946a58daf00ba36f4030c4cd010d01760cd8db3060a0004776403b82b6018401d8d6d009317bc6bb403b82c2056c0308d47021e019c0a583d9007635cc2a181d50256003426182d10a1a1ea437a812e8077019c1ec816102b601846a3803b02ce359c02e814b0106066c0cc8d6b1a62012404880ed0d9a1b5c37486f52a4a525c1408d632c7a09bc6b0846d2a7d01860b081670392019c0a5805d00c2033ca99810b0bd6141c0438d4d0ce2356a067c111009637f46ea8d5d027e0f6401d8e0d033606646f68d45270a239a030c5ef0bda383c033867102ce17bc6ea405d801607240b3805d1b5e375406d826f1b2a08842f58dd280bb002c0e4815b043e01746b08d6504de036c6bb405d843e086411380670016058403e805d00aa383c2f68dfd1b4235746d6813f04de3834bc982291bda0b4400089f680bb044410f8219044e0184033800b0392052c0678dbf1b46364c0e281e11b6e04fc6de819b033236cc69b830511ce4dfc38284410dde36d408d805c819f072410f822701b609bc2f58d9e80cf002c0b381691b9a36e47028067044e033a033c16902ce37340b08d55001636e40ad8d6f02225c5407580671bce21bc47340eb85a20b4c1a5826f1b35019e0b4800b1b72056c6b780671c0a37e40b08d550076059c6e6814b0336065c7008d0f042e0f6c067c5eb1c05019e00581691b7217bc702400b8392056c0b3816102d2052c0338d490016033c6e68d6f1bf2088c1b38de7033638040cb8d3f01d6085cb8a8e050a42109c6f785e907ae380a067c167039637540b38067039636540b08d4d019e012c0a5816902b6072400582010d32148420584271b8e17a46e9808702e2133462a81991ba1072e0678161039607dc6ae41cb819e05a40b0816702b6002c0e58200819f05a40b0816702b6002c1008d7702ce056c6b385e900bf19c46ba400b82c2019c6a481c902b6059c0a5820507b2002c6b38223042635da005c20507b203cc0b38161029604fc00580cf00be3742102c16902b635bc0b38dcd02c235540338d9b05a60d9c6f3822301e635240a58083033638040cb82171a7e0f6c4458edb1c0636a42c68c9903ff00340ab406782b6059c0b08169029602140ff80f3041637346b78d550446012c088803b00ce1b3410b86ff1c02239c0cd8de680cf2f141e983db111637bc7018573277a019c1028274842f044402596c10d9a130c37486ff04c2239c2958de7271a065c69f420b83fe07240ad816702c2052c1ec820b1a8e359c6bb803b0446084e34c82131ae6150c08586c2842703cc0cd81991ad634c402482890d9a1ba402e420b829605840b381ff01e60f6409f800b0416033c6e8420b83fe052c0b0816701e60f6409f800b019e017e0cd8d4d1b8a066469c828900ba1bb437b805e8017044435287050dde082c0cd82131b8a06640058d388427012c11196c100760d9c6a8420b809637446ac822300765b02102c4c3010d07fe0ad816702c205a40ff82019b9635b46fc81f71aa507fe0b381c903c237540ad8d7702c235740b48e0503ef033c04341e181061a6429085e903c21a1ca9941e1883a109c2708409038e4c5a0e5c16103c2033e1b384c304c2141426682230222012c06781cb033603ac6a881f71c250786043867103c1033e11181110096130c26682611ab2072c28280cf01d607de00682d123d907862f48d5a8393056c0b381610392355c6e78d7103c22dcc77684cd060a381c0cd8de883c305846ab810f02b635c40b38dcf0392052c00682d103c21334703819b025e37a450986f283c3003416881611aae056c3978d708397072c0cc819b1a79072e6a181971bd507260b48dfe8383518c1d04181a102146484441598d0e087206cca730a4a29b2054c0a9125a147c4d6863325022024899896d244e25fa054c15903aa147c06c89c1015201443288507003e267442c83a7000a1ed44de83a30ef25ea4bcf89b90b3618d487940a98a3e03640ac89c10152007c4ce40a9891e147c06c893302b2270434381810baa26e4322839f243644647998349015207247fb82cd053e004410e85e900ea5a8c0134181930a25d41fe96a30b22179c35d8347001103660ac81810826060406c81d50382072c1d9805083bf2d1c9a241cb848a1764b5185910c664d14b6888112cea25a20e0c18101b2075449481cb038224aa0e5c6330b0e238c2cd921b2455070649196a3132e16420d7c5d917cd060606c8159124a261c4bd81d50a4e176431988e3048201440bdd6a30b2103660ac843903aa102c00f934501b220444d487d9091e14ec0ec89bf00f6193cbff89bb184255342c191bf0b2105660ac8965233a05ec0c085912356206c36787e0830305ec2ec83570d464cec29191bf22c505ee0ac851f130905965f086d10a524b120acc1d50a3e05644d6893302ca2f6440d91132bc625d20b2c51f03ee0566459815903aa25b42948969124609743f081651012014487e841b23a225ca0b2c657088d0566459876912d9055e0aa899b12c505560ab815512ae1944360896103aa141c0ac895512b2161c1d380050b365efc4af415982ae1b044b0815512ae06040e6415782aa255c4a7865f03aa01ac4aa81570b224f1c330895f051a25620abc1d5129e05544ab895112b2091c0ab8953061e47544b0415782aa255c93a87bb23be) (ReplayFast.packedGroup 6 0x4f49bd891b146d06b699785e91c86039cb568685043a093ca9386c106ca0cfc31084f309be035c0d8886d075e045c8af9383030b070453c40218d0a039c10e824d049e5ab499786c106ca0cfc0c285ef2a4e09fc9db81ad0c42035c01081b6830b1a14073821d049a5ab499786c1067e03440c281ac83c34dbcb7541858cca0d946288184835b1a14073821d049a093cb56932f0d820d94628833f00d200cc54d8185a00a425408789d3038607ec403413da65e0cfc3428e8904fe51341ca41018d820d94a8c92ef0756056c62d40e7a7ae0cfc07386210cc6078408083ff053e1094b5a8147260231441b2813d030a5f8c7ce4185822e54540d84101867e039c0f0866504ee198c99793d72ea60d9408084b1026204cc2538313014e061498083912afe06c42b7976e830b198c2f584f70bde545409e83f309de5dba080d3d7067e188450485cd0d0a457c10a9383046e4f7cab4849a81cf1734997833f0c921a1420280e7013a100c980827d03da123c14b8471072a5134a8c94852ad212f2073c6490d0a101419f82130b9a4cbc034832d06fe10041c0821b25ca548c16f839505ce143c0f480170a22022407381ad02024c04195944c82030cfc0808184835b192434284050b9a4cbc19f93d704ae17ac2f485af09fa09eca46839105023e8c7c98f8704460acc39d86e91f523c945be81ac842f0fdc56d4213806a00b4034420f8d8257542fb93ed3085082e04484c71a0a17ca103d39708c9057e0af842283a70c54361408f828a0d347ec808f064e0bac008416f86ba578c88a87c6816f154c2ee871080e7081c18f82d100e61b0419380b7001a042c4b28507197632fc370848712fd04a60b7905c816f0b4400681d5063e0b0c03982d1001a18dc094820722061fe488987432a960b542c881d306c61a1434d86c119ca02dc1c1420780e60b44006841500a104a636081fe811719bc6d3407385a200340ea82070c9a01cc59687f721fa0174076933e80e7081c518859b05a2003410380730bba178c0458807266a267a045c2d1001a075410386370b4a01444b28507261101ce168800d03aa081c09480730a0e158a039c2d1001a081c0ea859b082218dc261807300ba25940768807267e0b042ce881d155a022c3a2808705b104a63268637220204a43fb896d21fa300a039c2d1001a081c326933522c61a9c40e874d040e1934168800d00ba25940399220840f0b440068b9c840b194424392be8403364434c8d8c83ff0d0400841e586a613020e5c51713e104d60f28c1f0c3215da094c357063a04d2069c1b322460bfa003cc2d080e0ffc2e6853b06be003425481ff039645941de83a30986034c100801f269e54cc10282070376001cbae951518fe02f605e85431bf5001e1a696b90952192464c8007025217d42cd92ab0712082c096c655100e04b4b778af084174544335830926a65ddc99b4207831a5024511420586be31441b281bb075e045c0fb80871e15080629d833f0d86032c331820f2c02242a069c53b06be00340ff81cb2d72101c2e6853b26e645941de83b709525464006837b0bee17c440685af01a60bf413781e7057a15340c682ac83ff4594324853b053a0ee423141f79d7a3aec2a18ec0839714ec00684f9076e185c1af81f703961a8423183b9080e07fc361866300d107fe2fb880d2df6457a0fbc53b24e5072eb5c84a9001a14ec8b283bd11a2118c2e683b90396148432097e3227a04c409980a72a2a50d463d41eba0c21ad482a41e1859658040f182f9045a15b20c3c187172d013602684a483bf0a9cacd41cb87720be208ac1150391015e32480568393136ca4c41c58c920b7410d4171815214820a5c17313463db2010c86d004104be8fc881f23a1048e7ed934f1c19047e4f096ef13e5046e59c8527164904465608ac30a522b2a087caa90cde2bd42938ade81db14a489a40db8a56081a021c97100862c0c57b8aef0d2e2b12021c0db1602010c20a8ae481b703b406d8b0315de010c5728769268a2b74404841b21fa2bfc57b85dd180503b606d8b03169628fa06dc04315ca198c29e96a30d7e036c51f4043808603b45814043821e010c58081df15ed043e57b852b039a2b72021c0ed16061b0457b81cd15ba14ac4b8800d258a192499787cb0d3a1d443698043069a0d8c8938a3e81db2bdc283865115de03ae243867a81b70d343198ac5048e25c45e88aee816b07ac05a808881b30be411d856c81af0becbf140cfa0920362041cfed04c101f6361801080cf0d1c008405f868a004202ec58b06ae035a024c48f069100ee02e816902b635bc0058d5f02ce052c03e8083031e062c6b98d3100920af4140803b04c2130c02f8d6d07b220a4acc405f9ace35bc2f6805e8093033c0ff815b0016357c0c7805d02ce05840b4806704de0bf4310862d09f6098401dc0490075019e0ad800b1abe06346b580cf00ba05845d4816700ce00348af82f70246098c053821c819f01740b3815b1ace05846a382d105a635a46b0826f068101760ad805d1ac9019e9d3815680bb059c0ad8d670016357c0c683671ad5002e00581611a9e019c0cd805d0222002c0b381691bba370c6eb830511ce1c0437a811f0ff63bb2033c05d001605a46ee80611bc10176005815b1ad100ee6b78d6d0a8635ca005c00b02b6059c0b080670076)))) (q (q (ReplayFast.packedGroup 6 0x8c34280af004251e4351805d100e075c18e824926d2260a011c685015e1a8c02e864d03aa14a4355881d0e9a207c5f0919b004251e42ed914311aa1834245848d062220ec4038093016d00864b281d50d0a25b429480af28f225cc41b88330d46017400282450652259c12489710baa04bc04a4005804e0014010802b069a00cc25480230d7a06648834033800a00ac010834d23c600cc4358fdb098617dc2f995b507de56b411d936f00f24a6a019c1d50986000c224801f01b500ae36080268043001402e86c1000a075400180210be211a4013801f00560d3c4bf85a112f500ae4b685a112d1009e02e80048043001401080238b220d441aa896480431a1411c8005069a130c00181ff0c92008402e91e30b5e5354042951907d60f94250929a8043001402e85ab0d0a17b4a2a82b70a66000c0ff8011000a33c411c834d09861f4c35e861f0c96007c1e28021031e0684a0483af041a045c01382fd08324a6a010c5ed28aa130c2d583c5056e14cc0028cf104720d340118199032a2034b7d8c99024e0082011c4c3078a190c0028cf104720d340018685004606acb6f80dd052a009cb5484212c6d009e17982e902da025c281896d12d20e9c4b940238362526403c81411932008617e82ad242a071c2e682530291001600284c30892075401089af0a0e195c96f4005804200140ea84c30d8257fc283896d21960c7420c96f68043075400284c30a0e008486593f11f650086039815703aa141c00284c300421a6404c90908043008c36081c300e6055c32481d50a0e121c29280050986000c34280270a8200ac863926500725b3401985eb0042038c4b39275104a011c3db90c31bd224d488e8733081e0914b474033a7e217d4ad692a280571b0426181d5000a149428380270a8217bc23d90c7000a130c9f892952545009e86493f11f61008e001892500461644158800503aa130c2838165130e1b04865802100a9008e0ea800500462aac0b28986804707540018165130e076c0548978800b00140ea852d0cae1aac41086d12ef20752002c005135e000c49683630b220ac44bf944112d9008600180c2800b2e7436083630006164400f80210c86075400180a9000a24a44bd970d12d100162838651090e179c11785a1000a1edc23584410e720a3c493402180e60552001c00300461a14b5c807302ae4f5c19f91312a2a543417d849f02623a24a1880fe8007008c0ea802700421a14015957f019e029c06889af134201cc28381570c924f5c19f95ef00062ffc0578995141214240608283022617d4040807f24ca086c2d7803301e20d0a068c023019e029c010805103aa008422492d6814f008401185cf03aa009c13589911316141c075402b804600ac29180cf00d2008401180510b9e0754013833f2652164429b8487014e2644283867a814f121c8a1919b10425c145ce402b804600ac01397dd0042008c02881d5014e25e44bf865124ea466c3609329104212dc4c340a7804601a406793290b220d4405383651f61033e01195d500d1029e01080232baa112204cc4a7083244c2015c33f00d1008e0108261004200349eb833f265e008c9f884a70132513443680a70056106425740a78d0a0eba04cc00d004e008c010926527e21a14abf93ab018200ac00d864903662ebc0af4023804e008c05380992afe033c0db8a770371033e053801a8133029c011800d067e00847ce801b1f520264aea932906a2033a053c023004e003419f80210d0a546425484fd01a2029c0b08131037a03dc1d78fe881a355fcb948183075500ce0198184814f008c013800d067e034413f80a703da00cc9b28a7881a354649eb833f0d0a5bec8af943105ee1164ab48016814f003419f9329265e1b041b4886d0c39008e006833f27ae008c316849f2fc600349eb833f004e008c3168a09093e4cbc053944d034e0342053c027001a0cfc0734023804e003419f80d7059a040401180e7265e513405380d88047188419f93d70d0a11c401195d506c9040606b8621001a0cfc34281012a1a05848b88e888203009c00693d7067e12a497794312a324cbc426956901b31a14360860881af009c00693d7067e19243428a09043603640c6819301ae2e1cbf180ff895254649eb833f2a2a5434258930106d217d49d9838681b30cfc99786b301b2039e27e80030231036619f932906c90346997868510da0ebc53c94bb153d009e0139463067e003204cc5b9273d009e03981570a3e4f5a010c021004e01a60398156804f0034010d32f067e4f5c34280e7043a5ab4127824d0d820084013846f013217d406880d9059a1204057806929ea03fc00d976e81ff12a408040698a761572010c0e70d0a0874126824f065a4cbc19f8649004214ec472806908ee17bc2f4847b04fe390c0f480890a2204cc0a28c3d09f101a607380210a764cbc9678685043a093412796ad0d820d94628833f0aba0b3409e8f9c80431a1407396ad265e1b041b2833f0c9201a401086210cca04f40d6938326de306407f938906b64c84ab285f4835b50ec1ad8f98827b0cfca8c84a925de5f8c94195150b7d008601080e70d0a0874126824f065a0cfc9eb8649043602bc28f84fc80d3008434280e7043a0934127832d2d5a4cbc360836518a20cfc32485ef2a4e09fc0f493b7035a1014034821b054a) (q (ReplayFast.packedGroup 6 0xe6001898e8067000c429402b80062c5a013c0031371008e00183448043000c290400b800647aa003c9e10006279c9a28809236e277c00389db12461fbc4eb4007803e277c00189e90a52279c00389dd0c66002c4ed93510f9d002e001848f13ce14ec0ec89e523a2206c8c586cf13b2490403d8750800f000c4f489e721ce277a002c0670007001c360800b000a000c00687bd0c422034bf1800101c2083a001c005000e042c360801b229a16e430894430006050cbe18472800700140018007003616e41a086c100161a14010909728120ebc05293ed04aa05648ea926280430014003810b0036453430894430b721054360800305d60bcc2538f9b250a3fb47e9831d0bda141c39b89dc80170164003c005004e001c006864900161a8401080391f52008c25381188047002c0198477004e000c32d80070042008c2948005000600aa01cc0050042009c00180330cb60034324800b0d3a008c0038685285e513429483af023a00f47ce81a324e600ae0e590f91d350086002800b0046518c01380030066196c003811f21f23e52005c007004e00ac00589e305b5002e002802b04c2002c0118007004e000c34284390cb60ebc08e8117007a010c0d1927300721a640108a651b2100e67ea852d231d00ae00580070046009c0028033001a1a141d78117023a00f402181a30c9210143329409014a0cb4240886d005600e4174938326de011c105816b2b4607bc1d191870b3600ea023c6850d32016c5ed80c91f8a0692021cfb30d323eba01ec34d2e460d6201dc005025a195401e4039806600ac0058005001a1a141d78117023a5024052832d090221b43248007004e0bf434f80390076027c23e820a8077000c34285f10bee32b4426850f01f2032201cc00b000a00343428033075e045c08e80070d3e120417e802b0c92101443680270d32016c5ed84d31cde02d423e960c8057009c001802a8067008c0038038801700140068023000e00cc34c851f001600ec84b82e505d60bcc253813302623e6c7e986711fba010c01cc0390041010e002800d0c92008c00380270d0a2fac14e8043036e3ecc071835880870d945c58c3108ce45943e884c4801700cc28f86990046001c01380050006098400585290a5a278c500865b1b2100ce0118007004e0014001803304c2002c294852d13c6196cb088a011b1900ce0118007004e00cc7ea803981165bbc08740338d0a0014006848f0c86192400380270006196cb088beb179a051c17282f300ae004c0e4829d0272119c8b2837f0bd20692011c00322a20014003866b004600cc0e1803b007208f46c8403b80061a142174039800e00e4002869921f22b5a01cc005047a3632019cf2f000e001401080270006046c58c865b0162080487c40239e5e001c0028021004e000c0118173023600ae32d84772871008e79780070042009c00186850056046c011961124e60bd48df869901be32740be8f2480573cbc00380210a4e009c0e188dd23fe46fc56f400b8042001e0058f2f004e002c0158003000a001c01981c3095219ac8a8810f02e6149446e8aeb148646fc20d8ad70af24b44157834d16fd00ce00285470f82105c335400780060014013800b0056070ca8c85030a0e001c335915115d605cc019848f0e2a062c0c4886d172249cc56b4033800a05cc0a58f50800f141c281802b0386002c0138005001a12a4001866b22a25ae4575810f02e6237424781d9148646fc0718ad7000e15e496882fb055e0d3464c82aa8057002c013800500062d044fd80330056141c56596b9063a00e408d85430cb6010c23b810505f62c640de80b10076021c6a64043ae3a0602019c027000a00340058b410c921a149f8924b2a5a4dbc07b8acb063a00e408d88e507720322015cacb2d720c7409490808017009c005802b00664e7c9f892d9118a2afa019c0052d72009c005802b000600cc08889d70072010ca31934f1542146a021c0052d720034001802b0066275c01c8323064222a4456848f095254643428043029a048473881bd22e20eac082904d0bea298c870836704b2166c05880c51fea43740968589078d010e00280030d32147c09180b10a3500e660390888067123c18e835718165c442d6806c80570014095848f21ee2b0c1ab8c0b06d6022c3b181d921fa5e52005c0050066002c001802b1f2a079408f400b80665bbc013800b000a000c9a781cb15422b3a005c0052dde2bb4013800d0c921a14297800b27e2492ca9680f715b2032431091e680175bbc576852d15c20014b778aed0a5e000c019934f0072072c56c855b159e038c05892d1000e002caae4039adde2bb48ff80032dde1934b7a89de806700cc00180270a3e584456c8039000a009c001851f2c225464006864927e22ac41df89e3049200ccb778aed0f9e208436885e327e2000c0e580430ab62b8412285d50a0e180c2a5843b21b500e600280270006147cb08800d049200ccb77812103962b64021855b090a09142f185d510d100ceb778027000a000c28f9611042e00ae34b8004804f0014000946309f9008e00191bf119a05e2010c00500360b6a002c005082a008a002c021000a000c495402380460084001919c804700840018934804301a401180211739008e0028051015e1902010c069000a01440ea8021004603b40b7402392fe) (ReplayFast.packedGroup 6 0x94028406b80b60024324868703d2102413781ed29aa17d403586b306c6101402a81b280d706e43af8054804745f435c92cd0c4200248af82fd00b609bc0f685f30bf2008a033c66102a5012e02a80672a4d00fe0c7818d0d7d008e9fc85ae800701ec01081bb0816000c03d826101120ffcbcd845306be00fc7868f5b219243140a88023217a12c42168ec1011a37aa011d0c9036a3c347ad81bb01ee4fd40a8840b0712544c00b8ec1011a37ac24c8022807f000c13081b5037603dc03d803f0a863c1c26680872a2607da01fc2611eae3c2486093f520ce00fc29685250cd500fe0a7804b010e2ef475e870502c212c48b890b9206a00fc1e980f300d5022600189e30111000e0da81bb01ee130c0018f0f010e544c761408980ba434a03dc1b503760534003406b8446471a033c0a10439017e02f829f03c659ba02fc4310486087202cc363264d0156051844f2a4d014600380210155011e2158020808b3e9c5e6825b040d010e253912c807b124c060403b89220432017c02f06c100e60358fde806744640f3839f0c8a11740ee85c9059a124c1498126804f06d48cc86bf29321884013815d26de0c9c9c18cfd0111009e35f8621036a4664a4c8023a2be002200fc83d000d007610c82231ff5006613782fc80130034003c01d003e001c02f80590046006400481570c6e0b0c0ea8683004e0814028402783aa007401d852702ae0c7c00c8023008a010c19381ea800f0754003801d003e00ec0228687003200cc02886630086016429380270a06123c14b8047057e0b2c16680550d7e02b427d83a3026e23643a787932d46067c0d485910bce1324a32803d00723fe44a640558a7a0112013c1d5008e198c3438653063a16dc14b803905960b3488d829f004e18d498f87ff02b209c43ec824f0b2257d454d803c80670754003801d003e00ec02280190a0e19442958055007a01ec01386350066166cb2481f9008e0b141a7831d2c561d22019c01d03aa01ec01386350aa2007c01d852b0ca2141c019806700321a0c33987f90fee200c8ca87810da601641fe8487172a520c8e196af0fda0e940ba8177058e0cc436484d514b101ee00e801f0076001c283852b00aa5a2c01e40558ca2237c0138e430b361fcc67c87d90bfe5a92003c045000a075400e801f00760164293805b0032011c1a7831d03d6001c193401f808a007c02286870a12007402281cd063a073c29f802100aa014406280232d250156010805903aa130c28380550a4a032202ac1d500b200843714045803a024a021c35102f500760ea801d008a006406596a30086014200ec019038600744bb404580321644bd98351039a25a44b6823f2faa4d12021c6332f6625a4164896c800f016c03e81d50032025c021836301965a8c8498051069e011c003896d035e25a2021c591008648dc8ef970d102a4d1402a40438b220d44a258047000e176415886910c6607f415f8628803b15844b6401983aa0064061807b003a261c02181cd039e10cc4bc4019818600744c3807b0d0e006402180512b1e198c29c834d01a2073400f81cf0a1200844bc9105101e1de498f95df0a0601142cd80ad25564bc419b80c510ee2e9c108813481a314e4ac7868703b600ac23b82f505424922061c633008501ee4bd897f003a261c02180c300a2198c29386330a7a46644b2834d11a50076021864d00f625ec06b801d12f101ee021807b12f2441440490fd0cd2193435391d10bca201c2c8841b00a2141c32680430c664b0a03dc97f0a52010c03d89830c724904a38880900a243f48e88807077a034404b88ba80f75ea4068807a81af010c4bd85e30a5e1a9c40d86cf12fe465c940892501a3010cb6e87cf12f61a8c23b897f180617942c8805d289d033e16682cb076a0df424b40c98832420a05bd4a1000900ae55d80c91626146c05b8b1900560d5c5cf40c98056033c4f585d90192192405b8b190c6619641ab9281234e5b9440888070b761ccc02e911e819f03240158633016e2c64721859b26ce33da064ca91016e2c6401586330c8a4d6c407881d0d1a16c452840c1859a2e1a05bcb0f005602dc13580c116162c44061c487045e1ed43d08587172a21f44d840c1816e14fc06040b78d0e00ac26186630a7a5a8c02086330fca000c588834d1576146c32992f513d6030c5858509018a2a4400689cb0d1e203c3a2874d016e2dcc18640c58a7a198c343848f052e16141dc83b720f2119a061c02b0c66235a060cabb005618cc135848716221d243fc87f7100246543c086d107ea08bc58540b7858259ca05ac05d1fb102c60588f1b14d23c72058c0b121d2134486c40b194d24bb203bc54300ed0206a89808102c2144a04ed0b31fb2382c9a780fd04da030404e8d270439023e78f808f21a2064c7ec408f81620034324848f011e12ea058c1d5028a43b47ec819521e2150caae90e4815f0a7c01040a9892612442b2821c814f51dc010409f9b122e4c6c7409980b60462018c02d006203ba001c00303a5025e001817080fb000c03e405f8006017a04ac003050d024e0018e248117000c28540858006182a03cc0031d0901ce0018b9a80db000c952406980063ca2033c00310a1017600186c280b7000c1a34059800626b202ac0031265011e00189748087000c4c2403d800626f201dc0031339))) (q (ReplayFast.packedGroup 6 0x20200bc00b004a189c00b8019004230e4600817f19aa01445e440198032002c00a8011056a06640cd82a880331a1c0058015002e0ad48df805d095254642fb952d1236041c90040178d0e189c005802518a20d945fc8c2b02fe33140288bba8017002c00b81628017009400c800b00422f32005c011002e002c23280808033005c0058011004a00645e6805d08a9006600880170016017428040178016005400d800d0022009434381590216005c2018401076a0064239805309c2017c04f85f52b56124c7c04019801a100c20083b5002a00440128fa7179a0114038803500d1005e00a801b001a042c3438649004a00847d38bcd008a004c19d93412ada4994066804d097d002e00a801b004a0aec15a800b0d0e005c010833b1799005e0088015001a0ad400581590d0e0ae401281cf0806100406983b526ee0064a13400b802a52a400b8c5100163e72013c02525de07cc031836c802b016c0088025004e3e9c41e88bf003600541af825f0041009e0088009004a01f4bf18687059a0b2c0ef81bf015e087200bc02506ca314464140118b9a172c01280170022009c014827100123144b5c80c7005a00ae00485cd0b961024000970105f900a602d80270052173401281bf005601fc081810526de00342fa82f70f2215cc21880208057009c00b8025001a5f8c316802b0c62492cb5c84a905ee1b5470c402b801a5f8c31086bf00f900a607e92d4804f005c0128027005220f400d9555036d00a602d8027802e00442e685cb004a093c138800918a2006c0db86bf004e02fc3108409179a0bf4010936f039e039200bc5cd0b960094014800d0c9200ac1268017003600cc7d3883d04ce011c063806b006b3f142fa4033849e00342e685cb004a09b484b8bcd0d66008405481c5039e01d42c2800f2ff600ea00bc02b049e09340068649005217342e580252d72031c019840904ca0bf400b862d059a00d49f88999016500d63168025097500ce2e585cd004a003401596b9018e00b6bf182f706b606fc00bc2cd049e172c01080cf00be54b400b402b80520d8c006802500b60014359802b107a06fcb5c84a900421e442bd80332a5a1b52015c05b25aa026c9b793868053017400285cd0b961822008c0110b9a172c012805d0052000435f800d0c42016c136840919065ae417e4029802201740128f9d21265ae42548021001a46648af82f70af619249f882cd0596029c36a84bd005207c41c9836880230044868802500425f0c7ae4025805a003401282e100821924015849f0eda086a015c043001a0094175807d1f5a1acc0134025805a010402184a7001a127c012802b0d0e042c02b811900820034012849f00561a1c02b80430d72129c01685e9021100ae0068041093e0094016805d02c6015c7d64025806a0104010802d008601740158047004a012a015c03500ba0104010802d008602147d6808b285a5dbc006861b0c4251e404582f30262010458380e9005600ec20e8049043900d6310861b001a01040988021005a010c02981cf29323f840d986b306c600e47d68055000900b6006804102c2546425482fb22e20eac039802100de127c2588035005a07d42fb85c90bea16142d795a100ba19940334073810a0102024c56500b5010e00d80432a1a05848b88041093e00340de82fb026212c403785c90bee01cc01a805f0b0a016c358807c80870084020c0412a1a0232020c0412d9a0034324808f1f4e31641728097021600047ec808b00b600bc024949900865b0ca939340812f02d4047c161001a010404780930d0e06f417d8485101a03dc21b840108060ed418086b30cc652640dd409380ba2032047c16122e2023c17d8080811f05840068687101a1ac417d8485086e100c067830080830104046cfa70026316400682e50c9200040d9813729320454047804900b90106009804102c20bec254848f22e20034b5c808d20be01f434386632d4646642388c0d03260cca046c00d0c920b941a4808180ba17da020c6310026003413094990376020417d835f05f60b94179816122e2016c045804104f20d94359824f049a0a0c02b4081a932020485582fb1e9e42c4780813f214d0226010809c810f31441b28fb280f71a1c1384077895254641d5816100a101d632480570436033c25e4055807a034c02f952700aa102441a407381720354185406b8042029c05d8282806300d401840418e1a00540208051adf201a2020c5f71d9a41bca428076805712c403a81d100dd005608580731e5e042c0158353002900ae319810b009600ac92a880f0ef22b0c44b804100ba577c2cd80b68097042c039804b16822ccc0288b4b0ed201048df8b1e80a304ac29d8769163d005603992bb002a4d12025c073268a20248db91330096309c95d404b80e6098435b9345101246dc50591bf143a070c57e8a0515d900963498fec8047002424083af022e457a00fc0192fc5003e34380090c92003c330969d003e016c03c95e1080a06cc01182fd059a01ec2d3804b0a6a0142011c64905c64edc204838509a6487a00fc009003e457a007c0090c921a1c007915f0c42001c202883c803f120400f400f8012008c343805b00d6488c17e82cd090206cc03d8279004a028404380e500fe003ca6a4087839e014203dc43d07720bfa012c1b3244609e42fa80a101f6) (q (ReplayFast.packedGroup 5 0x31448698ec321960184787400b80120004005805d000a003c0068fd918ce54ec04382b5033a092c91194a104e214040f683ef2ad20252006c00b00ba3f64005805d001e003400280090c920004043953b244652840f481ed29aa19946338404801f0014a278086801b002c20c805d0b3e3eb4000800d279601a2006cfd900da51ba005c00900021a1c00d800d00420ebc240811d022e014c005953b08fe000c94a800e80170024000848100a6006c08586870016016c04c84190045002e004800d0002008424080530d0e0ebc08b8125023a192420281cf00360044005808315a21acc0ac807b03c200aa008c009001a00040108687075e04743248405039e006c085802309ae4dbcb7586b31f5900363438001087e00044368687001219241d780a50902101408e8663001a106400584ae801b1a1c00083af023a006c7e88e911faa0184771400b80361064034800e800700842138a7880030094005800d0c92000400184010726124497e82ee8007004c00080150016003400c8017002200940018365032e064c0ac8ff9007a097cb5c841d076a007c02f40038026000400a800b001a12a4a8c8019002200940018c5102b24664b5c8403084245740f996010039000e008801700020bd4005800d2a3200a40018027076a0f04a3c83be8053004400b80130002108410e4027802a002c0068011004a000c1da801d0062078c03b80792df609e2001c0010016005400884031ff2056497e81990322492c001401d8002002c0068017004a0ed401b80f514f201949f840138026004400b800105ea0054005800d0952546400c8025003a09ec01880fd075653d410493f502b61cd200ec01700020054009801100160034012801d00f2009c02882cd053e0872013c0150016003401280110002004c00e8079002e087414f8033032600f200ec2e92df209e2009c00b001a00542548019004a5bec0f99601290a00043248017005e0b3a000c00b001a005400880250052000427e827b2df6457c0108621216200b401a86b880030084014801500160034254801904ae0094009813b00025ae40448c7f03e658940198193006a3a8c013836d003a211c142809129d20aca01ac00b005a042c01294850bde02f2019c00b005a5ae40008015001a009435f871b0c42007a016c019004a0d946288e268053002c00b8c768033005c00a827100160094a8c84a9001a00a42018401076a00641d5807702ce457a00cc00b001a005c00a802900220ad413c801903c606f42ca815b007900a6005800d0022005415a9519002e09c40128c7704f207b4ab480192496025200cc015056a002c07b810500b2) (ReplayFast.packedGroup 3 0xe0024000800b03120014343803f031e062ca8c84a92d7221b4a0486210cc619840c693f107860834006816105fa5f8c02d826f23d207b41d785af0bea000c0278873016228e2006c001000a502400584a9007e1984106951910da198c1e193f1031a5ae40c5818f031200248b8928f001a016c19c8187040628e2006c00b000a06f40829171000200fc33086212d7212a4a8c8687001217d41d785af022e191a002c00b000a05a4a96805d09690016002809300150016006805d00090036005818f00010016000800b0312062c002818d23d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39330 : (runProg 6 (evenMask 217) (s39330,get4 s39330 0) p39330).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5964 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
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
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [48] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 46] [60] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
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
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h60 h64 h78 h79 h91 h93 h96 h106 h109 h112 h118 h119 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39330 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3863,(R Z7584 u46 46),(R u1 Z4 1)⟩,⟨Z941,(R Z5131 u112 112),Z941,Z941⟩,⟨(R u117 Z1903 117),(R Z6156 u46 46),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2918 57),Z6875,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z170 68),Z4220,(R Z7726 u64 64),(R u68 Z170 68)⟩,⟨Z1129,(R Z5316 u91 91),Z1129,Z1129⟩,⟨(R u120 Z2072 120),Z6418,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7064 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4629 u109 109),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1340,(R Z5497 u91 91),Z1340,Z1340⟩,⟨Z2241,Z6630,Z2241,Z2241⟩,⟨Z3424,(R (R Z7253 u30 30) u46 46),Z3424,Z3424⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R (R (R Z4819 u78 78) u93 93) u112 112),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u65 Z1698 65),(R Z5796 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z6781 u16 16),Z2623,Z2623⟩,⟨Z3647,(R Z7420 u16 16),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3885,(R Z7642 u64 64),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R Z5177 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1955,Z6222,Z1955,Z1955⟩,⟨(R u121 Z2938 121),(R Z6907 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4293,(R (R Z7750 u30 30) u46 46),(R u65 Z213 65)⟩,⟨Z1169,(R Z5356 u112 112),Z1169,Z1169⟩,⟨(R u106 Z2171 106),Z6482,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3209 u118 118),(R Z7108 u30 30),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4752 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u60 (R u32 Z1412 32) 60),(R Z5537 u93 93),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6690 u46 46),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3496,(R Z7291 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4868 u78 78) u109 109),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1761,(R Z5914 u30 30),Z1761,Z1761⟩,⟨(R u60 Z2675 60),(R Z6805 u64 64),(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3719,(R (R Z7446 u16 16) u30 30),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4006 u78 78),(R Z7672 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1027 53),(R Z5220 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1984,(R Z6302 u16 16),Z1984,Z1984⟩,⟨(R u121 (R u106 Z2978 106) 121),(R Z6967 u46 46),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4366 u91 91),Z7782,(R Z276 u78 78)⟩,⟨(R u57 Z1239 57),(R (R (R Z5423 u91 91) u93 93) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2188 106),(R Z6533 u30 30),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u120 Z3292 120),Z7142,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4775 u78 78),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨(R (R (R Z1547 u78 78) u93 93) u96 96),(R (R Z5571 u93 93) u112 112),(R (R (R Z1547 u78 78) u93 93) u96 96),(R (R (R Z1547 u78 78) u93 93) u96 96)⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6727 u46 46),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3563,Z7348,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z814 1),(R Z4903 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,Z6006,Z1814,Z1814⟩,⟨(R u53 Z2735 53),(R Z6828 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3759,(R Z7469 u16 16),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4126,(R Z7694 u30 30),(R u4 Z153 4)⟩,⟨(R Z1101 u30 30),(R Z5260 u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2026 u119 119),(R Z6340 u16 16),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u121 Z3036 121),(R Z7008 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z323,(R Z4486 u112 112),(R Z7837 u46 46),Z323⟩,⟨Z1317,(R (R Z5473 u91 91) u109 109),Z1317,Z1317⟩,⟨Z2222,Z6570,Z2222,Z2222⟩,⟨Z3359,(R Z7197 u16 16),Z3359,Z3359⟩⟩,⟨⟨(R u68 Z583 68),(R Z4797 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1571,(R Z5692 u112 112),Z1571,Z1571⟩,⟨Z2560,Z6750,Z2560,Z2560⟩,⟨Z3613,(R Z7384 u46 46),Z3613,Z3613⟩⟩,⟨⟨Z890,(R (R Z5095 u91 91) u112 112),Z890,Z890⟩,⟨(R u68 Z1851 68),Z6066,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2819 53),(R Z6845 u30 30),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3805,(R Z7502 u30 30),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R (R Z7593 u30 30) u46 46),(R u1 Z9 1)⟩,⟨(R Z964 u91 91),(R Z5158 u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1919 u109 109),(R Z6174 u16 16),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2926 57),(R Z6879 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z174 68),Z4234,(R Z7731 u64 64),(R u68 Z174 68)⟩,⟨Z1137,(R Z5321 u91 91),Z1137,Z1137⟩,⟨(R u57 Z2097 57),(R Z6434 u46 46),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3158,(R Z7073 u16 16),Z3158,Z3158⟩⟩,⟨⟨Z384,(R Z4654 u112 112),Z384,Z384⟩,⟨Z1358,(R Z5508 u91 91),Z1358,Z1358⟩,⟨(R u60 Z2259 60),Z6646,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3430,Z7260,Z3430,Z3430⟩⟩,⟨⟨(R u79 Z732 79),(R Z4840 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1712,Z5802,Z1712,Z1712⟩,⟨Z2647,(R Z6787 u16 16),Z2647,Z2647⟩,⟨Z3674,(R Z7428 u16 16),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3982 u78 78),(R Z7646 u30 30),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),Z5185,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1963,(R Z6253 u30 30),Z1963,Z1963⟩,⟨(R u121 Z2942 121),(R Z6928 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z225,(R (R Z4313 u91 91) u93 93),(R (R Z7758 u30 30) u64 64),Z225⟩,⟨(R Z1179 u119 119),Z5388,(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨(R u106 Z2176 106),(R Z6493 u30 30),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z3233 u64 64),(R Z7124 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z440,(R Z4757 u78 78),Z440,Z440⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5552 u93 93) u112 112),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2404,Z6702,Z2404,Z2404⟩,⟨Z3503,(R Z7301 u16 16),Z3503,Z3503⟩⟩,⟨⟨(R u79 Z748 79),(R Z4875 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1787,Z5964,Z1787,Z1787⟩,⟨(R u120 Z2699 120),Z6813,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3726,(R (R Z7450 u16 16) u30 30),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4027 u78 78),Z7679,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),(R Z5226 u93 93),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2001,(R (R Z6310 u16 16) u30 30),Z2001,Z2001⟩,⟨(R u121 (R u106 Z2982 106) 121),(R Z6978 u46 46),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z281,(R Z4386 u93 93),Z7788,Z281⟩,⟨(R u57 Z1254 57),(R (R Z5429 u91 91) u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2194,(R Z6538 u30 30),Z2194,Z2194⟩,⟨Z3323,(R Z7157 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R Z543 u91 91),(R Z4779 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R (R Z1551 u78 78) u93 93),(R Z5656 u112 112),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z6734,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3572,(R Z7353 u30 30),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z845 65),(R Z5065 u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1818,(R Z6016 u46 46),Z1818,Z1818⟩,⟨(R u117 Z2749 117),Z6832,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3763,(R (R Z7473 u16 16) u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4154,(R Z7701 u46 46),(R u4 Z157 4)⟩,⟨Z1107,(R Z5278 u112 112),Z1107,Z1107⟩,⟨Z2030,Z6354,Z2030,Z2030⟩,⟨(R u60 Z3060 60),(R Z7021 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u4 Z335 4),Z4520,(R Z7843 u46 46),(R u4 Z335 4)⟩,⟨Z1325,(R Z5479 u91 91),Z1325,Z1325⟩,⟨Z2226,(R Z6586 u46 46),Z2226,Z2226⟩,⟨Z3382,(R Z7223 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4802 u78 78) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5720,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2581,(R Z6754 u30 30),Z2581,Z2581⟩,⟨Z3619,(R Z7392 u46 46),Z3619,Z3619⟩⟩,⟨⟨Z901,(R Z5101 u91 91),Z901,Z901⟩,⟨(R u68 Z1859 68),(R Z6086 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2902 120),(R Z6852 u46 46),(R u120 Z2902 120),(R u120 Z2902 120)⟩,⟨Z3830,(R Z7518 u46 46),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R Z7601 u46 46),(R u1 Z14 1)⟩,⟨(R Z969 u91 91),Z5164,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1945 u46 46),(R Z6193 u30 30),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2930 121),Z6884,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4258 u93 93),(R Z7736 u30 30),(R u1 Z186 1)⟩,⟨Z1156,(R Z5328 u93 93),Z1156,Z1156⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6453 u30 30),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7078 u16 16) u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4686,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1367,(R (R Z5525 u93 93) u112 112),Z1367,Z1367⟩,⟨(R u106 Z2272 106),Z6662,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3455,(R Z7271 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z736 79),(R Z4848 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R Z1738 u42 42),(R (R Z5821 u109 109) u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2660 u119 119),(R (R Z6792 u16 16) u64 64),(R Z2660 u119 119),(R Z2660 u119 119)⟩,⟨Z3683,(R (R Z7433 u16 16) u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3988 u78 78),(R Z7650 u30 30),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R Z5201 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1973 u118 118),Z6270,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2946,(R Z6941 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z248,(R Z4326 u91 91),(R (R Z7763 u30 30) u46 46),Z248⟩,⟨(R u32 Z1184 32),(R Z5398 u112 112),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u106 Z2180 106),Z6506,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3243,(R Z7132 u30 30),Z3243,Z3243⟩⟩,⟨⟨(R u106 Z476 106),(R Z4763 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1459,(R Z5558 u93 93),Z1459,Z1459⟩,⟨Z2412,Z6714,Z2412,Z2412⟩,⟨Z3528,(R (R Z7306 u16 16) u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4883 u78 78) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1796,Z5982,Z1796,Z1796⟩,⟨(R u53 Z2721 53),(R Z6819 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3733,(R Z7458 u16 16),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4041 u78 78),(R Z7686 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5230 u93 93),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2008,(R Z6326 u16 16),Z2008,Z2008⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z6988 u46 46),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z304,(R Z4401 u93 93),(R (R Z7793 u46 46) u64 64),Z304⟩,⟨Z1288,(R (R Z5447 u91 91) u112 112),Z1288,Z1288⟩,⟨Z2207,(R Z6550 u30 30),Z2207,Z2207⟩,⟨Z3337,(R Z7166 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4785 u78 78) u93 93),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1555 32),Z5675,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6739,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3578,(R Z7359 u30 30),Z3578,Z3578⟩⟩,⟨⟨Z859,(R Z5080 u109 109),Z859,Z859⟩,⟨(R u4 Z1828 4),Z6030,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2758 53),Z6836,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3780,(R (R Z7479 u16 16) u46 46),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4182,(R Z7711 u64 64),(R u68 Z162 68)⟩,⟨Z1114,(R Z5290 u109 109),Z1114,Z1114⟩,⟨Z2052,Z6370,Z2052,Z2052⟩,⟨(R u60 Z3072 60),(R Z7031 u46 46),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u4 Z347 4),Z4546,(R (R Z7850 u46 46) u64 64),(R u4 Z347 4)⟩,⟨Z1330,(R (R Z5483 u91 91) u109 109),Z1330,Z1330⟩,⟨Z2233,Z6602,Z2233,Z2233⟩,⟨Z3390,(R Z7237 u64 64),Z3390,Z3390⟩⟩,⟨⟨Z606,(R (R Z4807 u78 78) u91 91),Z606,Z606⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z5727 u109 109),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2601,(R Z6760 u46 46),Z2601,Z2601⟩,⟨Z3633,(R (R Z7401 u16 16) u30 30),Z3633,Z3633⟩⟩,⟨⟨Z913,(R (R Z5107 u93 93) u109 109),Z913,Z913⟩,⟨(R u68 Z1864 68),(R Z6100 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u120 (R (R Z2906 u118 118) u119 119) 120),(R Z6859 u46 46),(R u120 (R (R Z2906 u118 118) u119 119) 120),(R u120 (R (R Z2906 u118 118) u119 119) 120)⟩,⟨Z3839,(R (R Z7530 u30 30) u64 64),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3881,(R (R Z7629 u46 46) u64 64),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R Z5170 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1950 u46 46),Z6210,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2934 121),(R Z6897 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4282 u109 109),(R (R Z7740 u30 30) u64 64),(R u65 Z206 65)⟩,⟨Z1161,(R (R Z5333 u93 93) u112 112),Z1161,Z1161⟩,⟨(R u106 Z2164 106),Z6466,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3200,Z7087,Z3200,Z3200⟩⟩,⟨⟨(R u65 Z421 65),Z4702,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u60 Z1398 60),(R Z5531 u93 93),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R Z2319 u46 46),Z6678,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3489,(R Z7282 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z740 79),(R Z4853 u78 78),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u106 Z1749 106),(R Z5845 u112 112),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2665 u119 119),Z6798,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3691,(R Z7441 u16 16),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z3992 u78 78) u91 91),(R Z7659 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5213 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1977,(R Z6280 u46 46),Z1977,Z1977⟩,⟨(R u57 Z2951 57),(R (R Z6945 u16 16) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z258,(R Z4346 u91 91),Z7771,Z258⟩,⟨(R u120 Z1221 120),Z5417,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u106 Z2184 106),Z6526,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R Z3258 u119 119),(R (R Z7136 u30 30) u64 64),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4769 u78 78) u91 91),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R Z1471 u30 30),(R (R Z5565 u93 93) u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2444,Z6720,Z2444,Z2444⟩,⟨Z3540,(R Z7333 u30 30),Z3540,Z3540⟩⟩,⟨⟨(R u79 Z756 79),(R Z4892 u78 78),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1803,Z5994,Z1803,Z1803⟩,⟨(R u53 Z2728 53),Z6824,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3739,(R (R Z7464 u16 16) u46 46),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4046 u78 78),(R Z7690 u30 30),(R u4 Z144 4)⟩,⟨Z1088,(R Z5251 u112 112),Z1088,Z1088⟩,⟨Z2016,(R (R Z6336 u16 16) u46 46),Z2016,Z2016⟩,⟨(R u57 Z3012 57),(R (R Z6997 u30 30) u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4414 u93 93),(R Z7823 u46 46),(R u79 Z315 79)⟩,⟨Z1312,(R (R Z5456 u91 91) u109 109),Z1312,Z1312⟩,⟨Z2217,(R Z6558 u30 30),Z2217,Z2217⟩,⟨Z3352,(R Z7184 u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4791 u78 78) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1562 32),(R Z5681 u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6745,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3593,(R Z7366 u46 46),Z3593,Z3593⟩⟩,⟨⟨Z882,(R Z5090 u91 91),Z882,Z882⟩,⟨(R u4 Z1836 4),Z6050,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2762 53),(R Z6841 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3789,(R (R (R Z7485 u16 16) u46 46) u64 64),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4196 u91 91),(R Z7719 u46 46),(R u68 Z166 68)⟩,⟨(R Z1125 u118 118),Z5301,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2060,Z6402,Z2060,Z2060⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7038 u16 16),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4604,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1336,(R (R Z5489 u91 91) u112 112),Z1336,Z1336⟩,⟨Z2237,Z6618,Z2237,Z2237⟩,⟨Z3417,(R Z7247 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4814 u78 78) u93 93),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u1 Z1672 1),(R Z5736 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2609 u118 118),(R Z6764 u16 16),(R Z2609 u118 118),(R Z2609 u118 118)⟩,⟨Z3641,(R (R Z7410 u16 16) u64 64),Z3641,Z3641⟩⟩,⟨⟨Z917,(R Z5113 u93 93),Z917,Z917⟩,⟨(R u53 Z1877 53),Z6136,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u120 (R Z2911 u118 118) 120),Z6869,(R u120 (R Z2911 u118 118) 120),(R u120 (R Z2911 u118 118) 120)⟩,⟨Z3859,(R Z7568 u30 30),Z3859,Z3859⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3864,(R Z7587 u64 64),(R u1 Z5 1)⟩,⟨Z942,Z5136,Z942,Z942⟩,⟨(R u117 Z1907 117),Z6158,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2920 57),Z6876,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4222 u109 109),(R Z7727 u46 46),(R u68 Z171 68)⟩,⟨Z1134,(R Z5318 u91 91),Z1134,Z1134⟩,⟨(R Z2078 u112 112),Z6422,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7067 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4642 u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1346,(R Z5498 u91 91),Z1346,Z1346⟩,⟨Z2242,Z6634,Z2242,Z2242⟩,⟨Z3425,(R Z7254 u30 30),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4820 u78 78) u93 93),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1700 65),(R Z5797 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,(R Z6782 u16 16),Z2634,Z2634⟩,⟨Z3649,(R Z7421 u16 16),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3886,(R Z7643 u30 30),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z5178,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1957,Z6226,Z1957,Z1957⟩,⟨(R u121 Z2939 121),(R Z6916 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z214 65),Z4294,(R Z7751 u30 30),(R u65 Z214 65)⟩,⟨Z1172,Z5364,Z1172,Z1172⟩,⟨(R u106 Z2173 106),Z6486,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3211,(R Z7114 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4753 u78 78) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z5540 u93 93),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z2401,(R Z6694 u46 46),Z2401,Z2401⟩,⟨Z3498,(R Z7296 u16 16),Z3498,Z3498⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4869 u78 78) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1765,Z5954,Z1765,Z1765⟩,⟨(R u60 Z2681 60),Z6806,(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3721,(R (R Z7447 u16 16) u30 30),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4008 u78 78),(R Z7674 u46 46),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1030 53),(R Z5221 u91 91),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1986,(R Z6305 u16 16),Z1986,Z1986⟩,⟨(R u121 Z2979 121),(R Z6970 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z277,(R Z4367 u91 91),(R Z7783 u46 46),Z277⟩,⟨(R u57 Z1242 57),(R (R (R Z5424 u91 91) u93 93) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R Z6534 u30 30),Z2189,Z2189⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7144 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z523,(R (R Z4776 u78 78) u109 109),Z523,Z523⟩,⟨(R (R Z1548 u93 93) u96 96),(R Z5576 u93 93),(R (R Z1548 u93 93) u96 96),(R (R Z1548 u93 93) u96 96)⟩,⟨Z2459,Z6728,Z2459,Z2459⟩,⟨Z3564,(R Z7349 u46 46),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z823 1),(R Z5058 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1815,Z6010,Z1815,Z1815⟩,⟨(R u53 Z2736 53),(R Z6829 u30 30),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3760,(R (R Z7470 u16 16) u46 46),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4130 u91 91),(R Z7695 u30 30),(R u4 Z154 4)⟩,⟨Z1103,(R Z5261 u112 112),Z1103,Z1103⟩,⟨(R Z2027 u119 119),(R Z6342 u16 16),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u121 Z3037 121),(R Z7015 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 Z327 79),Z4490,(R Z7838 u46 46),(R u79 Z327 79)⟩,⟨Z1319,(R (R Z5474 u91 91) u112 112),Z1319,Z1319⟩,⟨Z2223,Z6574,Z2223,Z2223⟩,⟨Z3373,(R (R Z7198 u16 16) u46 46),Z3373,Z3373⟩⟩,⟨⟨(R u68 Z586 68),(R Z4798 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u79 Z1599 79),(R Z5717 u109 109),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2575,Z6751,Z2575,Z2575⟩,⟨Z3614,(R Z7387 u64 64),Z3614,Z3614⟩⟩,⟨⟨Z895,(R Z5096 u91 91),Z895,Z895⟩,⟨(R u68 Z1853 68),Z6070,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2820 53),(R Z6846 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3806,(R Z7508 u46 46),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3874,(R Z7594 u30 30),(R u1 Z10 1)⟩,⟨Z966,Z5159,Z966,Z966⟩,⟨Z1924,Z6178,Z1924,Z1924⟩,⟨(R u57 Z2927 57),(R (R Z6880 u46 46) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z175,Z4246,(R Z7732 u64 64),Z175⟩,⟨Z1146,(R Z5322 u91 91),Z1146,Z1146⟩,⟨(R u57 Z2100 57),Z6442,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7074 u16 16),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z387,(R Z4666 u112 112),Z387,Z387⟩,⟨Z1363,(R Z5521 u93 93),Z1363,Z1363⟩,⟨(R u60 Z2261 60),(R Z6652 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3445,(R Z7261 u46 46),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z733 79),(R (R Z4841 u78 78) u109 109),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1734 u42 42),Z5805,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2648,(R Z6788 u16 16),Z2648,Z2648⟩,⟨Z3675,(R Z7429 u16 16),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3984 u78 78),(R Z7647 u30 30),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),Z5192,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1965,Z6260,Z1965,Z1965⟩,⟨(R u121 Z2943 121),(R Z6934 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z228,(R (R Z4314 u91 91) u93 93),(R (R Z7759 u30 30) u46 46),Z228⟩,⟨(R Z1180 u119 119),Z5389,(R Z1180 u119 119),(R Z1180 u119 119)⟩,⟨(R u106 Z2177 106),(R Z6494 u30 30),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3234 u64 64),(R Z7127 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z461,(R Z4759 u78 78),Z461,Z461⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5553 u93 93),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2406,(R Z6706 u64 64),Z2406,Z2406⟩,⟨Z3505,(R Z7302 u16 16),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1788,Z5966,Z1788,Z1788⟩,⟨(R u120 Z2704 120),(R Z6814 u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3727,(R (R Z7451 u16 16) u30 30),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4028 u78 78),(R Z7681 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1053 117),(R (R Z5227 u93 93) u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2004,(R Z6314 u16 16),Z2004,Z2004⟩,⟨Z2999,(R Z6981 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z291,(R (R Z4390 u93 93) u109 109),(R Z7790 u64 64),Z291⟩,⟨(R u121 Z1270 121),(R (R Z5430 u91 91) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2195,(R Z6541 u30 30),Z2195,Z2195⟩,⟨Z3325,(R Z7159 u46 46),Z3325,Z3325⟩⟩,⟨⟨Z546,(R Z4782 u78 78),Z546,Z546⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5672 u109 109),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R (R Z2479 u16 16) u64 64),Z6736,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3574,(R Z7356 u30 30),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z849 65),Z5067,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1822 4),Z6018,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2750 117),Z6833,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3764,(R Z7474 u16 16),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4158 u109 109),Z7702,(R u4 Z158 4)⟩,⟨Z1108,Z5283,Z1108,Z1108⟩,⟨Z2032,Z6358,Z2032,Z2032⟩,⟨(R u60 Z3062 60),(R Z7023 u46 46),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4522 u109 109),(R Z7844 u46 46),(R u4 Z340 4)⟩,⟨Z1326,(R Z5480 u91 91),Z1326,Z1326⟩,⟨Z2228,(R Z6588 u46 46),Z2228,Z2228⟩,⟨Z3384,(R Z7226 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4804 u78 78) u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5723,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2582,Z6755,Z2582,Z2582⟩,⟨Z3620,(R (R Z7394 u46 46) u64 64),Z3620,Z3620⟩⟩,⟨⟨Z905,(R Z5103 u93 93),Z905,Z905⟩,⟨(R u68 Z1860 68),Z6090,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u120 Z2903 120),Z6853,(R u120 Z2903 120),(R u120 Z2903 120)⟩,⟨Z3833,(R Z7521 u64 64),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R Z7604 u64 64),(R u1 Z15 1)⟩,⟨Z970,(R (R Z5165 u109 109) u112 112),Z970,Z970⟩,⟨(R Z1946 u46 46),(R Z6194 u30 30),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2931 121),Z6888,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z192 1),Z4266,(R (R Z7737 u30 30) u46 46),(R u1 Z192 1)⟩,⟨Z1157,(R Z5329 u93 93),Z1157,Z1157⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6454 u30 30),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7079 u16 16),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u1 Z405 1),Z4690,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1394,(R Z5526 u93 93),Z1394,Z1394⟩,⟨(R (R Z2293 u112 112) u124 124),Z6664,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨Z3456,(R Z7274 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z737 79),(R Z4850 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u106 Z1743 106),(R (R Z5822 u109 109) u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2661 u119 119),Z6794,(R Z2661 u119 119),(R Z2661 u119 119)⟩,⟨Z3684,(R (R Z7434 u16 16) u30 30),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3989 u78 78) u91 91),(R (R Z7651 u30 30) u64 64),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R (R Z5208 u91 91) u93 93),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1974 u118 118),Z6272,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R (R Z6942 u16 16) u46 46),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z249,(R Z4334 u91 91),(R (R (R Z7765 u30 30) u46 46) u64 64),Z249⟩,⟨(R Z1205 u56 56),(R Z5401 u112 112),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u106 Z2181 106),Z6510,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3244,(R (R Z7133 u30 30) u46 46),Z3244,Z3244⟩⟩,⟨⟨(R u106 Z482 106),(R Z4766 u78 78),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1464,(R (R (R Z5559 u93 93) u109 109) u112 112),Z1464,Z1464⟩,⟨Z2413,(R Z6716 u16 16),Z2413,Z2413⟩,⟨Z3531,(R Z7310 u30 30),Z3531,Z3531⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4884 u78 78) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1797,Z5986,Z1797,Z1797⟩,⟨(R u53 Z2722 53),Z6820,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3735,(R (R Z7460 u16 16) u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4043 u78 78),(R Z7687 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5233 u93 93),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2010,(R Z6330 u16 16),Z2010,Z2010⟩,⟨(R u60 (R u57 Z3003 57) 60),(R Z6991 u64 64),(R u60 (R u57 Z3003 57) 60),(R u60 (R u57 Z3003 57) 60)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4402 u93 93),(R Z7795 u64 64),(R Z306 u15 15)⟩,⟨Z1302,(R Z5448 u91 91),Z1302,Z1302⟩,⟨Z2210,(R (R Z6553 u30 30) u46 46),Z2210,Z2210⟩,⟨Z3339,(R Z7167 u46 46),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z560 4),(R Z4787 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1557 32),Z5678,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6742,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3579,(R Z7360 u30 30),Z3579,Z3579⟩⟩,⟨⟨Z864,(R Z5081 u112 112),Z864,Z864⟩,⟨(R u4 Z1831 4),Z6034,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2759 53),Z6837,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3784,(R (R Z7482 u16 16) u64 64),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4186,Z7713,(R u68 Z163 68)⟩,⟨Z1116,(R Z5291 u109 109),Z1116,Z1116⟩,⟨(R Z2053 u56 56),Z6374,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u60 Z3073 60) u64 64),(R (R Z7033 u46 46) u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4590 u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1331,(R (R Z5486 u91 91) u109 109),Z1331,Z1331⟩,⟨Z2234,Z6606,Z2234,Z2234⟩,⟨Z3412,(R Z7238 u30 30),Z3412,Z3412⟩⟩,⟨⟨Z609,(R (R Z4808 u78 78) u91 91),Z609,Z609⟩,⟨Z1659,(R Z5731 u109 109),Z1659,Z1659⟩,⟨Z2602,Z6761,Z2602,Z2602⟩,⟨Z3635,(R (R Z7407 u16 16) u46 46),Z3635,Z3635⟩⟩,⟨⟨Z914,(R (R Z5108 u93 93) u112 112),Z914,Z914⟩,⟨Z1865,(R Z6110 u16 16),Z1865,Z1865⟩,⟨(R u120 (R (R Z2907 u118 118) u119 119) 120),Z6864,(R u120 (R (R Z2907 u118 118) u119 119) 120),(R u120 (R (R Z2907 u118 118) u119 119) 120)⟩,⟨Z3840,(R Z7535 u46 46),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R Z7631 u64 64),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R Z5171 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1951,Z6212,Z1951,Z1951⟩,⟨(R u121 Z2935 121),(R Z6900 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4286 u112 112),(R Z7743 u30 30),(R u65 Z207 65)⟩,⟨Z1163,(R Z5335 u93 93),Z1163,Z1163⟩,⟨(R u106 Z2166 106),Z6470,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3205 u118 118),Z7098,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨(R u65 Z422 65),Z4706,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1399 32),(R Z5533 u93 93),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2320 u46 46),Z6682,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3491,(R Z7283 u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z741 79),(R Z4854 u78 78),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1750,(R Z5852 u112 112),Z1750,Z1750⟩,⟨Z2666,Z6801,Z2666,Z2666⟩,⟨Z3696,(R (R Z7443 u16 16) u64 64),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z3993 u78 78) u93 93),Z7662,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R (R Z5214 u91 91) u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1978,Z6282,Z1978,Z1978⟩,⟨(R u57 Z2953 57),(R Z6955 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z264,(R Z4362 u91 91),(R Z7772 u46 46),Z264⟩,⟨(R u120 Z1224 120),(R (R Z5419 u91 91) u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u106 Z2185 106),(R Z6529 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z3259 u119 119),Z7139,(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4770 u78 78) u93 93),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1472 u30 30),(R (R Z5566 u93 93) u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u79 Z2445 79),(R Z6721 u30 30),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3545,(R Z7339 u46 46),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z757 79),(R Z4893 u78 78),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1805,Z5996,Z1805,Z1805⟩,⟨(R u53 Z2729 53),(R Z6825 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3741,(R Z7465 u16 16),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4047 u78 78),(R Z7691 u30 30),(R u4 Z145 4)⟩,⟨Z1095,Z5256,Z1095,Z1095⟩,⟨Z2018,(R Z6337 u16 16),Z2018,Z2018⟩,⟨(R u57 Z3013 57),(R Z6998 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u79 Z316 79),(R Z4416 u93 93),Z7824,(R u79 Z316 79)⟩,⟨(R Z1313 u30 30),(R (R Z5457 u91 91) u112 112),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2219,(R Z6561 u30 30),Z2219,Z2219⟩,⟨Z3353,(R Z7189 u16 16),Z3353,Z3353⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4792 u78 78) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1564,(R Z5686 u109 109),Z1564,Z1564⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6746,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3594,Z7367,Z3594,Z3594⟩⟩,⟨⟨Z885,(R Z5091 u91 91),Z885,Z885⟩,⟨(R u4 Z1837 4),Z6054,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2763 53),(R Z6842 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3792,(R (R Z7487 u16 16) u64 64),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4198 u93 93),(R Z7722 u64 64),(R u68 Z167 68)⟩,⟨(R Z1126 u118 118),Z5305,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u120 Z2062 120),Z6406,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7049 u46 46),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),Z4614,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1337,(R (R Z5492 u91 91) u112 112),Z1337,Z1337⟩,⟨Z2238,Z6622,Z2238,Z2238⟩,⟨Z3418,(R Z7248 u30 30),Z3418,Z3418⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4815 u78 78) u93 93),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1680,(R Z5737 u112 112),Z1680,Z1680⟩,⟨(R Z2611 u118 118),(R Z6769 u30 30),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3642,(R (R Z7413 u16 16) u30 30),Z3642,Z3642⟩⟩,⟨⟨Z935,(R Z5114 u93 93),Z935,Z935⟩,⟨(R u53 Z1879 53),Z6138,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2914 57),(R Z6870 u46 46),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3860,(R Z7574 u46 46),Z3860,Z3860⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R Z7588 u30 30),(R u1 Z7 1)⟩,⟨Z944,Z5142,Z944,Z944⟩,⟨(R u117 Z1909 117),(R Z6166 u64 64),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2921 57),(R Z6877 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4226 u112 112),(R Z7728 u46 46),(R u68 Z172 68)⟩,⟨Z1135,(R (R Z5319 u91 91) u109 109),Z1135,Z1135⟩,⟨Z2083,Z6426,Z2083,Z2083⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7071 u16 16),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4650 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1347,(R Z5501 u91 91),Z1347,Z1347⟩,⟨Z2247,(R Z6638 u46 46),Z2247,Z2247⟩,⟨Z3427,(R (R Z7256 u30 30) u64 64),Z3427,Z3427⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4824 u78 78) u93 93),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),(R Z5800 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,(R (R Z6783 u16 16) u30 30),Z2635,Z2635⟩,⟨Z3651,(R (R Z7422 u16 16) u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z3978 u78 78),(R Z7644 u30 30),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z5181,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1959,(R Z6234 u16 16),Z1959,Z1959⟩,⟨(R u121 Z2940 121),Z6919,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z218 65),Z4306,(R (R Z7753 u30 30) u64 64),(R u65 Z218 65)⟩,⟨(R Z1177 u119 119),(R Z5382 u109 109),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u106 Z2174 106),(R Z6490 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨Z3231,(R Z7117 u64 64),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4754 u78 78) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5541 u93 93),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2402,(R (R Z6698 u46 46) u64 64),Z2402,Z2402⟩,⟨Z3500,(R (R Z7297 u16 16) u30 30),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z746 79),(R Z4871 u78 78),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1776,Z5958,Z1776,Z1776⟩,⟨(R u120 Z2693 120),(R Z6808 u30 30),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3722,(R (R Z7448 u16 16) u30 30),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4016 u78 78),(R Z7677 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5223 u93 93),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1995,(R Z6306 u16 16),Z1995,Z1995⟩,⟨(R u121 (R u106 Z2980 106) 121),(R Z6972 u30 30),(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4374 u93 93),Z7784,(R Z279 u78 78)⟩,⟨(R u57 Z1248 57),(R (R Z5425 u91 91) u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2190,(R Z6536 u30 30),Z2190,Z2190⟩,⟨Z3317,(R Z7148 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4777 u78 78) u112 112),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R (R Z1549 u78 78) u93 93) u96 96),(R Z5579 u93 93),(R (R (R Z1549 u78 78) u93 93) u96 96),(R (R (R Z1549 u78 78) u93 93) u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6730 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3566,Z7350,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z840 65),(R Z5059 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1816,Z6012,Z1816,Z1816⟩,⟨(R u117 Z2747 117),Z6830,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3761,(R Z7471 u16 16),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4134 u93 93),(R (R Z7696 u30 30) u64 64),(R u4 Z155 4)⟩,⟨Z1104,Z5267,Z1104,Z1104⟩,⟨(R Z2028 u119 119),(R (R Z6346 u16 16) u64 64),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u121 Z3039 121),Z7017,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z330,Z4493,(R (R Z7839 u46 46) u64 64),Z330⟩,⟨Z1320,(R Z5475 u91 91),Z1320,Z1320⟩,⟨Z2224,Z6578,Z2224,Z2224⟩,⟨Z3375,(R (R Z7201 u16 16) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4799 u78 78) u91 91) u93 93),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R (R Z1601 u91 91) u93 93) u96 96),(R Z5718 u112 112),(R (R (R Z1601 u91 91) u93 93) u96 96),(R (R (R Z1601 u91 91) u93 93) u96 96)⟩,⟨Z2576,Z6752,Z2576,Z2576⟩,⟨Z3615,(R Z7388 u46 46),Z3615,Z3615⟩⟩,⟨⟨Z897,(R Z5097 u91 91),Z897,Z897⟩,⟨(R u68 Z1854 68),Z6074,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2821 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3809,(R Z7511 u64 64),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3875,(R Z7595 u30 30),(R u1 Z12 1)⟩,⟨(R Z967 u91 91),Z5160,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1937,Z6182,Z1937,Z1937⟩,⟨(R u57 Z2928 57),(R Z6882 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z176 1),Z4250,(R Z7733 u30 30),(R u1 Z176 1)⟩,⟨Z1151,(R Z5325 u91 91),Z1151,Z1151⟩,⟨(R u57 Z2102 57),(R Z6446 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7076 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4673,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1364,(R Z5523 u93 93),Z1364,Z1364⟩,⟨(R Z2264 u42 42),Z6654,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3446,Z7262,Z3446,Z3446⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z4842 u78 78) u112 112),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1735,(R (R Z5817 u109 109) u112 112),Z1735,Z1735⟩,⟨Z2649,(R (R Z6789 u16 16) u46 46),Z2649,Z2649⟩,⟨Z3677,(R (R Z7430 u16 16) u46 46),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3986 u78 78),(R (R Z7648 u30 30) u46 46),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z5193 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1968,Z6262,Z1968,Z1968⟩,⟨(R u121 Z2944 121),(R (R Z6936 u16 16) u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z242,(R (R Z4315 u91 91) u93 93),(R Z7760 u30 30),Z242⟩,⟨(R Z1181 u119 119),(R (R Z5390 u109 109) u112 112),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R u106 Z2178 106),Z6498,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z3235 u64 64),(R Z7128 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4760 u78 78) u109 109),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5554 u93 93),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2407,(R Z6708 u64 64),Z2407,Z2407⟩,⟨Z3506,(R (R Z7303 u16 16) u46 46),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4881 u78 78) u109 109),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1789,(R Z5970 u16 16),Z1789,Z1789⟩,⟨(R u120 Z2705 120),(R Z6817 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3729,(R (R (R Z7452 u16 16) u30 30) u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4029 u78 78),(R Z7682 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1056 117),(R (R Z5228 u93 93) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2005,(R Z6318 u16 16),Z2005,Z2005⟩,⟨(R u60 (R u57 Z3000 57) 60),(R Z6982 u30 30),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨(R Z302 u15 15),(R (R Z4394 u93 93) u112 112),(R Z7791 u46 46),(R Z302 u15 15)⟩,⟨(R u121 Z1271 121),(R Z5445 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,(R Z6545 u30 30),Z2196,Z2196⟩,⟨Z3327,(R Z7162 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u4 Z548 4),(R Z4783 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1553,(R Z5673 u112 112),Z1553,Z1553⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6737,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3575,(R Z7357 u30 30),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z851 65),Z5071,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1825 4),Z6022,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2751 117),Z6834,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3775,(R (R Z7475 u16 16) u46 46),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4166,(R Z7704 u64 64),(R u68 Z160 68)⟩,⟨Z1110,Z5284,Z1110,Z1110⟩,⟨Z2035,(R Z6361 u30 30),Z2035,Z2035⟩,⟨(R u60 Z3066 60),(R Z7026 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4526 u112 112),(R (R Z7845 u46 46) u64 64),(R u4 Z341 4)⟩,⟨Z1328,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1328,Z1328⟩,⟨Z2230,Z6594,Z2230,Z2230⟩,⟨Z3385,(R Z7228 u30 30),Z3385,Z3385⟩⟩,⟨⟨Z595,(R (R (R Z4805 u78 78) u91 91) u109 109),Z595,Z595⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z5724,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2585,Z6758,Z2585,Z2585⟩,⟨Z3625,(R Z7396 u64 64),Z3625,Z3625⟩⟩,⟨⟨Z908,(R Z5104 u93 93),Z908,Z908⟩,⟨(R u68 Z1862 68),Z6094,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2904 120),(R Z6855 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩,⟨Z3835,(R Z7522 u30 30),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R Z7619 u46 46),(R u1 Z16 1)⟩,⟨(R u4 Z973 4),(R Z5166 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1948 u46 46),Z6202,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2932 121),Z6890,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z193 1),Z4270,(R Z7738 u30 30),(R u1 Z193 1)⟩,⟨Z1158,(R Z5331 u93 93),Z1158,Z1158⟩,⟨(R u121 Z2123 121),(R Z6456 u30 30),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3196,(R (R Z7081 u16 16) u64 64),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z415 65),Z4692,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1395 32),(R Z5527 u93 93),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2316 u46 46),Z6666,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3458,(R Z7277 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z4851 u78 78) u109 109),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1744,(R Z5826 u109 109),Z1744,Z1744⟩,⟨(R Z2662 u119 119),Z6795,(R Z2662 u119 119),(R Z2662 u119 119)⟩,⟨Z3686,(R Z7439 u16 16),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3990 u78 78) u91 91),Z7655,(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R Z5210 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1975 u118 118),Z6274,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z6943 u16 16),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨Z250,(R (R Z4338 u91 91) u109 109),(R (R Z7767 u30 30) u64 64),Z250⟩,⟨(R u120 Z1212 120),(R Z5402 u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u106 Z2182 106),Z6512,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3247,(R Z7134 u30 30),Z3247,Z3247⟩⟩,⟨⟨(R Z487 u78 78),(R Z4767 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1469 u30 30),(R (R Z5561 u93 93) u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2415,Z6718,Z2415,Z2415⟩,⟨Z3534,Z7323,Z3534,Z3534⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4887 u78 78) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1799,(R Z5989 u30 30),Z1799,Z1799⟩,⟨(R u53 Z2724 53),Z6822,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3737,(R Z7462 u16 16),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4044 u78 78),(R Z7688 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1070 u93 93),(R Z5234 u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2012,(R Z6332 u16 16),Z2012,Z2012⟩,⟨(R u57 Z3010 57),(R Z6992 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z309 79),(R Z4403 u93 93),Z7797,(R u79 Z309 79)⟩,⟨(R Z1310 u30 30),(R Z5452 u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2212,(R (R Z6556 u30 30) u46 46),Z2212,Z2212⟩,⟨Z3341,(R (R Z7169 u46 46) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z561 4),(R Z4788 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1558 32),Z5679,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6743,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3589,(R (R Z7361 u30 30) u64 64),Z3589,Z3589⟩⟩,⟨⟨Z871,Z5087,Z871,Z871⟩,⟨(R u4 Z1833 4),Z6038,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2760 53),(R Z6838 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3786,(R (R Z7483 u16 16) u46 46),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4190,(R Z7714 u46 46),(R u68 Z164 68)⟩,⟨Z1119,(R Z5296 u112 112),Z1119,Z1119⟩,⟨(R Z2055 u56 56),Z6390,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7035 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4594 u112 112),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1334,(R (R Z5487 u91 91) u109 109),Z1334,Z1334⟩,⟨Z2235,Z6610,Z2235,Z2235⟩,⟨Z3413,Z7243,Z3413,Z3413⟩⟩,⟨⟨Z618,(R (R Z4811 u78 78) u91 91),Z618,Z618⟩,⟨(R u1 Z1663 1),(R Z5732 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2607 u118 118),Z6762,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3637,(R Z7408 u16 16),Z3637,Z3637⟩⟩,⟨⟨Z915,(R Z5109 u93 93),Z915,Z915⟩,⟨Z1871,(R Z6129 u30 30),Z1871,Z1871⟩,⟨(R u120 (R (R Z2908 u118 118) u119 119) 120),(R Z6865 u46 46),(R u120 (R (R Z2908 u118 118) u119 119) 120),(R u120 (R (R Z2908 u118 118) u119 119) 120)⟩,⟨Z3854,(R Z7561 u46 46),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R Z7633 u30 30),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R Z5172 u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1952,Z6214,Z1952,Z1952⟩,⟨(R u121 Z2936 121),(R Z6902 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4290,(R (R Z7747 u30 30) u64 64),(R u65 Z208 65)⟩,⟨Z1166,(R Z5338 u93 93),Z1166,Z1166⟩,⟨(R u106 Z2167 106),Z6474,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3206 u118 118),(R Z7103 u46 46),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u65 Z424 65),Z4730,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R (R Z5534 u93 93) u109 109),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨Z2321,(R Z6686 u64 64),Z2321,Z2321⟩,⟨Z3493,(R Z7287 u46 46),Z3493,Z3493⟩⟩,⟨⟨(R u79 Z742 79),(R Z4857 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u106 Z1752 106),Z5862,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u60 Z2668 60),(R Z6802 u46 46),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3716,(R (R Z7444 u16 16) u30 30),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z3995 u78 78) u93 93),(R Z7666 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1018,(R (R Z5215 u91 91) u112 112),Z1018,Z1018⟩,⟨Z1981,(R Z6294 u16 16),Z1981,Z1981⟩,⟨(R u57 Z2955 57),(R Z6958 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z270,(R Z4364 u91 91),Z7773,Z270⟩,⟨(R Z1229 u96 96),(R (R Z5420 u91 91) u93 93),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u106 Z2186 106),(R Z6530 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z3261 u119 119),Z7140,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z517,(R Z4772 u78 78),Z517,Z517⟩,⟨Z1473,(R (R Z5567 u93 93) u112 112),Z1473,Z1473⟩,⟨(R u79 Z2446 79),Z6722,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3546,(R Z7342 u64 64),Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4896 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1808,Z5998,Z1808,Z1808⟩,⟨(R u53 Z2731 53),Z6826,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3756,(R (R Z7467 u16 16) u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4048 u78 78),(R Z7692 u30 30),(R u4 Z149 4)⟩,⟨(R Z1098 u30 30),Z5257,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2021,(R Z6338 u16 16),Z2021,Z2021⟩,⟨(R u57 Z3014 57),(R (R Z7000 u30 30) u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u79 Z321 79),(R Z4418 u93 93),(R Z7827 u46 46),(R u79 Z321 79)⟩,⟨Z1315,(R Z5458 u91 91),Z1315,Z1315⟩,⟨Z2220,(R Z6562 u30 30),Z2220,Z2220⟩,⟨Z3355,(R Z7191 u16 16),Z3355,Z3355⟩⟩,⟨⟨(R u68 Z580 68),(R Z4793 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1566,(R Z5688 u112 112),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6747 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3595,(R Z7369 u64 64),Z3595,Z3595⟩⟩,⟨⟨Z887,(R Z5093 u91 91),Z887,Z887⟩,⟨(R u4 Z1838 4),Z6058,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2817 53),(R Z6843 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3801,(R (R Z7488 u16 16) u64 64),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4206,(R Z7723 u46 46),(R u68 Z168 68)⟩,⟨(R Z1127 u118 118),Z5312,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 Z2066 120),(R Z6409 u30 30),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7052 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4622 u109 109) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1338,(R (R Z5493 u91 91) u112 112),Z1338,Z1338⟩,⟨Z2239,(R Z6626 u64 64),Z2239,Z2239⟩,⟨Z3420,(R Z7250 u30 30),Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R (R Z4817 u78 78) u93 93),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R u65 Z1689 65),(R (R Z5789 u109 109) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,(R Z6775 u46 46),Z2613,Z2613⟩,⟨Z3644,(R Z7418 u16 16),Z3644,Z3644⟩⟩,⟨⟨Z938,Z5129,Z938,Z938⟩,⟨(R u53 Z1885 53),Z6142,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2916 57),(R Z6873 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3861,(R Z7577 u64 64),Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R Z7592 u30 30),(R u1 Z8 1)⟩,⟨Z956,(R Z5157 u109 109),Z956,Z956⟩,⟨(R u117 Z1913 117),Z6170,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2922 57),(R Z6878 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z173 68),Z4230,(R (R Z7729 u46 46) u64 64),(R u68 Z173 68)⟩,⟨Z1136,(R (R Z5320 u91 91) u112 112),Z1136,Z1136⟩,⟨(R u57 Z2095 57),Z6428,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7072 u16 16) u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4652 u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1349,(R Z5502 u91 91),Z1349,Z1349⟩,⟨(R u60 Z2248 60),Z6642,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3428,Z7259,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4825 u78 78) u93 93),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1706,(R Z5801 u112 112),Z1706,Z1706⟩,⟨Z2639,(R Z6784 u16 16),Z2639,Z2639⟩,⟨Z3671,(R (R Z7424 u16 16) u30 30),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z3980 u78 78),(R Z7645 u30 30),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),Z5182,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1961,Z6246,Z1961,Z1961⟩,⟨(R u121 Z2941 121),Z6923,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z219 65),Z4310,(R (R Z7755 u30 30) u46 46),(R u65 Z219 65)⟩,⟨(R Z1178 u119 119),(R Z5383 u112 112),(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u106 Z2175 106),(R Z6492 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R Z3232 u64 64),(R Z7118 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z436,(R Z4756 u78 78),Z436,Z436⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5551 u93 93) u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2403,(R (R Z6700 u46 46) u64 64),Z2403,Z2403⟩,⟨Z3501,(R Z7298 u16 16),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z747 79),(R Z4874 u78 78),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1782,Z5962,Z1782,Z1782⟩,⟨(R u120 Z2698 120),Z6809,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3725,(R (R (R Z7449 u16 16) u30 30) u46 46),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4018 u78 78) u109 109),(R Z7678 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5224 u93 93),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1998,(R (R Z6309 u16 16) u30 30),Z1998,Z1998⟩,⟨(R u121 Z2981 121),Z6976,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4378 u93 93),(R Z7787 u46 46),(R Z280 u78 78)⟩,⟨(R u57 Z1253 57),(R (R Z5426 u91 91) u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2193,(R Z6537 u30 30),Z2193,Z2193⟩,⟨Z3319,(R Z7151 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z532 79),(R Z4778 u78 78),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R (R (R Z1550 u78 78) u93 93) u96 96),(R Z5580 u93 93),(R (R (R Z1550 u78 78) u93 93) u96 96),(R (R (R Z1550 u78 78) u93 93) u96 96)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6731,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3570,(R Z7352 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z843 65),Z5064,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1817,(R Z6014 u46 46),Z1817,Z1817⟩,⟨(R u117 Z2748 117),Z6831,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3762,(R Z7472 u16 16),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4146,Z7700,(R u4 Z156 4)⟩,⟨Z1105,(R Z5277 u109 109),Z1105,Z1105⟩,⟨(R Z2029 u119 119),(R (R Z6348 u16 16) u64 64),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7020,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨Z334,Z4518,(R Z7841 u64 64),Z334⟩,⟨Z1322,(R Z5476 u91 91),Z1322,Z1322⟩,⟨Z2225,Z6580,Z2225,Z2225⟩,⟨Z3376,(R Z7217 u30 30),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4801 u78 78) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1611 32),Z5719,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2579,Z6753,Z2579,Z2579⟩,⟨Z3616,(R Z7391 u64 64),Z3616,Z3616⟩⟩,⟨⟨Z899,(R Z5100 u91 91),Z899,Z899⟩,⟨(R u68 Z1857 68),Z6078,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2822 53),Z6851,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3823,Z7517,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3876,(R (R Z7596 u30 30) u64 64),(R u1 Z13 1)⟩,⟨(R Z968 u91 91),Z5163,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1940,Z6186,Z1940,Z1940⟩,⟨(R u57 Z2929 57),(R Z6883 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4254 u91 91),(R Z7735 u30 30),(R u1 Z180 1)⟩,⟨Z1153,(R Z5326 u91 91),Z1153,Z1153⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6450,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7077 u16 16),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4674,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1366,(R (R Z5524 u93 93) u109 109),Z1366,Z1366⟩,⟨(R u106 Z2270 106),(R Z6658 u46 46),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3451,(R Z7264 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z735 79),(R Z4847 u78 78),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R Z1736 u42 42),(R (R Z5818 u109 109) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2659,(R Z6790 u16 16),Z2659,Z2659⟩,⟨Z3680,(R Z7431 u16 16),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3987 u78 78),(R Z7649 u30 30),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R Z5194 u93 93),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1971 u118 118),Z6266,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2945 121),(R Z6940 u16 16),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z244,(R Z4322 u91 91),(R (R Z7762 u30 30) u64 64),Z244⟩,⟨Z1182,(R Z5396 u109 109),Z1182,Z1182⟩,⟨(R u106 Z2179 106),Z6502,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3237,(R Z7131 u30 30),Z3237,Z3237⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4761 u78 78) u112 112),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5557 u93 93),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2409,(R Z6710 u64 64),Z2409,Z2409⟩,⟨Z3527,(R Z7304 u16 16),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4882 u78 78) u109 109),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1790,Z5978,Z1790,Z1790⟩,⟨(R Z2716 u124 124),Z6818,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3732,(R (R Z7457 u16 16) u46 46),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4032 u78 78),(R (R Z7684 u46 46) u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1059 117),(R Z5229 u93 93),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2007,(R Z6322 u16 16),Z2007,Z2007⟩,⟨(R u60 (R u57 Z3001 57) 60),Z6985,(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4398 u93 93),(R Z7792 u46 46),(R Z303 u15 15)⟩,⟨(R (R Z1282 u91 91) u93 93),(R (R Z5446 u91 91) u109 109),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2198,(R Z6549 u30 30),Z2198,Z2198⟩,⟨Z3331,(R Z7163 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4784 u78 78) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1554 32),Z5674,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2507,(R Z6738 u30 30),Z2507,Z2507⟩,⟨Z3577,(R (R Z7358 u30 30) u46 46),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z854 65),(R Z5073 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1827 4),(R Z6026 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R (R (R u117 Z2752 117) u118 118) u119 119),(R Z6835 u46 46),(R (R (R u117 Z2752 117) u118 118) u119 119),(R (R (R u117 Z2752 117) u118 118) u119 119)⟩,⟨Z3778,(R (R Z7478 u16 16) u64 64),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4169,(R Z7708 u46 46),(R u68 Z161 68)⟩,⟨Z1113,(R (R Z5285 u109 109) u112 112),Z1113,Z1113⟩,⟨Z2039,(R Z6362 u30 30),Z2039,Z2039⟩,⟨(R u60 Z3068 60),(R Z7030 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u4 Z346 4),Z4530,(R Z7847 u64 64),(R u4 Z346 4)⟩,⟨Z1329,(R (R Z5482 u91 91) u109 109),Z1329,Z1329⟩,⟨Z2232,(R Z6598 u64 64),Z2232,Z2232⟩,⟨Z3386,(R Z7234 u46 46),Z3386,Z3386⟩⟩,⟨⟨Z599,(R (R (R Z4806 u78 78) u91 91) u112 112),Z599,Z599⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R Z5725 u109 109) u112 112),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2600,Z6759,Z2600,Z2600⟩,⟨Z3632,(R Z7398 u16 16),Z3632,Z3632⟩⟩,⟨⟨Z911,(R Z5106 u93 93),Z911,Z911⟩,⟨(R u68 Z1863 68),(R Z6098 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u120 Z2905 120),Z6858,(R u120 Z2905 120),(R u120 Z2905 120)⟩,⟨Z3837,(R Z7525 u30 30),Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R Z7622 u64 64),(R u1 Z17 1)⟩,⟨(R u4 Z976 4),(R Z5167 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1949 u46 46),Z6206,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2933 121),Z6892,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4278,(R Z7739 u30 30),(R u65 Z202 65)⟩,⟨Z1160,(R (R Z5332 u93 93) u109 109),Z1160,Z1160⟩,⟨(R u121 Z2125 121),Z6462,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3197,(R Z7085 u30 30),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z418 65),Z4701,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1396,(R Z5530 u93 93),Z1396,Z1396⟩,⟨(R Z2318 u46 46),(R Z6674 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3488,(R Z7279 u46 46),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4852 u78 78) u112 112),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u106 Z1746 106),(R Z5841 u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2663,(R Z6796 u30 30),Z2663,Z2663⟩,⟨Z3689,(R (R Z7440 u16 16) u46 46),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3991 u78 78) u91 91),(R Z7656 u46 46),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R Z5211 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1976 u118 118),(R Z6278 u46 46),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z6944 u16 16),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z251,(R (R Z4342 u91 91) u112 112),(R (R Z7768 u30 30) u64 64),Z251⟩,⟨(R u120 Z1218 120),Z5407,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u106 Z2183 106),(R Z6518 u46 46),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3256,(R Z7135 u30 30),Z3256,Z3256⟩⟩,⟨⟨Z493,(R Z4768 u78 78),Z493,Z493⟩,⟨(R Z1470 u30 30),(R (R Z5564 u93 93) u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2418,Z6719,Z2418,Z2418⟩,⟨Z3538,(R Z7328 u46 46),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4888 u78 78) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1802,(R Z5990 u30 30),Z1802,Z1802⟩,⟨(R u53 Z2725 53),Z6823,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3738,(R Z7463 u16 16),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4045 u78 78),(R Z7689 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1076,Z5249,Z1076,Z1076⟩,⟨Z2014,(R (R Z6334 u16 16) u46 46),Z2014,Z2014⟩,⟨(R u57 Z3011 57),(R Z6996 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z310,(R Z4404 u93 93),(R Z7822 u64 64),Z310⟩,⟨(R Z1311 u30 30),(R Z5453 u91 91),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2216,(R Z6557 u30 30),Z2216,Z2216⟩,⟨Z3351,(R Z7171 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z566 4),(R Z4790 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1560 32),(R (R Z5680 u109 109) u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6744 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3591,Z7365,Z3591,Z3591⟩⟩,⟨⟨Z877,(R (R Z5088 u91 91) u93 93),Z877,Z877⟩,⟨(R u4 Z1834 4),(R Z6042 u16 16),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2761 53),(R Z6839 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3787,(R (R Z7484 u16 16) u46 46),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4194 u91 91),(R Z7717 u64 64),(R u68 Z165 68)⟩,⟨(R Z1124 u118 118),(R Z5297 u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u120 Z2059 120),(R Z6398 u64 64),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7036 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4598,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1335,(R (R Z5488 u91 91) u112 112),Z1335,Z1335⟩,⟨Z2236,(R Z6614 u46 46),Z2236,Z2236⟩,⟨Z3415,(R Z7244 u46 46),Z3415,Z3415⟩⟩,⟨⟨Z619,(R (R Z4812 u78 78) u91 91),Z619,Z619⟩,⟨(R u1 Z1668 1),(R Z5733 u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2608 u118 118),(R Z6763 u64 64),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3639,(R Z7409 u16 16),Z3639,Z3639⟩⟩,⟨⟨Z916,(R Z5110 u93 93),Z916,Z916⟩,⟨(R u53 Z1874 53),(R Z6130 u30 30),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R (R Z2909 u118 118) u119 119) 120),(R Z6868 u64 64),(R u120 (R (R Z2909 u118 118) u119 119) 120),(R u120 (R (R Z2909 u118 118) u119 119) 120)⟩,⟨Z3858,(R Z7562 u46 46),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R Z7639 u46 46),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R Z5176 u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1954,(R Z6218 u46 46),Z1954,Z1954⟩,⟨(R u121 Z2937 121),Z6904,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4291,(R Z7749 u30 30),(R u65 Z212 65)⟩,⟨Z1167,(R Z5339 u93 93),Z1167,Z1167⟩,⟨(R u106 Z2169 106),(R Z6478 u46 46),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3208 u118 118),(R Z7106 u64 64),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4751 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R Z5535 u93 93) u112 112),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R u106 Z2391 106),(R Z6688 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3495,(R (R Z7289 u46 46) u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z743 79),(R Z4858 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u106 Z1755 106),Z5868,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2669,Z6804,Z2669,Z2669⟩,⟨Z3718,(R (R Z7445 u16 16) u30 30),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z3996 u78 78) u93 93),(R Z7669 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R Z5216 u91 91),Z1023,Z1023⟩,⟨Z1982,(R Z6298 u16 16),Z1982,Z1982⟩,⟨(R u121 Z2977 121),(R Z6961 u30 30),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4365 u91 91),(R Z7778 u46 46),(R Z275 u78 78)⟩,⟨Z1235,(R (R Z5422 u91 91) u93 93),Z1235,Z1235⟩,⟨(R u106 Z2187 106),(R Z6531 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R Z3263 u119 119),(R Z7141 u46 46),(R Z3263 u119 119),(R Z3263 u119 119)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4773 u78 78),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1544,(R (R Z5570 u93 93) u112 112),Z1544,Z1544⟩,⟨(R u79 Z2447 79),Z6726,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3550,(R Z7343 u30 30),Z3550,Z3550⟩⟩,⟨⟨Z811,(R Z4897 u78 78),Z811,Z811⟩,⟨Z1813,Z6002,Z1813,Z1813⟩,⟨(R u53 Z2732 53),Z6827,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3758,(R Z7468 u16 16),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4122,(R (R Z7693 u30 30) u46 46),(R u4 Z152 4)⟩,⟨(R Z1100 u30 30),Z5259,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2024 u119 119),(R Z6339 u16 16),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u57 Z3015 57),(R Z7005 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u79 Z322 79),Z4470,(R Z7831 u64 64),(R u79 Z322 79)⟩,⟨Z1316,(R Z5463 u91 91),Z1316,Z1316⟩,⟨Z2221,(R (R Z6568 u30 30) u64 64),Z2221,Z2221⟩,⟨Z3357,(R (R Z7192 u16 16) u30 30),Z3357,Z3357⟩⟩,⟨⟨(R u68 Z581 68),(R Z4794 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1568,(R Z5691 u112 112),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6748,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3596,(R Z7373 u46 46),Z3596,Z3596⟩⟩,⟨⟨Z888,(R (R Z5094 u91 91) u109 109),Z888,Z888⟩,⟨(R u68 Z1848 68),(R Z6061 u30 30),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2818 53),(R (R Z6844 u30 30) u46 46),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3803,(R Z7500 u64 64),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4210,Z7724,(R u68 Z169 68)⟩,⟨(R Z1128 u118 118),(R (R Z5313 u91 91) u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u120 Z2068 120),(R Z6410 u30 30),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7053 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4626 u109 109),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1339,(R Z5494 u91 91),Z1339,Z1339⟩,⟨Z2240,(R Z6628 u64 64),Z2240,Z2240⟩,⟨Z3422,(R Z7252 u30 30),Z3422,Z3422⟩⟩,⟨⟨Z657,(R (R (R Z4818 u78 78) u93 93) u109 109),Z657,Z657⟩,⟨(R u65 Z1692 65),(R Z5795 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R Z6778 u64 64),Z2620,Z2620⟩,⟨Z3645,(R (R Z7419 u16 16) u46 46),Z3645,Z3645⟩⟩,⟨⟨Z940,(R Z5130 u109 109),Z940,Z940⟩,⟨(R u117 Z1900 117),(R Z6154 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2917 57),(R Z6874 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3862,(R Z7578 u30 30),Z3862,Z3862⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39330 ok39330)
