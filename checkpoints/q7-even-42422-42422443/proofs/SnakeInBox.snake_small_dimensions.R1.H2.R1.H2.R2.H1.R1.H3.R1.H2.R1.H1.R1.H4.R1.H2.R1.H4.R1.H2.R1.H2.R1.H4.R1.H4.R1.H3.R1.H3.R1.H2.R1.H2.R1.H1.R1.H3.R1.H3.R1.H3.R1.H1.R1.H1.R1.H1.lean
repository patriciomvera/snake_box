import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s23793 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3383707) (lf 155659) (lf 155659)) (node (lf 15637881001) (lf 124809334865934) (lf 15637881001) (lf 15637881001)) (node (lf 8191291231262545068174) (lf 1153029268558086192) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 132507057856689)) (node (node (lf 5435957261) (lf 8486430114392524308532) (lf 5435957261) (lf 5435957261)) (node (lf 16174686381) (lf 1022413883576811558) (lf 16174686381) (lf 16174686381)) (node (lf 122610245066907) (lf 1153049061915164752) (lf 122610245066907) (lf 122610245066907)) (lf 25502392428)) (node (node (lf 1270046982567772170) (lf 139654083887216) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 16980091053) (lf 140752723886174) (lf 16980091053) (lf 16980091053)) (lf 843875) (lf 3162395)) (node (node (lf 6509830169) (lf 126458467762266) (lf 6509830169) (lf 6509830169)) (node (lf 14027399367) (lf 8560036935707285307424) (lf 14027399367) (lf 14027399367)) (lf 109412288176133264657432618) (lf 3178833))) (node (node (node (lf 335897) (lf 119858310889516) (lf 335897) (lf 335897)) (node (lf 26941055131661) (lf 1044959918052671508) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573325) (lf 990896383974686776) (lf 123709085573325) (lf 123709085573325)) (lf 974899)) (node (node (lf 1812111379) (lf 8855473082258443518004) (lf 1812111379) (lf 1812111379)) (node (lf 31339638579221) (lf 140752723509296) (lf 31339638579221) (lf 31339638579221)) (lf 1826911) (lf 9445881521099734106302)) (node (node (lf 14832378011) (lf 123157785346106) (lf 14832378011) (lf 14832378011)) (node (lf 1441185969377509408) (lf 6493974567954688507918) (lf 1441185969377509408) (lf 1441185969377509408)) (lf 9003074085041039229092) (lf 3211559)) (node (node (lf 12013838499) (lf 8855464095949909688410) (lf 12013838499) (lf 12013838499)) (node (lf 6107521035) (lf 972880884343177248) (lf 6107521035) (lf 6107521035)) (lf 8389533805) (lf 3244383))) (node (node (node (lf 9597722763) (lf 125355869110316) (lf 9597722763) (lf 9597722763)) (node (lf 103915460010125) (lf 1022418280818081818) (lf 103915460010125) (lf 103915460010125)) (node (lf 8855446076609906933904) (lf 140750643232836) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 1728691)) (node (node (lf 12147925139) (lf 119860458373196) (lf 12147925139) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 127558584074344) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1843297) (lf 3260675)) (node (node (lf 14832607373) (lf 8855365009061525962828) (lf 14832607373) (lf 14832607373)) (node (lf 11953940561512800755778) (lf 1153009475469443092) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 62129454243941) (lf 3473717)) (node (node (lf 810742502202319010) (lf 9372081028500401651824) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 12249124496039062568972) (lf 1153043561135718432) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16980484301) (lf 3424615))) (node (node (node (lf 918828891648401546) (lf 131953475846196) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819161231) (lf 1022435873407041568) (lf 12819161231) (lf 12819161231)) (node (lf 729161) (lf 8191327250706466537534) (lf 729161) (lf 729161)) (lf 206716105588792)) (node (node (lf 5972959257) (lf 1884262) (lf 5972959257) (lf 5972959257)) (node (lf 11585104751532957909018) (lf 1022435876628267088) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 123709890961617) (lf 3162383)) (node (node (lf 10403111055) (lf 9372026965513663807564) (lf 10403111055) (lf 10403111055)) (node (lf 113263121064130) (lf 1153018271696814102) (lf 113263121064130) (lf 113263121064130)) (lf 1080992019110461640) (lf 3490115)) (node (node (lf 7046766631) (lf 124809334849548) (lf 7046766631) (lf 7046766631)) (node (lf 52232238784583) (lf 1153018272770555942) (lf 52232238784583) (lf 52232238784583)) (lf 1958119) (lf 3375481)))) (node (node (node (node (lf 548899) (lf 3506559) (lf 548899) (lf 548899)) (node (lf 3959775267) (lf 1022401787740766228) (lf 3959775267) (lf 3959775267)) (node (lf 8781650092016033906830) (lf 1153040263674527792) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 141303419314385)) (node (node (lf 9731956877) (lf 123157382692916) (lf 9731956877) (lf 9731956877)) (node (lf 1466419) (lf 1022431475763118118) (lf 1466419) (lf 1466419)) (node (lf 9224362949183415074970) (lf 140752388325470) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 9445872513900345131196)) (node (node (lf 1532059) (lf 8412634134196832010298) (lf 1532059) (lf 1532059)) (node (lf 174830805049402) (lf 7969714092754625363980) (lf 174830805049402) (lf 174830805049402)) (lf 1892579) (lf 3178785)) (node (node (lf 1319057) (lf 131956428636256) (lf 1319057) (lf 1319057)) (node (lf 14564270277) (lf 990888685782564896) (lf 14564270277) (lf 14564270277)) (lf 1941675) (lf 3375445))) (node (node (node (lf 1646737) (lf 7527109346167288709164) (lf 1646737) (lf 1646737)) (node (lf 11068532859376786292748) (lf 1022407285433204758) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 132505178595473) (lf 990906279579484216) (lf 132505178595473) (lf 132505178595473)) (lf 2023669)) (node (node (lf 10134659219) (lf 112162668904506) (lf 10134659219) (lf 10134659219)) (node (lf 1387139475112869908) (lf 1022431476971077688) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 69825364451407) (lf 141304359002353)) (node (node (lf 12684845197) (lf 138550948364346) (lf 12684845197) (lf 12684845197)) (node (lf 97322144410151951708749891) (lf 1153018271159943182) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (lf 65427989127239) (lf 3162411)) (node (node (lf 29140078338083) (lf 9372081016405773746266) (lf 29140078338083) (lf 29140078338083)) (node (lf 13758980235) (lf 7674701306558673305632) (lf 13758980235) (lf 13758980235)) (lf 7315693645) (lf 3408225))) (node (node (node (lf 10403045515) (lf 8855419034664868462636) (lf 10403045515) (lf 10403045515)) (node (lf 8707655931444491223180) (lf 1022431474957811738) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569923) (lf 140751448539216) (lf 14698569923) (lf 14698569923)) (lf 16443547829)) (node (node (lf 152833727062034) (lf 139651667968076) (lf 152833727062034) (lf 152833727062034)) (node (lf 466985) (lf 1022431477373730878) (lf 466985) (lf 466985)) (lf 53332287299617) (lf 3383707)) (node (node (lf 990895282853200012) (lf 131955086458956) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1026932878649893058) (lf 990893083023835156) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 62129454243881) (lf 3391803)) (node (node (lf 1026919682631073957) (lf 1022401787203895308) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 121510062301381) (lf 990888686051000356) (lf 121510062301381) (lf 121510062301381)) (lf 7584211047) (lf 3391851))) (node (node (node (lf 148439304372239) (lf 102266661453876) (lf 148439304372239) (lf 148439304372239)) (node (lf 1071961176731369614) (lf 140752723378208) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 15034163352) (lf 990906280384790596) (lf 15034163352) (lf 15034163352)) (lf 1007707)) (node (node (lf 12416393367) (lf 125358956118106) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 1044959922079203408) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 123709890896033) (lf 3293455)) (node (node (lf 14966546575) (lf 125358150811726) (lf 14966546575) (lf 14966546575)) (node (lf 1646665) (lf 140752253534230) (lf 1646665) (lf 1646665)) (lf 1080992019110232232) (lf 3342661)) (node (node (lf 3825606697) (lf 140754333827084) (lf 3825606697) (lf 3825606697)) (node (lf 52232104501263) (lf 140752253665318) (lf 52232104501263) (lf 52232104501263)) (lf 1974385) (lf 3473785)))) (node (node (node (node (lf 1597579) (lf 98967589650476) (lf 1597579) (lf 1597579)) (node (lf 12550774955) (lf 1022413882368851988) (lf 12550774955) (lf 12550774955)) (node (lf 62128917192783) (lf 855787295641944120) (lf 62128917192783) (lf 62128917192783)) (lf 9445818464107210014928)) (node (node (lf 11879456909) (lf 139650057355316) (lf 11879456909) (lf 11879456909)) (node (lf 11289668610479358230546) (lf 140752723427366) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 139103053766861) (lf 2089087)) (node (node (lf 14698373275) (lf 113262180548666) (lf 14698373275) (lf 14698373275)) (node (lf 2089151) (lf 7969822179145682452492) (lf 2089151) (lf 2089151)) (lf 59930430971941) (lf 3326241)) (node (node (lf 2617548835) (lf 139653278580836) (lf 2617548835) (lf 2617548835)) (node (lf 15638143177) (lf 7674674284960909033504) (lf 15638143177) (lf 15638143177)) (lf 1859787) (lf 3490133))) (node (node (node (lf 109962438312080) (lf 9371783753541599313964) (lf 109962438312080) (lf 109962438312080)) (node (lf 97318390292621) (lf 1022424877619511318) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 8191327247407931654200) (lf 123709085556881) (lf 123709085556881)) (lf 2056439)) (node (node (lf 10403111059) (lf 123157785346106) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 140752723574840) (lf 103916265447589) (lf 103916265447589)) (lf 15101321435) (lf 141304291885296)) (node (node (lf 12684894357) (lf 9371927876426256826426) (lf 12684894357) (lf 12684894357)) (node (lf 13624729795) (lf 1153035863346249742) (lf 13624729795) (lf 13624729795)) (lf 108203214782563847118798886) (lf 3522861)) (node (node (lf 55528894308389) (lf 8855473106447699329120) (lf 55528894308389) (lf 55528894308389)) (node (lf 14698504387) (lf 1153025968949411872) (lf 14698504387) (lf 14698504387)) (lf 7315497005) (lf 3375461))) (node (node (node (lf 42334217707533) (lf 102266661453876) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819243179) (lf 1022407286104293408) (lf 12819243179) (lf 12819243179)) (node (lf 5973368853) (lf 17181671612) (lf 5973368853) (lf 5973368853)) (lf 8523800679)) (node (node (lf 1677910037) (lf 125358150811726) (lf 1677910037) (lf 1677910037)) (node (lf 12416614552) (lf 124809335308356) (lf 12416614552) (lf 12416614552)) (lf 123710025212121) (lf 3260681)) (node (node (lf 10805797007) (lf 9371927886321861476428) (lf 10805797007) (lf 10805797007)) (node (lf 1630279) (lf 1153025968144105492) (lf 1630279) (lf 1630279)) (lf 62129454227497) (lf 3522875)) (node (node (lf 1324114368224616482) (lf 1022413881831981068) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 121509793800333) (lf 8560118002699601379364) (lf 121509793800333) (lf 121509793800333)) (lf 7449927759) (lf 3408241))) (node (node (node (lf 1695887) (lf 8043699249423435006004) (lf 1695887) (lf 1695887)) (node (lf 3288703017) (lf 1022421580024102948) (lf 3288703017) (lf 3288703017)) (node (lf 1794139) (lf 1153035867104346182) (lf 1794139) (lf 1794139)) (lf 2056411)) (node (node (lf 14563877013) (lf 125359358771296) (lf 14563877013) (lf 14563877013)) (node (lf 9224227823600260169882) (lf 124809335472216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 141302345375905) (lf 3227925)) (node (node (lf 14966841495) (lf 8855419053356566134862) (lf 14966841495) (lf 14966841495)) (node (lf 7047028807) (lf 990893083426488346) (lf 7047028807) (lf 7047028807)) (lf 893003) (lf 3293511)) (node (node (lf 11879653543) (lf 1022408384407977998) (lf 11879653543) (lf 11879653543)) (node (lf 122609573945547) (lf 8560118009296671146032) (lf 122609573945547) (lf 122609573945547)) (lf 13577312605488510992464) (lf 3375485)))) (node (node (node (node (lf 106663500726410) (lf 9371756731943835041836) (lf 106663500726410) (lf 106663500726410)) (node (lf 1400971) (lf 1022431474555158548) (lf 1400971) (lf 1400971)) (node (lf 62127843418129) (lf 120958897029176) (lf 62127843418129) (lf 62127843418129)) (lf 9445818464106941382832)) (node (node (lf 14027202705) (lf 8412724202890844700724) (lf 14027202705) (lf 14027202705)) (node (lf 12550824099) (lf 1022431476434206768) (lf 12550824099) (lf 12550824099)) (lf 15101305037) (lf 14093884496544365527102)) (node (node (lf 14698373275) (lf 8855364999165921312826) (lf 14698373275) (lf 14698373275)) (node (lf 3825606689) (lf 1153040261258608652) (lf 3825606689) (lf 3825606689)) (lf 13134568224772871192612) (lf 3195173)) (node (node (lf 3422904355) (lf 139654083887216) (lf 3422904355) (lf 3422904355)) (node (lf 6107537483) (lf 8560118000500578123808) (lf 6107537483) (lf 6107537483)) (lf 1663147) (lf 3473755))) (node (node (node (lf 2885787659) (lf 9371864818334892130348) (lf 2885787659) (lf 2885787659)) (node (lf 130304007577765) (lf 1044959918186889238) (lf 130304007577765) (lf 130304007577765)) (node (lf 8855446076609906966728) (lf 1153043562746331192) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 2056419)) (node (node (lf 1220629) (lf 138550948364346) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 124808529936464) (lf 103915996881045) (lf 103915996881045)) (lf 14967070927) (lf 141304157569248)) (node (node (lf 14832607393) (lf 9372026955618059157562) (lf 14832607393) (lf 14832607393)) (node (lf 6778560579) (lf 6789122476433113088020) (lf 6778560579) (lf 6778560579)) (lf 9076870068535266394310) (lf 3309875)) (node (node (lf 10773348927599102173218) (lf 9372026978707803340900) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 44535388921869) (lf 1153035864554209312) (lf 44535388921869) (lf 44535388921869)) (lf 16175177901) (lf 3506533))) (node (node (node (lf 11610988683) (lf 119858847760436) (lf 11610988683) (lf 11610988683)) (node (lf 16040468647) (lf 124807187529760) (lf 16040468647) (lf 16040468647)) (node (lf 186922480205844) (lf 7969930293024530235454) (lf 186922480205844) (lf 186922480205844)) (lf 7986683961)) (node (node (lf 2214797333) (lf 139651802185806) (lf 2214797333) (lf 2214797333)) (node (lf 1531963) (lf 1022435875957178438) (lf 1531963) (lf 1531963)) (lf 123710025179345) (lf 3195149)) (node (node (lf 14966595735) (lf 9371972922318135263308) (lf 14966595735) (lf 14966595735)) (node (lf 1468229558448218178) (lf 8191327227616722354196) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 7584161833) (lf 3408193)) (node (node (lf 1384489) (lf 1022424876948422668) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132620) (lf 990910676283883556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16175194319) (lf 3359091))) (node (node (node (lf 3288473615) (lf 9371864822732938641460) (lf 3288473615) (lf 3288473615)) (node (lf 7583703081) (lf 1022435873675477028) (lf 7583703081) (lf 7583703081)) (node (lf 12765696389844702937114) (lf 8560262142076933308496) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 208915598884972)) (node (node (lf 7969822190145161576596) (lf 139653278580836) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980091067) (lf 124809469722718) (lf 16980091067) (lf 16980091067)) (lf 9445746397716005126304) (lf 3227927)) (node (node (lf 999903581619568790) (lf 9298239990318203011150) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 5973352521) (lf 1153040262198132762) (lf 5973352521) (lf 5973352521)) (lf 909355) (lf 3457357)) (node (node (lf 12416524453) (lf 1022424877082640398) (lf 12416524453) (lf 12416524453)) (node (lf 122609573945487) (lf 140750106263600) (lf 122609573945487) (lf 122609573945487)) (lf 13577312604388730732592) (lf 3473789))))) (node (node (node (node (node (lf 286731) (lf 3408255) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 1022439170734014478) (lf 1400875) (lf 1400875)) (node (lf 8781587041621250719886) (lf 1153030368069730352) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 141303419347153)) (node (node (lf 3288604689) (lf 8855364995867386429492) (lf 3288604689) (lf 3288604689)) (node (lf 16174686377) (lf 1022418281623388198) (lf 16174686377) (lf 16174686377)) (node (lf 9224371956933029675210) (lf 999920078051590232) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 141304224653501)) (node (node (lf 1270064574753816586) (lf 139654889193596) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1135011022429913260) (lf 140753059471464) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 811075) (lf 3195163)) (node (node (lf 6509830161) (lf 131956025983066) (lf 6509830161) (lf 6509830161)) (node (lf 14564270279) (lf 846773497706709024) (lf 14564270279) (lf 14564270279)) (lf 1958125) (lf 3244369))) (node (node (node (lf 1188989886728962064) (lf 123156845821996) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 24741897609229) (lf 140752723279892) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178595533) (lf 1153025970560024632) (lf 132505178595533) (lf 132505178595533)) (lf 811059)) (node (node (lf 3422724115) (lf 9371981916323250487348) (lf 3422724115) (lf 3422724115)) (node (lf 29140480991253) (lf 124807187726392) (lf 29140480991253) (lf 29140480991253)) (lf 53332690034767) (lf 9445881521099733975230)) (node (node (lf 10403094669) (lf 125356808634426) (lf 10403094669) (lf 10403094669)) (node (lf 175925618933792) (lf 7674566188674247294990) (lf 175925618933792) (lf 175925618933792)) (lf 9003056068993060733092) (lf 3227943)) (node (node (lf 12013854883) (lf 9371972930014716657754) (lf 12013854883) (lf 12013854883)) (node (lf 13893214411) (lf 120958896832544) (lf 13893214411) (lf 13893214411)) (lf 7584194637) (lf 3318163))) (node (node (node (lf 10403029131) (lf 131952938975276) (lf 10403029131) (lf 10403029131)) (node (lf 130303739076749) (lf 124807187480602) (lf 130303739076749) (lf 130303739076749)) (node (lf 8855446076609772716176) (lf 140750777450566) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 9224480056518695862450)) (node (node (lf 12147957909) (lf 125358016593996) (lf 12147957909) (lf 12147957909)) (node (lf 1515577) (lf 17181728956) (lf 1515577) (lf 1515577)) (lf 53332690018385) (lf 3416479)) (node (node (lf 846764701211852940) (lf 9298086866831360507980) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 125907840311491) (lf 1153018271562596372) (lf 125907840311491) (lf 125907840311491)) (lf 7047274597) (lf 3506485)) (node (node (lf 1026915284316102818) (lf 1022395190134030348) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 114912724082885) (lf 1153012775078117412) (lf 114912724082885) (lf 114912724082885)) (lf 16980484269) (lf 3457383))) (node (node (node (lf 1171471) (lf 139650057355316) (lf 1171471) (lf 1171471)) (node (lf 855780697633505422) (lf 124809335013408) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 729113) (lf 1153040264614051902) (lf 729113) (lf 729113)) (lf 206715166064696)) (node (node (lf 5973155865) (lf 1966192) (lf 5973155865) (lf 5973155865)) (node (lf 11585104751532957843482) (lf 120960238510160) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 141302345474265) (lf 3211535)) (node (node (lf 12819062935) (lf 9372081008709192351820) (lf 12819062935) (lf 12819062935)) (node (lf 1035941177416278210) (lf 1153022669743390742) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1080992019110461608) (lf 3195205)) (node (node (lf 3288670245) (lf 1022439170599796748) (lf 3288670245) (lf 3288670245)) (node (lf 44535523106831) (lf 8560118003799113007142) (lf 44535523106831) (lf 44535523106831)) (lf 17114718415) (lf 3408249)))) (node (node (node (node (lf 1161964990027153418) (lf 3539327) (lf 1161964990027153418) (lf 1161964990027153418)) (node (lf 10994520700901422022666) (lf 1022405086275698708) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1712209) (lf 140752253747248) (lf 1712209) (lf 1712209)) (lf 141303419314353)) (node (node (lf 10805715087) (lf 125356405981236) (lf 10805715087) (lf 10805715087)) (node (lf 3959857203) (lf 1022435873809694758) (lf 3959857203) (lf 3959857203)) (lf 9224371956382669815962) (lf 9445872513900345000124)) (node (node (lf 1794203) (lf 8855355991966666555450) (lf 1794203) (lf 1794203)) (node (lf 1564859) (lf 8191075021639542636556) (lf 1564859) (lf 1564859)) (lf 1859779) (lf 3211553)) (node (node (lf 1843361) (lf 139653010145376) (lf 1843361) (lf 1843361)) (node (lf 15638012101) (lf 1153018272367902752) (lf 15638012101) (lf 15638012101)) (lf 1958115) (lf 3391829))) (node (node (node (lf 1384601) (lf 7600896322462261133356) (lf 1384601) (lf 1384601)) (node (lf 11068532857727317475340) (lf 1022408384944848918) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 123709085556937) (lf 8191291218610912624696) (lf 123709085556937) (lf 123709085556937)) (lf 2007267)) (node (node (lf 10403094675) (lf 113262180548666) (lf 10403094675) (lf 10403094675)) (node (lf 1387137825643986964) (lf 1022435875017654328) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1576329145255452750) (lf 141304359002337)) (node (node (lf 14832328845) (lf 139650460008506) (lf 14832328845) (lf 14832328845)) (node (lf 13356277955) (lf 990893082621181966) (lf 13356277955) (lf 13356277955)) (lf 65427989127207) (lf 3375405)) (node (node (lf 55528894275619) (lf 8486529217773582450784) (lf 55528894275619) (lf 55528894275619)) (node (lf 13893198019) (lf 7969849211738563002400) (lf 13893198019) (lf 13893198019)) (lf 7315693613) (lf 3473761))) (node (node (node (lf 13624270987) (lf 9371972904725949218860) (lf 13624270987) (lf 13624270987)) (node (lf 8707709976289488486540) (lf 1022435873004388378) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569875) (lf 120960776110168) (lf 14698569875) (lf 14698569875)) (lf 2023543)) (node (node (lf 152833727062034) (lf 1687630) (lf 152833727062034) (lf 152833727062034)) (node (lf 466969) (lf 1022425980218163268) (lf 466969) (lf 466969)) (lf 1585320401457315920) (lf 3178761)) (node (node (lf 990895282450497676) (lf 138552156323916) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 125357748953282) (lf 1153022669609173012) (lf 125357748953282) (lf 125357748953282)) (lf 7047274537) (lf 3440955)) (node (node (lf 1368103) (lf 1022405085738827788) (lf 1368103) (lf 1368103)) (node (lf 114912724033677) (lf 8560081973902582349860) (lf 114912724033677) (lf 114912724033677)) (lf 8523751535) (lf 3457387))) (node (node (node (lf 1171595) (lf 8043618184630142189620) (lf 1171595) (lf 1171595)) (node (lf 1071961176731336846) (lf 1022408385884373028) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 14564262040) (lf 140752253911108) (lf 14564262040) (lf 14564262040)) (lf 1007675)) (node (node (lf 14563877015) (lf 126458467762266) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029082) (lf 140751447810128) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 141302345474209) (lf 3326223)) (node (node (lf 14966841499) (lf 131955220676686) (lf 14966841499) (lf 14966841499)) (node (lf 4899528773) (lf 7969714100451206758426) (lf 4899528773) (lf 4899528773)) (lf 1080992018976014504) (lf 3162439)) (node (node (lf 7046832169) (lf 1022398488803180558) (lf 7046832169) (lf 7046832169)) (node (lf 100948774286038799349235726) (lf 846777896827027504) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 62129856913489) (lf 3539321)))) (node (node (node (node (lf 1335443) (lf 8043591158634331406380) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 1022418280415428628) (lf 11611234443) (lf 11611234443)) (node (lf 62127843434513) (lf 882808893406216248) (lf 62127843434513) (lf 62127843434513)) (lf 9445818464107210014896)) (node (node (lf 14026940557) (lf 8412697181293080428596) (lf 14026940557) (lf 14026940557)) (node (lf 12550840499) (lf 1022418282294476848) (lf 12550840499) (lf 12550840499)) (lf 14832853197) (lf 14093884496544902529118)) (node (node (lf 12550627475) (lf 8043708259921224646714) (lf 12550627475) (lf 12550627475)) (node (lf 4228325425) (lf 1153022669072302092) (lf 4228325425) (lf 4228325425)) (lf 57731139018789) (lf 3359011)) (node (node (lf 2885984291) (lf 131956831289446) (lf 2885984291) (lf 2885984291)) (node (lf 8560262142083443769540) (lf 7969822190140798730272) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1859755) (lf 3359067))) (node (node (node (lf 1138699) (lf 7600977387255553949740) (lf 1138699) (lf 1138699)) (node (lf 103915460059277) (lf 1022425977131155478) (lf 103915460059277) (lf 103915460059277)) (node (lf 132505178579089) (lf 1153040264211398712) (lf 132505178579089) (lf 132505178579089)) (lf 2023651)) (node (node (lf 12013723795) (lf 125356808634426) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 124807321976894) (lf 103916265447573) (lf 103916265447573)) (lf 140202833862863) (lf 141304291885280)) (node (node (lf 14832378005) (lf 9371954898024021098554) (lf 14832378005) (lf 14832378005)) (node (lf 14161600707) (lf 1153040261392826382) (lf 14161600707) (lf 14161600707)) (lf 135805324288199) (lf 3309873)) (node (node (lf 55528894341157) (lf 9298194966416557129828) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698504331) (lf 1153029267484344352) (lf 14698504331) (lf 14698504331)) (lf 16175177957) (lf 3391845))) (node (node (node (lf 1206988890464952330) (lf 112162266251316) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 11879669903) (lf 1022408385615937568) (lf 11879669903) (lf 11879669903)) (node (lf 5973254165) (lf 140752388063326) (lf 5973254165) (lf 5973254165)) (lf 17114783975)) (node (node (lf 2214797335) (lf 126457662455886) (lf 2214797335) (lf 2214797335)) (node (lf 101716906541208) (lf 1044959921273897028) (lf 101716906541208) (lf 101716906541208)) (lf 123710025212113) (lf 3293449)) (node (node (lf 12819112091) (lf 8855446073854818779212) (lf 12819112091) (lf 12819112091)) (node (lf 56630151028807) (lf 7969930269934786052116) (lf 56630151028807) (lf 56630151028807)) (lf 7047258185) (lf 3244351)) (node (node (lf 161635054714919) (lf 1022418279878557708) (lf 161635054714919) (lf 161635054714919)) (node (lf 8707854109071898132676) (lf 1153022670682914852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 8523735119) (lf 3441009))) (node (node (node (lf 1187857) (lf 8265060178308352278580) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 1022424878559035428) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232909840411) (lf 8560262136579375169606) (lf 52232909840411) (lf 52232909840411)) (lf 2056379)) (node (node (lf 12416458905) (lf 138553498501216) (lf 12416458905) (lf 12416458905)) (node (lf 103916399665325) (lf 1022439175700070488) (lf 103916399665325) (lf 103916399665325)) (lf 9445746397716005191888) (lf 3277077)) (node (node (lf 14966841487) (lf 8486529207877977800782) (lf 14966841487) (lf 14966841487)) (node (lf 5436416069) (lf 1153022670011826202) (lf 5436416069) (lf 5436416069)) (lf 892971) (lf 3342663)) (node (node (lf 12416524455) (lf 1022413881966198798) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300559) (lf 1153022671488221232) (lf 114912858300559) (lf 114912858300559)) (lf 13577312605488510992432) (lf 3391869)))) (node (node (node (node (lf 204817) (lf 102266124582956) (lf 204817) (lf 204817)) (node (lf 12550758563) (lf 1022435872601735188) (lf 12550758563) (lf 12550758563)) (node (lf 101553310987325458780586000) (lf 999902483718062136) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 9445818463007429755056)) (node (node (lf 7674638256168252850316) (lf 8486529193584326639668) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12550824083) (lf 1022435874480783408) (lf 12550824083) (lf 12550824083)) (lf 16980386013) (lf 141304358953151)) (node (node (lf 10805797013) (lf 9298086856935755857978) (lf 10805797013) (lf 10805797013)) (node (lf 175926021652528) (lf 140752253452300) (lf 175926021652528) (lf 175926021652528)) (lf 134705812644005) (lf 3227941)) (node (node (lf 87650737709102135901454371) (lf 139654889193596) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 5302214723) (lf 1153022670414479392) (lf 5302214723) (lf 5302214723)) (lf 9224444023323630321834) (lf 3490139))) (node (node (node (lf 1812062219) (lf 113261241024556) (lf 1812062219) (lf 1812062219)) (node (lf 103915728511117) (lf 1022405086678351898) (lf 103915728511117) (lf 103915728511117)) (node (lf 8265082710607389065360) (lf 120959031279678) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 2056371)) (node (node (lf 3556941843) (lf 139650460008506) (lf 3556941843) (lf 3556941843)) (node (lf 9002857885867424759972) (lf 124809066807384) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 17114587355) (lf 3162371)) (node (node (lf 12684796045) (lf 9372080998813587701818) (lf 12684796045) (lf 12684796045)) (node (lf 5167980613) (lf 7674566191972782178324) (lf 5167980613) (lf 5167980613)) (lf 9076870068535266394278) (lf 3375413)) (node (node (lf 99517413499043) (lf 9298240003512342544486) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535388872717) (lf 990910676015448096) (lf 44535388872717) (lf 44535388872717)) (lf 16980484325) (lf 3539301))) (node (node (node (lf 13758472331) (lf 123157382692916) (lf 13758472331) (lf 13758472331)) (node (lf 12819243151) (lf 1022424878290599968) (lf 12819243151) (lf 12819243151)) (node (lf 1777753) (lf 8191291221909447508030) (lf 1777753) (lf 1777753)) (lf 7047159865)) (node (node (lf 3825410069) (lf 1785946) (lf 3825410069) (lf 3825410069)) (node (lf 34638576050203) (lf 124809335324742) (lf 34638576050203) (lf 34638576050203)) (lf 141302345490649) (lf 3244301)) (node (node (lf 12819112079) (lf 8855473095452583051340) (lf 12819112079) (lf 12819112079)) (node (lf 1468229558850879559) (lf 1153040261795479572) (lf 1468229558850879559) (lf 1468229558850879559)) (lf 108807456308923179341512744) (lf 3522881)) (node (node (lf 2751782949) (lf 1022425976460066828) (lf 2751782949) (lf 2751782949)) (node (lf 8707854107422429315212) (lf 140752253648932) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1974511) (lf 3391859))) (node (node (node (lf 5435957263) (lf 113261777895476) (lf 5435957263) (lf 5435957263)) (node (lf 7583703057) (lf 124809335046180) (lf 7583703057) (lf 7583703057)) (node (lf 12765696388194831515674) (lf 1153040265822011472) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 25502392442)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 127558584336488) (lf 12685058221) (lf 12685058221)) (lf 9445746397715736690848) (lf 3277079)) (node (node (lf 999903581619568782) (lf 9372081009808703979598) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 7047094345) (lf 140752253567002) (lf 7047094345) (lf 7047094345)) (lf 811083) (lf 3490125)) (node (node (lf 15637749925) (lf 1022425976594284558) (lf 15637749925) (lf 15637749925)) (node (lf 131405666967695) (lf 7969849220534656024624) (lf 131405666967695) (lf 131405666967695)) (lf 132507192074449) (lf 3506557))))) (node (node (node (node (node (lf 548875) (lf 3441023) (lf 548875) (lf 548875)) (node (lf 3020251171) (lf 1044959917650018318) (lf 3020251171) (lf 3020251171)) (node (lf 8781650092566125297806) (lf 1153035865627951152) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 141303419347121)) (node (node (lf 5436088337) (lf 9371873829932193398836) (lf 5436088337) (lf 5436088337)) (node (lf 16174686353) (lf 124807187578918) (lf 16174686353) (lf 16174686353)) (node (lf 9224371956933029675162) (lf 140752254074968) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 141304224522429)) (node (node (lf 1269907) (lf 7600977394952135344186) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 1152999579327774732) (lf 1564735) (lf 1564735)) (lf 811043) (lf 3244315)) (node (node (lf 1297089471455625232) (lf 138553095848026) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 15638012103) (lf 7674638256163890004000) (lf 15638012103) (lf 15638012103)) (lf 1941731) (lf 3260753))) (node (node (node (lf 1253521) (lf 126455380754476) (lf 1253521) (lf 1253521)) (node (lf 26941055082509) (lf 1022401787874983958) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178595529) (lf 990899682509619256) (lf 132505178595529) (lf 132505178595529)) (lf 679987)) (node (node (lf 1812127763) (lf 9372026952319524274228) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 1022424879901212728) (lf 31339638464533) (lf 31339638464533)) (lf 69825498701915) (lf 9445881521099197104318)) (node (node (lf 12684845205) (lf 126456320278586) (lf 12684845205) (lf 12684845205)) (node (lf 1597507) (lf 1153009475066789902) (lf 1597507) (lf 1597507)) (lf 9003074083391570215076) (lf 3260711)) (node (node (lf 8338730055520019054755) (lf 8855473103149164445786) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758980291) (lf 999902482107449376) (lf 13758980291) (lf 13758980291)) (lf 7584194605) (lf 3342687))) (node (node (node (lf 11476770955) (lf 138550008840236) (lf 11476770955) (lf 11476770955)) (node (lf 6936768500368374268044) (lf 1022421579353014298) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 972891881338503248) (lf 1728595) (lf 1728595)) (lf 16980549861)) (node (node (lf 98966248267922) (lf 126457528238156) (lf 98966248267922) (lf 98966248267922)) (node (lf 3825639449) (lf 17181925564) (lf 3825639449) (lf 3825639449)) (lf 53332690018337) (lf 3514795)) (node (node (lf 990879889287708812) (lf 9371873843126332932172) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 125907840344261) (lf 846777894947979284) (lf 125907840344261) (lf 125907840344261)) (lf 7584161895) (lf 3522869)) (node (node (lf 1026919682362613922) (lf 1022398488668962828) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 114912724082829) (lf 6789194542823244169252) (lf 114912724082829) (lf 114912724082829)) (lf 15906480301) (lf 3309929))) (node (node (node (lf 148435143614474) (lf 7527109350565335220276) (lf 148435143614474) (lf 148435143614474)) (node (lf 1071961176731369638) (lf 1022439171941974048) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 15034163400) (lf 1044956072580546622) (lf 15034163400) (lf 15034163400)) (lf 1024123)) (node (node (lf 10268893333) (lf 2064508) (lf 10268893333) (lf 10268893333)) (node (lf 11585104749883086422042) (lf 124809335406672) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 123709890961569) (lf 3244303)) (node (node (lf 14966546583) (lf 119860592590926) (lf 14966546583) (lf 14966546583)) (node (lf 126457260597442) (lf 140750106050582) (lf 126457260597442) (lf 126457260597442)) (lf 8855486620552901755048) (lf 3227973)) (node (node (lf 3825541157) (lf 1044959917515800588) (lf 3825541157) (lf 3825541157)) (node (lf 61029271347279) (lf 140750106181670) (lf 61029271347279) (lf 61029271347279)) (lf 2089199) (lf 3424633)))) (node (node (node (node (lf 1204363) (lf 98967589650476) (lf 1204363) (lf 1204363)) (node (lf 1417387) (lf 1022407285298987028) (lf 1417387) (lf 1417387)) (node (lf 53331750412365) (lf 1153043562209460272) (lf 53331750412365) (lf 53331750412365)) (lf 132506789224625)) (node (node (lf 11879456911) (lf 131953475846196) (lf 11879456911) (lf 11879456911)) (node (lf 3959840803) (lf 124809335062566) (lf 3959840803) (lf 3959840803)) (lf 123709890977997) (lf 9445872513899808129212)) (node (node (lf 12550627475) (lf 9298077849736501100602) (lf 12550627475) (lf 12550627475)) (node (lf 17114325179) (lf 1153009474932572172) (lf 17114325179) (lf 17114325179)) (lf 1859747) (lf 3244321)) (node (node (lf 15100813465) (lf 126459138850916) (lf 15100813465) (lf 15100813465)) (node (lf 14564335817) (lf 846777895753285664) (lf 14564335817) (lf 14564335817)) (lf 1958091) (lf 3424597))) (node (node (node (lf 1646745) (lf 102266124582956) (lf 1646745) (lf 1646745)) (node (lf 97318390292645) (lf 1022413882503069718) (lf 97318390292645) (lf 97318390292645)) (node (lf 132505178579145) (lf 1153035866164822072) (lf 132505178579145) (lf 132505178579145)) (lf 2007251)) (node (node (lf 12013707411) (lf 1523770) (lf 12013707411) (lf 12013707411)) (node (lf 1387139475112755220) (lf 124809335210040) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 123710025195727) (lf 141304358904033)) (node (node (lf 14832607387) (lf 8412697184591615311930) (lf 14832607387) (lf 14832607387)) (node (lf 13624713411) (lf 1153022669206519822) (lf 13624713411) (lf 13624713411)) (lf 57731273252903) (lf 3440941)) (node (node (lf 29140078370853) (lf 8855464099248444571744) (lf 29140078370853) (lf 29140078370853)) (node (lf 14698537163) (lf 990896382364074016) (lf 14698537163) (lf 14698537163)) (lf 8389501005) (lf 3490145))) (node (node (node (lf 7453250302387237781643) (lf 9372026947921477763116) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709974640019669132) (lf 124809334964250) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 119860928987282) (lf 999917877149286488) (lf 119860928987282) (lf 119860928987282)) (lf 1040503)) (node (node (lf 10201784466) (lf 119860592590926) (lf 10201784466) (lf 10201784466)) (node (lf 101716906541208) (lf 1022431477776384068) (lf 101716906541208) (lf 101716906541208)) (lf 1585320401457315872) (lf 3211529)) (node (node (lf 990895282853150860) (lf 139651667968076) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 125358017388738) (lf 120958896734228) (lf 125358017388738) (lf 125358017388738)) (lf 7584161893) (lf 3473723)) (node (node (lf 161630893957154) (lf 1022407284762116108) (lf 161630893957154) (lf 161630893957154)) (node (lf 121510062301325) (lf 1153018272636338212) (lf 121510062301325) (lf 121510062301325)) (lf 7584211023) (lf 3285391))) (node (node (node (lf 13892706443) (lf 8412553066105004310580) (lf 13892706443) (lf 13892706443)) (node (lf 1071961176328683662) (lf 1022418281489170468) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 123159866572952) (lf 7969930297422576746566) (lf 123159866572952) (lf 123159866572952)) (lf 2072827)) (node (node (lf 10805780629) (lf 131956025983066) (lf 10805780629) (lf 10805780629)) (node (lf 9224227824150619963546) (lf 140752723771472) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 141302345441489) (lf 3178773)) (node (node (lf 12819030159) (lf 138552290541646) (lf 12819030159) (lf 12819030159)) (node (lf 5436416071) (lf 1153009475872096282) (lf 5436416071) (lf 5436416071)) (lf 909421) (lf 3227975)) (node (node (lf 7046897705) (lf 1022405085873045518) (lf 7046897705) (lf 7046897705)) (node (lf 100949364581849158054887438) (lf 7969822198936891752496) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 62129856913457) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 8264952087519248678956) (lf 1597587) (lf 1597587)) (node (lf 1400995) (lf 124807187431444) (lf 1400995) (lf 1400995)) (node (lf 53331750395977) (lf 936852088934760504) (lf 53331750395977) (lf 53331750395977)) (lf 8892402629997261095088)) (node (node (lf 11879587985) (lf 8486484157588052852788) (lf 11879587985) (lf 11879587985)) (node (lf 12148170915) (lf 124807187660848) (lf 12148170915) (lf 12148170915)) (lf 16980353243) (lf 14093884496544902529086)) (node (node (lf 14698111123) (lf 8412643141396086767674) (lf 14698111123) (lf 14698111123)) (node (lf 4228325409) (lf 140750105968652) (lf 4228325409) (lf 4228325409)) (lf 13134568226422340206660) (lf 3424547)) (node (node (lf 3422855203) (lf 139653412798566) (lf 3422855203) (lf 3422855203)) (node (lf 1663051) (lf 990893083829141536) (lf 1663051) (lf 1663051)) (lf 2056395) (lf 3391835))) (node (node (node (lf 1006739467) (lf 8043699245025388494892) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511141) (lf 1022435872735952918) (lf 103915728511141) (lf 103915728511141)) (node (lf 132506252353737) (lf 999920075904106552) (lf 132506252353737) (lf 132506252353737)) (lf 2023635)) (node (node (lf 14161207443) (lf 126456320278586) (lf 14161207443) (lf 14161207443)) (node (lf 134702859493557) (lf 124807724630084) (lf 134702859493557) (lf 134702859493557)) (lf 15101321423) (lf 1157564759124345056)) (node (node (lf 12684894349) (lf 8486529196882861523002) (lf 12684894349) (lf 12684894349)) (node (lf 14161633475) (lf 140752253468686) (lf 14161633475) (lf 14161633475)) (lf 135805324288167) (lf 3162419)) (node (node (lf 10773132750418941878306) (lf 9371981942711529554020) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 8043708269824413548682) (lf 1153030366995988512) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16980517101) (lf 3424613))) (node (node (node (lf 1207006482650996746) (lf 113261777895476) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 12819243175) (lf 1022413883174158368) (lf 12819243175) (lf 12819243175)) (node (lf 186922882973764) (lf 140753059151976) (lf 186922882973764) (lf 186922882973764)) (lf 7986815065)) (node (node (lf 3825410071) (lf 131955220676686) (lf 3825410071) (lf 3825410071)) (node (lf 12416516248) (lf 140752723673156) (lf 12416516248) (lf 12416516248)) (lf 141302345490653) (lf 3326217)) (node (node (lf 10805764239) (lf 8486529206778466173004) (lf 10805764239) (lf 10805764239)) (node (lf 1468216364308684866) (lf 8191291198819703324692) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 7047258153) (lf 3350935)) (node (node (lf 15503515811) (lf 124807187365900) (lf 15503515811) (lf 15503515811)) (node (lf 8117504253868195217548) (lf 140750106165284) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16175194343) (lf 3457393))) (node (node (node (lf 1140973581) (lf 8412634130898297126964) (lf 1140973581) (lf 1140973581)) (node (lf 3288702993) (lf 1022425978070679588) (lf 3288702993) (lf 3288702993)) (node (lf 12765696389844703002698) (lf 140752253927494) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 2072701)) (node (node (lf 14563942553) (lf 139653010145376) (lf 14563942553) (lf 14563942553)) (node (lf 12685107381) (lf 1044959922616074328) (lf 12685107381) (lf 12685107381)) (lf 8302034753247350751392) (lf 3162391)) (node (node (lf 855771900466610318) (lf 8855464089352839921742) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 5973286981) (lf 140750106083354) (lf 5973286981) (lf 5973286981)) (lf 909411) (lf 3375437)) (node (node (lf 15637749927) (lf 1022418280012775438) (lf 15637749927) (lf 15637749927)) (node (lf 122609573945543) (lf 855787295105073200) (lf 122609573945543) (lf 122609573945543)) (lf 13577312605488510795824) (lf 3416479)))) (node (node (node (node (lf 335889) (lf 112161729380396) (lf 335889) (lf 335889)) (node (lf 12550758539) (lf 124809334915092) (lf 12550758539) (lf 12550758539)) (node (lf 101553901350691461298454544) (lf 140750106329144) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 974947)) (node (node (lf 1204243) (lf 8855464075059188760628) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 124809335144496) (lf 1482805) (lf 1482805)) (lf 16980353229) (lf 141304358756543)) (node (node (lf 10805797005) (lf 9371873833230728282170) (lf 10805797005) (lf 10805797005)) (node (lf 175926021652512) (lf 1153043559793541132) (lf 175926021652512) (lf 175926021652512)) (lf 128108474179749) (lf 3309861)) (node (node (lf 11208532131) (lf 9371954915616207143002) (lf 11208532131) (lf 11208532131)) (node (lf 6107553867) (lf 855787294031331360) (lf 6107553867) (lf 6107553867)) (lf 1941613) (lf 3539291))) (node (node (node (lf 2885902347) (lf 8265069181109560524844) (lf 2885902347) (lf 2885902347)) (node (lf 130304812916909) (lf 1022407285701640218) (lf 130304812916909) (lf 130304812916909)) (node (lf 8855378520966094717072) (lf 140750240579646) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 1859795)) (node (node (lf 3556974613) (lf 113263388508236) (lf 3556974613) (lf 3556974613)) (node (lf 9002857885867424759956) (lf 15235514556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 17114587343) (lf 3195139)) (node (node (lf 14832279693) (lf 113263388508236) (lf 14832279693) (lf 14832279693)) (node (lf 6778593349) (lf 7969714097152671875092) (lf 6778593349) (lf 6778593349)) (lf 9076870067985174806694) (lf 3391797)) (node (node (lf 125906229436579) (lf 9372026979807314968678) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124497688531386436) (lf 1153040262600785952) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 15906676941) (lf 3359079))) (node (node (node (lf 13758505101) (lf 125356405981236) (lf 13758505101) (lf 13758505101)) (node (lf 16040583345) (lf 1022425977802244128) (lf 16040583345) (lf 16040583345)) (node (lf 6510288969) (lf 1153035866567475262) (lf 6510288969) (lf 6510288969)) (lf 206716105719896)) (node (node (lf 5972893717) (lf 1835104) (lf 5972893717) (lf 5972893717)) (node (lf 32439015923739) (lf 1022439174492110918) (lf 32439015923739) (lf 32439015923739)) (lf 141302345490641) (lf 3260685)) (node (node (lf 14966595727) (lf 9371981929517390020684) (lf 14966595727) (lf 14966595727)) (node (lf 127007486189767) (lf 140752253517844) (lf 127007486189767) (lf 127007486189767)) (lf 132506789404901) (lf 3547567)) (node (node (lf 3288670247) (lf 1022431474018287628) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898083468) (lf 6789194543922755797030) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17114718439) (lf 3424627))) (node (node (node (lf 2214731789) (lf 8043708256622689763380) (lf 2214731789) (lf 2214731789)) (node (lf 11216124826914660876304) (lf 1044959919126413348) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 122610379350227) (lf 140752254009424) (lf 122610379350227) (lf 122610379350227)) (lf 208915598884972)) (node (node (lf 50031738707987) (lf 138553901154406) (lf 50031738707987) (lf 50031738707987)) (node (lf 139100905971885) (lf 17181728988) (lf 139100905971885) (lf 139100905971885)) (lf 9445746396616225063072) (lf 3293463)) (node (node (lf 999903581216882830) (lf 123159932829786) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 7047159881) (lf 1153043560733065242) (lf 7047159881) (lf 7047159881)) (lf 811051) (lf 3359055)) (node (node (lf 12416589993) (lf 1022431474152505358) (lf 12416589993) (lf 12416589993)) (node (lf 122609439662223) (lf 990896383437815856) (lf 122609439662223) (lf 122609439662223)) (lf 141303419363537) (lf 3539325))))) (node (node (node (node (node (lf 286739) (lf 3473791) (lf 286739) (lf 286739)) (node (lf 3959791659) (lf 140754333843470) (lf 3959791659) (lf 3959791659)) (node (lf 8781650092566125265038) (lf 990910677089189936) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 132507057660081)) (node (node (lf 5436219409) (lf 119858847760436) (lf 5436219409) (lf 5436219409)) (node (lf 1080961228892078224) (lf 1022424878693253158) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9224371956933029609626) (lf 1153043564893814872) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9445872513900345131228)) (node (node (lf 1269899) (lf 112162668904506) (lf 1269899) (lf 1269899)) (node (lf 8523341883) (lf 7674566187574735667212) (lf 8523341883) (lf 8523341883)) (lf 1876195) (lf 3277083)) (node (node (lf 1319065) (lf 139652607492186) (lf 1319065) (lf 1319065)) (node (lf 14027399365) (lf 7969786161343779700768) (lf 14027399365) (lf 14027399365)) (lf 1941707) (lf 3342673))) (node (node (node (lf 1384593) (lf 139649520484396) (lf 1384593) (lf 1384593)) (node (lf 11068532859376786292772) (lf 1022405086409916438) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 132506252353743) (lf 7969930289725995352120) (lf 132506252353743) (lf 132506252353743)) (lf 13651140118577370775602)) (node (node (lf 3422773267) (lf 9372080995515052818484) (lf 3422773267) (lf 3422773267)) (node (lf 1387139475112869924) (lf 1022425979412856888) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 69825498701903) (lf 9408965512754617893054)) (node (node (lf 14832328853) (lf 131953878499386) (lf 14832328853) (lf 14832328853)) (node (lf 4765294659) (lf 7674638246268285353998) (lf 4765294659) (lf 4765294659)) (lf 1892455) (lf 3309863)) (node (node (lf 1351717) (lf 9372026973210245202010) (lf 1351717) (lf 1351717)) (node (lf 14698520779) (lf 140750106132512) (lf 14698520779) (lf 14698520779)) (lf 8389501029) (lf 3375457))) (node (node (node (lf 13624254603) (lf 139649520484396) (lf 13624254603) (lf 13624254603)) (node (lf 8707709976289488486564) (lf 1022424877887946778) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 745555) (lf 999913479102775376) (lf 745555) (lf 745555)) (lf 16980549813)) (node (node (lf 1237015) (lf 131955086458956) (lf 1237015) (lf 1237015)) (node (lf 466997) (lf 1022424880303865918) (lf 466997) (lf 466997)) (lf 53332689952801) (lf 3547567)) (node (node (lf 990895282853200020) (lf 126457528238156) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 112163609419970) (lf 7969822183543728963604) (lf 112163609419970) (lf 112163609419970)) (lf 62129454243913) (lf 3359035)) (node (node (lf 1026919682631049378) (lf 1022399588180606988) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 112713566560397) (lf 7231916400593078714404) (lf 112713566560397) (lf 112713566560397)) (lf 1957999) (lf 3359083))) (node (node (node (lf 1216014781417381898) (lf 7600896326860307644468) (lf 1216014781417381898) (lf 1216014781417381898)) (node (lf 1071953479747289230) (lf 1044959918857977888) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 123159866572952) (lf 140752253861950) (lf 123159866572952) (lf 123159866572952)) (lf 1040507)) (node (node (lf 10805780631) (lf 2080894) (lf 10805780631) (lf 10805780631)) (node (lf 103916399648939) (lf 1022439175163199568) (lf 103916399648939) (lf 103916399648939)) (lf 141302345474257) (lf 3260687)) (node (node (lf 12819062927) (lf 123159127523406) (lf 12819062927) (lf 12819062927)) (node (lf 126457663250626) (lf 1153040261929697302) (lf 126457663250626) (lf 126457663250626)) (lf 1049465172316979368) (lf 3293509)) (node (node (lf 7046766629) (lf 140752723214348) (lf 7046766629) (lf 7046766629)) (node (lf 52232238784527) (lf 1153035864956862502) (lf 52232238784527) (lf 52232238784527)) (lf 1958095) (lf 3449251)))) (node (node (node (node (lf 1335435) (lf 7527082324569524437036) (lf 1335435) (lf 1335435)) (node (lf 11611234467) (lf 1022408384810631188) (lf 11611234467) (lf 11611234467)) (node (lf 62127843434573) (lf 1153049059767681072) (lf 62127843434573) (lf 62127843434573)) (lf 141303419117745)) (node (node (lf 14026940559) (lf 138550545711156) (lf 14026940559) (lf 14026940559)) (node (lf 3959840787) (lf 1044959919260631078) (lf 3959840787) (lf 3959840787)) (lf 15101305051) (lf 9335178535360133824700)) (node (node (lf 12550627467) (lf 9371864826031473524794) (lf 12550627467) (lf 12550627467)) (node (lf 17114325179) (lf 1153018271025725452) (lf 17114325179) (lf 17114325179)) (lf 1876069) (lf 3277089)) (node (node (lf 1335331) (lf 131956697071716) (lf 1335331) (lf 1335331)) (node (lf 15638077641) (lf 7231952427191074488352) (lf 15638077641) (lf 15638077641)) (lf 1958059) (lf 3473749))) (node (node (node (lf 1646761) (lf 8043618180232095678508) (lf 1646761) (lf 1646761)) (node (lf 103915728511147) (lf 1022418280549646358) (lf 103915728511147) (lf 103915728511147)) (node (lf 132506252353741) (lf 990910677626060856) (lf 132506252353741) (lf 132506252353741)) (lf 2007219)) (node (node (lf 14161191059) (lf 119859250413626) (lf 14161191059) (lf 14161191059)) (node (lf 103915996995749) (lf 1044959920468590648) (lf 103915996995749) (lf 103915996995749)) (lf 140202833862875) (lf 141304224686305)) (node (node (lf 10805747853) (lf 8855419042361449857082) (lf 10805747853) (lf 10805747853)) (node (lf 14161584323) (lf 140750105985038) (lf 14161584323) (lf 14161584323)) (lf 108203214782563847118798918) (lf 3457325)) (node (node (lf 55528357437477) (lf 9371972933313251541088) (lf 55528357437477) (lf 55528357437477)) (node (lf 13893197963) (lf 8191210140623480274976) (lf 13893197963) (lf 13893197963)) (lf 8389500973) (lf 3514795))) (node (node (node (lf 1155085) (lf 9372080991117006307372) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488437388) (lf 1044959918455324698) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973368901) (lf 140751985410136) (lf 5973368901) (lf 5973368901)) (lf 974951)) (node (node (lf 1253401) (lf 123159127523406) (lf 1253401) (lf 1253401)) (node (lf 12416614568) (lf 1022435875822960708) (lf 12416614568) (lf 12416614568)) (lf 1585320401457250336) (lf 3227913)) (node (node (lf 10805797015) (lf 8855419052257054507084) (lf 10805797015) (lf 10805797015)) (node (lf 125358017413317) (lf 140750106034196) (lf 125358017413317) (lf 125358017413317)) (lf 62129454227529) (lf 3506491)) (node (node (lf 1324114368224616482) (lf 1022408384273760268) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 130306155323533) (lf 846777896021721124) (lf 130306155323533) (lf 130306155323533)) (lf 8523735143) (lf 3375473))) (node (node (node (lf 13892706443) (lf 7600977391653600460852) (lf 13892706443) (lf 13892706443)) (node (lf 1450033) (lf 124807187562532) (lf 1450033) (lf 1450033)) (node (lf 123159866572952) (lf 8560226107782356140102) (lf 123159866572952) (lf 123159866572952)) (lf 2089211)) (node (node (lf 12416393365) (lf 139652607492186) (lf 12416393365) (lf 12416393365)) (node (lf 9224218816401005428890) (lf 140751448006736) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 123709622460577) (lf 3195157)) (node (node (lf 14966513807) (lf 139651802185806) (lf 14966513807) (lf 14966513807)) (node (lf 5973286983) (lf 1153018271965249562) (lf 5973286983) (lf 5973286983)) (lf 893027) (lf 3260743)) (node (node (lf 11342766245) (lf 1022407284896333838) (lf 11342766245) (lf 11342766245)) (node (lf 100949364644900102929465358) (lf 990893084902883376) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 62129454063665) (lf 3219847)))) (node (node (node (node (lf 1597603) (lf 8855247897879028072492) (lf 1597603) (lf 1597603)) (node (lf 1532075) (lf 1022424877485293588) (lf 1532075) (lf 1532075)) (node (lf 62128917192781) (lf 972880885953790008) (lf 62128917192781) (lf 62128917192781)) (lf 9445818464107209818288)) (node (node (lf 14027071633) (lf 8855419039062914973748) (lf 14027071633) (lf 14027071633)) (node (lf 12148170899) (lf 1022424879364341808) (lf 12148170899) (lf 12148170899)) (lf 139103322218701) (lf 14093884496544902398014)) (node (node (lf 14698111115) (lf 8486430117691059191866) (lf 14698111115) (lf 14698111115)) (node (lf 4228259873) (lf 1153035863212032012) (lf 4228259873) (lf 4228259873)) (lf 13134568226422340206628) (lf 3178789)) (node (node (lf 3422871587) (lf 138554572243056) (lf 3422871587) (lf 3422871587)) (node (lf 5302231115) (lf 8191183119025716002848) (lf 5302231115) (lf 5302231115)) (lf 2056363) (lf 3440987))) (node (node (node (lf 1812045835) (lf 8265060173910305767468) (lf 1812045835) (lf 1812045835)) (node (lf 97318390243469) (lf 124809334931478) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353681) (lf 140752253812792) (lf 132506252353681) (lf 132506252353681)) (lf 2023603)) (node (node (lf 7748434236364146507923) (lf 131953878499386) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 124807858847814) (lf 101716973625493) (lf 101716973625493)) (lf 17114603743) (lf 141304291786976)) (node (node (lf 14832377997) (lf 9298239979323086733370) (lf 14832377997) (lf 14832377997)) (node (lf 1613893) (lf 1153003977911222292) (lf 1613893) (lf 1613893)) (lf 128108608413863) (lf 3277107)) (node (node (lf 10773348923201055662114) (lf 9298240002412830916708) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1679437) (lf 7969930276531855818784) (lf 1679437) (lf 1679437)) (lf 16175177933) (lf 3457381))) (node (node (node (lf 1207006484530069517) (lf 1474612) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 11879637135) (lf 1022418281220735008) (lf 11879637135) (lf 11879637135)) (node (lf 186922882973716) (lf 1153029269497610302) (lf 186922882973716) (lf 186922882973716)) (lf 7986815033)) (node (node (lf 5972893719) (lf 138552290541646) (lf 5972893719) (lf 5972893719)) (node (lf 101716906541208) (lf 1022431477910601798) (lf 101716906541208) (lf 101716906541208)) (lf 123710025212065) (lf 3178765)) (node (node (lf 12819112087) (lf 8855464088253328293964) (lf 12819112087) (lf 12819112087)) (node (lf 12027736546106405347394) (lf 1153035863748902932) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 7584161865) (lf 3375425)) (node (node (lf 126455112851618) (lf 1022421578413490188) (lf 126455112851618) (lf 126455112851618)) (node (lf 8707800064226900869260) (lf 1153035864822644772) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114734831) (lf 3482023))) (node (node (node (lf 2214731791) (lf 8855355988668131672116) (lf 2214731791) (lf 2214731791)) (node (lf 7583703085) (lf 1022431475628900388) (lf 7583703085) (lf 7583703085)) (node (lf 12765696389844703002650) (lf 1153049061244076102) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 208915598884972)) (node (node (lf 14564139161) (lf 126459138850916) (lf 14564139161) (lf 14564139161)) (node (lf 12685107373) (lf 140752723837016) (lf 12685107373) (lf 12685107373)) (lf 9445746397716005191840) (lf 3211543)) (node (node (lf 999887088542466190) (lf 8855473096552094679118) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7047028805) (lf 1153035864151556122) (lf 7047028805) (lf 7047028805)) (lf 909387) (lf 3391821)) (node (node (lf 11879653541) (lf 124807187382286) (lf 11879653541) (lf 11879653541)) (node (lf 114912858267791) (lf 120958896963632) (lf 114912858267791) (lf 114912858267791)) (lf 13577312605488242360368) (lf 3441021)))) (node (node (node (node (lf 598033) (lf 1409068) (lf 598033) (lf 598033)) (node (lf 1417261) (lf 1022439171136667668) (lf 1417261) (lf 1417261)) (node (lf 101553901350691461164236816) (lf 7969849224932702535736) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 974931)) (node (node (lf 1543675923) (lf 9371972909123995729972) (lf 1543675923) (lf 1543675923)) (node (lf 31339638579237) (lf 1044959919931719728) (lf 31339638579237) (lf 31339638579237)) (lf 1135030266232520908) (lf 9445881521099734106334)) (node (node (lf 12684894363) (lf 119859250413626) (lf 12684894363) (lf 12684894363)) (node (lf 175926021586976) (lf 1153002877996924942) (lf 175926021586976) (lf 175926021586976)) (lf 9003074085041039229124) (lf 3162407)) (node (node (lf 11476967587) (lf 8486529214475047567450) (lf 11476967587) (lf 11476967587)) (node (lf 6107521091) (lf 936852087324147744) (lf 6107521091) (lf 6107521091)) (lf 7584194661) (lf 3162463))) (node (node (node (lf 5033385995) (lf 119858310889516) (lf 5033385995) (lf 5033385995)) (node (lf 130304007577741) (lf 1022413882771505178) (lf 130304007577741) (lf 130304007577741)) (node (lf 8855446076609906966672) (lf 120959433932868) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 1859763)) (node (node (lf 1243022086067363858) (lf 1671244) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 9002839869819446395028) (lf 124809469460574) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1144037465621479630) (lf 3227907)) (node (node (lf 14832607381) (lf 8412643151291691417676) (lf 14832607381) (lf 14832607381)) (node (lf 6778626117) (lf 8191075026037589147668) (lf 6778626117) (lf 6778626117)) (lf 1908841) (lf 3424565)) (node (node (lf 125906229502117) (lf 9372081023002843512934) (lf 125906229502117) (lf 125906229502117)) (node (lf 12249124497688531386380) (lf 140752253616160) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 15906676909) (lf 3408231))) (node (node (node (lf 13758734477) (lf 126455917625396) (lf 13758734477) (lf 13758734477)) (node (lf 16040468623) (lf 1022431475360464928) (lf 16040468623) (lf 16040468623)) (node (lf 794713) (lf 990910678028714046) (lf 794713) (lf 794713)) (lf 206716105719864)) (node (node (lf 3825475609) (lf 1867876) (lf 3825475609) (lf 3825475609)) (node (lf 11585104751532957909034) (lf 1044959921408114758) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 141302345490593) (lf 3326221)) (node (node (lf 14966841505) (lf 9298239989218691383372) (lf 14966841505) (lf 14966841505)) (node (lf 127007486173379) (lf 6789122477532624715798) (lf 127007486173379) (lf 127007486173379)) (lf 128108608659625) (lf 3359043)) (node (node (lf 3825541159) (lf 1022435872064864268) (lf 3825541159) (lf 3825541159)) (node (lf 1695823) (lf 8560081975002093977638) (lf 1695823) (lf 1695823)) (lf 16040911055) (lf 3252619))) (node (node (node (lf 3288473613) (lf 8412643138097551884340) (lf 3288473613) (lf 3288473613)) (node (lf 11879686313) (lf 140752723410980) (lf 11879686313) (lf 11879686313)) (node (lf 122610379350171) (lf 1153043564356943952) (lf 122610379350171) (lf 122610379350171)) (lf 208915598884972)) (node (node (lf 50031738707979) (lf 139653412798566) (lf 50031738707979) (lf 50031738707979)) (node (lf 16980091061) (lf 17181925596) (lf 16980091061) (lf 16980091061)) (lf 827491) (lf 3326231)) (node (node (lf 1318945) (lf 125358956118106) (lf 1318945) (lf 1318945)) (node (lf 13490512069) (lf 6789149504627947126816) (lf 13490512069) (lf 13490512069)) (lf 614443) (lf 3457359)) (node (node (lf 15637815465) (lf 1022435872199081998) (lf 15637815465) (lf 15637815465)) (node (lf 8781650092566125297862) (lf 1153025970023153712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507191877809) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p23793 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x361a6d2c4231b491ffe2db87fe8f9319cc3e44d578ce6355a6adc20d1ab534663378d189a6b19bc69a4d098a0e3422672c5e719c933d63368cf4999319cc6644cc583de3312121c09304851a8e33786a28d4319bc35046a58cde1a9234fc66f0d3d1a9e33786a6890f19c424344858ce21212178c67305e1122e338848a890719c424144898ce21222345c66d0d15069628681a48a7b142429e45218a0e1482291c5070a4514ee284853a8a73142429c42e98ce60ba2175c67305d50bb633982ec85df19cc177467d8cca19f2292c5070a491a3e336868e8d1b19b434646898cda1a22343c66d0d0d26a633289a89a9319c46a446bb8d76002a199c3650a160ccc3214db18c8602dc0264daf974e31242648c4e809b164c2c8804d19ed36b65d38c1d06322fe26d5c14d028e36a602180609b4f16ac0d98226935319a433389a898730e5c20683ee875f30e418c8bc080db0ebc036804c9b4b17641d184048fff176421186168cff199433f47478cca1ffa364c6c90e8d34ce2d38d329b47169c33cc6650cf1368615382271b3f1d04397c7d70e5d36761ce8c909b37285453782a51545366638081008cf7199433d4cd78bb2109c30b47ff8cf2335c3ff477f8fae1dfa33fc67f0e8d365e3fe86c70635365614582a69b270a9c3dbc7b70fae1d026c8c7b50fce1cb26c7c1b314dd36360ed8a8e9af335e40114d8b84a6096c1784d89804635e402b4d878baa14ea3c9c79310021e9c2654d858fae1eda6c1c4b509f5173e2e7852e8d9f1f7c36780228e231e1c0c287550e21359620e8d65004536062d384ff057e069c28b86791aff1ed43f387f69afb03a401846f58fda1bd26b5c0f31ad51f6e3fa87db0c4d35c60c28d710df11bbe3f786ee9af7008c0298d799ade1b326bbc09f0195259e4b384a3094a25ba4b3c98b0952259a665c4a712c91b6666586d89aeb10dc01847dd8fce1f74313473d8fea1cf26b9c7090dc31fb43704d718fbe1c326afcd5f130922e618388b89adf1fbc36c4d6d81ea35ae04a80309ad312a44b44d67804606dc38c86cc9acb1b3c3ef87828e371f7c38d4d63811e00c26b0c0f70061357e254896c9abb081c1714d5b850235662ed82688cef19dc6484d4f8ce2121c242858d1a9d355e08487c985ee1f226aac29b053233f23a8c7510eba1e72656ccad0f25354e3ae87508f871f5c3e147ff8ffe1d1c34ac6670d2a188416f47a98f5213326a8ccaf0fe1353e31a86a69a9b02642218d4b805e0a1a3bec8010ef935262c8863d0911351e17c8d458212085c339830b05d9350e2b18d4183fa0b5a69fc3a307a534f61c580309a770a6c6804d398b6a1ada646c18502021c24380c7ed0e011b463688022843b19cc2cc821b043a323229bc5370acd1b26364872a9a6f16dc30847cb8b961a4a2c0c7cb0b0134d62eb869e9a671fc43404cff8ce6190414c829b19fe122a3f9c6730fe61212698c673091e044424384850b321fce32082f08d871b0c3f94d2f881e17d2696c2170b3534ae07d84698ce6085c2344d298732324268bc2171a2d349e1d18d2580e21012691c673042e0c342f282e90c6e1a9a690c21705ee347e2e2805f0495347640087928d33199c34c4d1b8ba61a6268cc5d70d491eb63f987f50eb11b1636287ac8cef15c433b4d17821219cc234c30f05e218dc688446588ca00b42344d158ce60c3c3534d138ce60c2c1784d118ce60c3c2f286a687570ebc1d580189a1f199c32885cf0d2934362d686809a171aa43504d0983ea07bc29047c78d921f1c2c04d078b720a04123479b8d8a1e6a682c5ad1a0712a433386770fe21b243c987ff0eb51e563fa87949a030ecc67fc3b1003133f61d483a5003110fe349843f0f2933ee13b85f299f31f044024cf78a16143400c47798fae1de267ac4970b821a32679c5f319e31fcc3fa87d099df324c3e74ced8b8a3302675c6670d2933a613b85f499cf141c32285bb0a4133960388217061609a2671c5070b7e3302670ccd70ffd1f063f387c085a30b442c04cdf80be0932349c6670d25337620585f099b703dc16b4cd98f26335e40087f099ab02a406246d18f9a1b42669c32b06c5334602383c700c1333e0f7819d038933363778ccb8fde1c2a056c0af015a190a664c29305d1331e0778030998b06740e14cc383e207bc1234cc18ce608442cd424384860f3c0304cbf83e600c265ec385006132ee2f78bb8997308ec14347198fde1c6265bc1ef033a075a3b5c7ed0ed510ae21580308cff1b243f8867e996b19b42dd86450d1132ce1c78030996332c433f87f10d921d1c3ec82df0afa189a658c56f0ae6189c16f87dd0fce1d2a08bc02508cd045608a8117003132be4008746995b20043d3443f8d86200a21cc439005210fa655c40d072e0efa645cc8b0915327e27f85ab193d32a60bc825b02ed147e283851e994f1be43ef86e4994b069c13782268eb7199c2e9839d0d26187c23a46c78d8e1d6a651cc930f4d328640187498fea1d2264fc1b30a31327620684ca99370b8c2b9867899330e2c2b44c978cce1e4c3ca86c90d861fc440186770ada1a4a3e4c21105d90b463fa87c8859f0b4401582ce992b0b1c3304c918cd23242649c8010ffd19f62d7867c9923111c23a4c8f891219041774c8d8912322e224844b0031158e012802b050d15862b0802f0ac5) (q (ReplayFast.packedGroup 6 0x145c75d865e9d7b153428a4ebb8f221f8a713cd851c4d3ae63c385f29d6f324c3494cef99de1a4a75ac1a7048d382e2df8e0a9d6733bc2f840b3819a02d405986429d630e8c2f38e9a87bb1ce437543d587ba161c1ea4711810a1c4420d4eaf8532086c1774ead8a5a073a169c0e903e60b4a755c0810d8134f62c4859907b1022e079808b1a793aa62d985669d4f138c27086168dff192429244078e721bfa200c401080d1cce2ee86a684fb1b34399827c9d4b1324643454783c206442a381cf0e3e1c5c360854f036d3a8e0178e429d4302642214e9f812611026fcc4931bf13a762c1858d07b13a6e2e28e189b030c446c04e9996ae3a5e05086d69acf1d5c18e45478a8e15046b34e95805e009c2204cf38b4233ca749c3710d9d3a462d086789d1f161c2cc82469d1b170c745c6470d1d3a2606e8d769d0f179c2024e5b8112396a0d0c1a103893a1627084669d0702fc00080529d0300541b24e7f8e361b6c0294e7d86d211ba73dc51d069539e61e483469cef35bc3904e758e3e1c5a737c0351cdd39ce6b786e29c7702fc71d80ca9cdf019c73786e29ce3029408180cb0df21c12737cd6f00a91b5e01b805302061c0436b4695992632bc34a4e6d8eb21d5c3a48c930d2939ae3358e690b021d3440386949cd318743118ca199d6328416f4e67875a12e42454e6583ee0712679ccf30cf1398e1608e6183f2070a72fc379099202146b24e5d8a3a0d3a72dc04100c139661d18499192d395e3b9865e9743313462284c7174139562b68cea9ca735fc28a4e518c420b7a727c0a501912e1603c80771709393607782b305ad392e01d80669643021403d8b209c930de45744e4781de0b02545cad9151614b457a4cf981d20b522e7c6511a1e33e42e74e45816e0062721c02d05a91f661bf87d89c8306440da4e3f846e070a71ec50b06c938ee37786f69c731cfc1544e378b120bba71ac40d1291332610b8cc89c2b16a470a4e33842e0bc2718c4ff0fb938be1cc83c09c5b193434b4e2b8c3e15dc23a42e9842e0ba2714c1a70559389e0d385169c4b0e442b54e238366145a710c6470d11387e32787dc9c3b08341254e1b841a09a270cc20d0b35385e0d982a69c2b0cfc28c4df3837e0b02149c2f5052637ca664c2f51991384e1d5859a9c2319e467086969c1f192428f457b8af611d2174c2f1025a0ba2706c0410031382e0df85209c131bc405f4e078c4e1fc2702c02f005611ba701c53f0a41380607982d49bff00942214dc985ee37226fec1bf0b7e14926fdcd0d19b234a22b8c5710cf137e61d38c969bef170c180868e9beb0e9c24984889be7085c17742a18ed21dcc3ee8457054219826f8c64d0ced37be36186789bdb08446644deb888e19da6f2c32f068d325e2e2805f07b119de33b8c9708ea200c6f24de98eba1e0a6f3cc9308ea37962bb86929bc7338433c4de18bc214e26efc1a1038137761958360991f34342068c8f0ff5354633c8d5105c136de19f8455077a1de43c74497892e36da6edc49b0d0d376624d84f29baf16ec32286868f0b1e143f043458b7a0d1428f4dd5842e09b26e9c2c3057536e62dd8db89ba30cfc6e14dcf8d861f8a6e6c0f708dd372e2a1865e9b9308441774569840215a23d4c6770f51371e36687270399371610b82e8875f0ebc60647e58b521f926e1c7ed1a51370640187951a5136fe24c84fc9b7b0cfc63546778f2a1b0c33b4dbb81921bd43604db98c8a147a6dbc5c10d0d36d62c386869b1710841d183fe9b0317943524d6b8a2a357622a8d0b8f1a1ee266fccd90cf532e666c86789963117c2654c9b893a17043464c8f8d8a132a645c39908e920060fb81c88feb07fc2b247ef873a11d23f6c4550ed21e5a3f3c45f0cb91f9619f85148fbf07fc2b444018b1a10023ecc32b06c91f5e3328d808fab199465846778cca19da3e6c67119151f163328c9a8f7b19cc647475b89521d6a3dac6731b15173e28085ce8f6707f46b547af8cd63572166c0e905991e962e28cde8f4719bc685479f812232e2171c66b05c5145627f85148a5f140429746978cce1a5a298c5010a611dde3fa87768f171fd43c547918fea1eca313c8010c4d1c5640087148da72004369478590021ef2005c7cd00151c963e687248dbb1f3436e46e78f9a1b9a3b7c7cd0f091db63e6876e8d7f1f7c35f47658fbe1d92391c7df0e451be63ef86f88de31f7c378475d8fbe1db23a2c75d0e891cc63ae873086531ebc194478d8f5e1e423bdc7af0ef516063eb85808f0f1f5c3ea419b8fce066a3b9c7e70fc91cfe3f3873e8ed31f9c3c647638fce1ed23aac7550f491d863aa87688ebf1d543c347398eaa1dca36ac7a30da91cde3d187c48e671e8c39947278f461c9a38ec7a30e391af63f786bc8e6b1fbc3b147038fde1c0a389c7ed0e25082e3f6820a8d771fb435d47298fda1e7a38fc7ed0e3d189e3ec862686531d8419447158ebe0ca2148c73705211c4e39a82908dab1ce4148420b8e52082a0cdc71503351b4e389819a80471b5401146cd8da6008a365c6cd00451b06365802280171b0400546bf8d7e002a35ec6bd001536ce19f85a90782013c12681a70a31346e3338d1a85bf19ac16f42e18cd60b82172c66b05c911e6334847888eb19a423a44778cd211da23dc66908f5145e27f85168a3313fc28c4d878a12) (ReplayFast.packedGroup 6 0x11602280470b353eae1c680eb08cd3ea61f380669cf70e2c73d4f0f83de3c3a1fdc3e300cd0fce1f983fb0b353e9e1c684ed08853e962f186a68d2b0c1c10386949d1b0bf4746425f865e0d32129c25304be166a7d1c093078a011c0304fa181420a9405f451b8a36333a0e8c72703a13e7e06980a51ae335c40644f9d8052045a7cdc1db032206e27ccc20103f214821fec37f07fa3772659c099196539e61c38e789f2f00ec0324f95862a2aca7c9c31715293e4654a831915453e0e0248cf69493292c2648a489d43164c7504cb1888e32c27aec4c915553d0e03b89fc9d4309347be824a9a0f282c06e8a609357170c31583010d121a3c2c985070a12142c10f849d09360d344d58d071eba296c7a1813d049a092c4e58f8d1efa3e0c53382b714be295c3078ea1071a3e3e32d8a609f070eec04080569e873d7418089ab0a0e170c315868f093a142c1a6849b08ca3d0a7aec5c30c560c0434785930c7e04dc099824d049607dc7be8e010579341e4d585c30c560c0434785930db61bc47c18f8f049a092c0fb8f7d1eba38046834f5d853a28ec0938a0b020e3e4405f80d11eba289a7c8c09d19ed3e3e095813714753e0e4d585c30c560c043478f83026e29627c1cf831356170c1808593049a092c4e58d0703ee38027c1c0fb0b860c042c9804f049a092c0fb8f7d1a0e0adc70081429aef03446bb4d078b86164c180824b049a3df4315863f13561a3c15e813314b126ae28385c30c560c04347849d0a160d3424d85930d12142410f8f831f1a341c1268f7d1356049c15b8ac114862ad44ea8aa306ee01f47c080df03da35e27bcc6db03021b3a4d5c63f0c5626ac15e49ad84b627e24d5c5090a0e3e3456089d50502141c285834d156a14244ad89ad12aa26ac1dd845f15722aec1c68ea0935b141c285834d156a256c2a289ad12ae117c1dd8abb157203dc7bac38d08dd256e284854d0a860cfc4ad4d078a12141c2e1862b06021a247c18f8d0d1e1274285834d0c7e04ac02c813d046e0b046838f7515463de45608ab51136144c537489b8a0e142444d854511393dd631e863f03fa0b5c07480b719ed341e1808f83046e164c6834f739ee62b4c1b98ae89b1b3dd46c68a7c9f1b182c2b04f838a0e170c31583010d1e1274285834d0936164c31f85090496091c095813d1f063d1c0fd82bd1c87390c2b34f8781c2036450d4f839f063e1a7c5c45315553e2666181d69f0f2b0454a8aa31486285455a81eb01063cc406c80a106ee0a7405f8f858da21bca7c1c63f0a0e143431582c3057a0714017802b08de285455a845315753e0603e8f7f806e014a7bec5070a1a39927bdc0f108dd3de650a82a514dd3dde55c84c91575391e1678e4705a93dd60f381e114d53dce1bd837715993dc603e808513b93a0e3778e829edf0f441a64f439e86282a7b6c2b71e613dae57484c915e93da62f7827c95032a0454f81dd151d2a060f581e115013d9e1c18e3c94cb3d945308a650986297a7b2cf6515c213145734f658992131c5794a199436132450c4f63870611ba7b0c6fb01953d7e016802f05ad3d760588cf69eb7141c284898d0a9a264a759c59f1d653d6603e803700a61b6636c81849eaf141c28482010ace00b416b4f318a0e143479849b1935a26ac2a689b0935b150c2a289ac9eab32bc39d4a09948228f41528a089ea7144c52d4f5181a6032a7a7cb0315ee196c5584f4d8722159a7a5c2c710e93d2657284c915e13d1e283850d03f607126b5c5a9067e35aa7a2cad508a62bda7a1ca5b08a629827a0c5070a160d2a71ec5091c793cfe57b8aed099229a279ec3c9070e0d2279dca7d14420a945574f39870e0d2a79bcaaf06322a7a79aca63155a0c6454e4f33812610ea798c1f9038925f6348896712f93cbe5348ab106322a82796c2810c253cae1c7860d01321102794c3011e4f19143474f258b9619346754e0b8c92382a29bc3850a6d3c8e1bc84c307c20d546f4841a9e43160c2c482689e3f333c7878f1d8b7e147a78dc0eb019914de0fa85369e330cac1a54f1781d60e0c2354f1581ce0332789c70b1e231bbc05f41f383e6075a66ac0e519a93c3e0ce81c09e1b071466781fb0a753c2e31b862f0a3e0cac6f04f098a4a07ec28f4f078b7a0d0c2924f058b8a0932781c6070bfe166a246c3a7091a121a67fc64119fd3c0619f8ed69dff080407982d68cef111c25486769d6f3adc3f04efd8dce1c1a30dc7e10cc1186630d85830c3112062db842f0c2111f6320847d090208741784efb99b211ea77cc5e3097a3452658c7930fdd32b66568cb09def19f46788cfa9deb19e46e7865c9de7373c3304cff89160ecc67f4ef18a9a1972777c6a90d113afe2d582c703663afa776cebb0a2d1e163c2852e9dd733ac2bc82de88a31cfc3b987dd055211443304ee98cbe3b9e3b987d29dcb09dc1134ee3858e365267dc5a519f53b862ae85d50c213b7e32d84549dbb0b1c14587db0fc6197a76dc45318653b666c287989daf14541de8ed58ef61ee2769c1fb03913b461c5834e9d9f1abc24b4ecd8b960c1c7354ecb99721fba764c27706353b1e10382de9d67172c326854d1d6633aa69fc4211a7d374e40388051b0a1dcc28b865f034e374a75ac26f1d693ae675c88069d8b06fc2df82468f231e443e84ec39cae2012760c54d1d7f))) (q (ReplayFast.packedGroup 6 0x168433c87f11a3a34a42508468a17f168433c87f11a3a41c445f50bd860a3b2285dc3110d4d42e64549099116542de06f837b0e2112b61d684ad090d42d620583bc8433086410a8018a1670eb46924d0b9a161462858c4591c5e42be05c804f028542b619f84ff0732168c6c287790b021f942f583bca15702e422b4b89862a2e220ddc105037542a619f85a90a2a3b5676a8e2ea14f1ca425550a58b6206cc19f8ee30f6e1462851c10b09621212850c5010ba2160284fc5d10f8d402610382271b3e3b8a773cee719f506e680481b8a13b11ec2bf82e2a13715fc1725099867e3af284bc5c11ff5425619b80b908b1424e0428f9ea12316940d9854d1d82145c3108d928f231e442f8508f841a347a827d04f11cd4236258908b821612323a8c75120e1422672d8144a10f0c44399504f8d562392705cdfd1c16413c1e35085821641fa81fc499207d083e14a820ea1071774329853aa1030e241a3507d842641f2218c39d08f5083e1078430a0ff12bc2478d4e878f083483e85c5041a141c6fe81bf078d41f628385bf1bfa41a483c507b842a07540d243b9877217d283ccdfd1c160e2c1a34df38c9237ca83bc30b19910ed60488060865b0cb41da4ded861a355a179c2f31bd934be2e68d2ea0eb009c01282d4937715142f949b7936e150c4dd507385e2163c2cc86a70c6a122a719c30d1c6541b619f906d20e3111c8384db39b0a1de46d94ec18b3e3b02838c39908f541be01a80531ce63eea609c453182541b676c8518a0d70e8c6925069865a166a833c58320cb16341e95063865a0d32830c1fd05a9417e1968346a0bb008c3af841a8a471484291837f065616f41a3505b81e2031282cc58d09151e163c2865e984b07fc1434b87a0b20c4c18a8b86936b15144da4b49985e2d242298c24a0b32fb418b8b92a0af0b1c4315055888e11ea226c099050d0cd619a844c8fe71fcc2cc84869a1334240eb50538b4a08a2828c2110b7e1ccc2f28d110c5241441328cb71a1232662908c990a4941462df82350a421494827c38b0fbd413625b8d169dcf3b9c32e504b84da41260468286a08f069c2915045896a410e038817a9e13149478481c09a4b179c6924d13842e344a820c7c70f9d389e2a6859f1d723c9413788071c4e091a81fc05f031605226a8cda30fe232bc64985a71aa20b8c310857919d540f62d38516a07712c481cc48f0229395672a8678837716e424c842f00be1e941ec81bb19f9045681c8115090a121c22583b3003140e622483b1090540de1d3805f0b8a0f6a218c1bb034910ae218842a9d8715347618f24a06b16d43d186290d113ae62e5859f1e4a153475c503383663b1c7aa8ee2a06306cc1038ee49e0f1fc42bc8f069e0b08342dc859a86c30e141b04e5988423962732c5c51e0a39941254ee99dd217ca6f1c7310ff935d66f18cea886b10d46ba4ec785163b1a817c00b0e0e040a816c4a31d95397e0708e5e84270bec1094ff58b423fd27ecc0a51fb140ae06981849cd315d47344dc3888e370a7d0c0db1f410fee03d83fa9f5301ec7d4502981ae032a756c0751cdd022e100808a9b97078475647158c9e372a282c5030e29066e282819a8da7141436943298a060ca280fc5bd203d3fee17f8ffaa04f13647d54faf89de3eba720c1db1c813af62cf8ebc9e5316ec7944ea18b0a3a82770c5b31dc138fe0fb8e3e970b01ec5c24b21810e2c823d1c5d70f451e7e0fe879e9e330dfc78c502587123d02399c6530e6537f63248dfc9bbb0dfc6ee4cd386fe334a811c5e700e209b2803c297200d408667e8d55021a0bba1e3ce9b078e092280fc49d1e5138761408e1ca03b0c0434641878312061c0184f07995e0b7a109c649037e1e947838213041e006414b80c1058138861d38493090d0bf617e8e208ea31d441724ca18ada15cc650501b872211ba6b0c1fd1ac140661c7860d03fe15aa80bc379010e1b0280ac38d08d5383e0e08e0f038506de0f08513032206da809c355000a019a202c5d90c2a161c20250118bce100a72ec38b1cb9403e07186cea01b16e430a500b8b1e16642044cb383fe32ca804c7191fad401e14a8018a00b0cac73c500387f24006047843a9fff16b41cc83bc8d43179418886a09ffb0a5414b83aa9ff712747454ff9821e043467b4ff7872e0ef27fac2770cfa33c667885f484d70e041b1426384d6163c1314ff38a0217243e342ed842e0bb2793c5bb1e4d3fc66c285189fdf040c38086ec9fdb0dcc19383e106a93fae6b78fbe9fd316cc2904fe78d9e1b940324fe586c2011c1b24fe3806a01d402a4fe1805e11ba7efc19103993f761b986d09fb70e0c01843fb80760fea7ecc08501a636ea36cc6d900a93f5e38581849fab0a741674fd3876e01527e8c6d10e1e06127e0c5e90871093e01b80811af23f02122c2450b12093a7e7c01506c13f3601a801f1ade0cec02a4fcb81923f2620383589e273c4c0c24fb181ee3ec278ec38b069507160e08f1d03893f1e1c4846a9f8b00d40324fc386560dfc1a343cb879610ea233c38908cd3f0604083bb00a93efe01b80549f7b08040184fbb806a01d40334fb987060d827dbc32706a93ed60fd8cbc994f329c7254fb38bc61a927d8c20105ad11b61c684ef08d93a0e6b78e829f5f0e3404b843a9f5b0cb41a445df8402159a023c5df0a75) (q (ReplayFast.packedGroup 6 0x30ec24c88c28597143c2a6856118ca126445f4279888e168433c87f11a3a1fe46c2909920e20e642f287330b4219bc33286a70c961f5414582dd1fe6217c47b820d20f906e62d086790fe232bc76387f91b0a42642d086790ffa1b1c3f88caf0ff21e1c3978779040e09dc13c82df063e089c0cc82c905960a340dc4005800a4134493420b858e21820dec447086104561cc83be807b2e245fe4005a09e001401e88ad0b4211dc08a820b058e06f419042958b9215143278530837b06f4105c4af041506f618682f310b1045616385a107da106433c87f91b0a1e1c2468473116a12bc42890b9091e045414a81bd20f512361f688ae8833168420c84778ff219e220ccd851152214484c88b287db16841f686790ff2106419044738b92151467d881e864312dc19044699182208446682771a5d0c863c38321083717242a28cfb10410fb61f68419895e0c3469843ed8b4219e43fc87870f860b1c1f6830d05e6106443884d509be12cc43e82911a5d1066179873311290fb610885a10b92151432785310be6072c13785e5061a099201ec005209e00f41f6891f095e422a209c5e50d4d0fb625b820b1d221fdc3b990c1064341e44c042798cfa1eb4764420b8222123201ec005209e00f410584af123d082e19090c1210e22d201ec4b70b4209e433c87f70ffa1dcc36390c1007a3b2410542798b4219e43fb8773218209e483c88c484f3168433c87f91b0a42643fb8773218241e447b82791a450c862d08def0fc509e618690508333106403e85f50aee0efa0cbc067032b35cc0c24005a09e168426084470cf21fe43f8872f0f0e347423483b7000a065413c82c90596065c25084b31b3a11d4190882a832f0b2c16482c7088e168433c87f70ffa1b1c3f88d1d0ee61fe43c387c30e5e199440d8277064211ec0cb88b50e660c1418f839f20a615e42be8ff519f602142ab865703321b021cfc03700fa1b62190c2770afe15dc1ce90531fea33ec040855720b909e60ca8005209e168433c87fd0d8e1fc468e87f70ee6430485f88b50e6642f440d4195800a11a41db904f0b4219e43f88d1d088e13040ca82791a56128434e84d509be136c23a8577052233cc32d8c5f062a2eea148c31306322eb213cc5a10cf21fc468e87f70ed21fe43c3872f088e11ec23b857f0aee0e7c1ce84a11e46082c13b90531fea33ec040854d0aae196c20d876508a9082e83c8824832b413c2d086790ffa1b1c3f88d1d0fee1dcc22390c1052211dc250881f1d9200f618280238e662382002c469209e1c9401e84b70982330416582c9058e111c2d086790fe21fe43e187870fee1dcc0cb821f076e1ff43638d1d0cde22d42ee8733060a001401185f30bf215dc6488195010a0c7a011c4470b4219e43f887f90f861e1c3fb8773032e0b2c16482c70ed20edc332854d0aae196c32b845508ae028401185a1041617d42e689168417104c48b402380461b343b082790681001628482cb05920b1c22385a10cf21fc43fb821f076e34743b4827b000a065423a83951d3506562d086790fee111c3b487f90f0e0654230845508ae0dcc2f885cd04161e84255420b814238220cac4730b4219e43fb84470ed21fe46c287f10cca1b0401186d10d9a1d84379871d0416196485385cd032a06642818341001211620ccc6270f8e029c0cc8712832b199427f903d0c4e06540da420b8b4219e43fb8769088e115c004c0a1017d001622385a10cca15342ab865b0bda1b0401184550ec20d04281800500120e7c10587c684f3140c00486d50c4d00f682784470b4219e43f887f90f861e1c3fb8773098233040cb83b71a3a0fb432f86630c3a1184231803d1b3a11d42bb8cf30be209e413d905c807b087c82785a10cf21ff436387f90f0e1fc433284730642173467985f10f8e09e401e90170e02082c0038100864312842d08ccd064217e2666c4c104f209ec85386c087db168433c87f70ee6111c3f887f90f86065c68e83ed1b3a245c259891087db14fc2d086790fee1dcc22387f10ff21f0c0cb87690ffa1b1c3bf84a108e6245c45a85dd0ca61ccc29c830506a20fb418d4935814203647894559999a06121f6c5cd0ab2155c13d85ef07da3e5c01d86e50dc61b3c381846308ae02840804917926a0e8c45547658f061d941a04321876e1304676808506420c143998e59122d33061db85a10cf21fc468e87f70ed21fe43c3844708f611dc1ca8577073e0e748618cc10cae196467985f108aa09ec1b98cec9983111c1db85a10cf21fc468e847b0aee0e7c1ce84771e460e543fb87730ff21e1c8628cf30be2330432e50c5894224d2861c3b71e4612842d086790fee1dcc3fc8787126a33cc2f88663198309ec2308cec8e4b413c3928cc0a0f317743298d148e4b168433c87f11a3a0a4669584a10966367446541978cca14042e485450c9e14c48608627032e0b1c16480a7039a1c941484cc188d2171482785a10cf21fc468e844708f611dc1ca84a10bca41e46604f238b4219e43fb87730ff21e1c3e185450c9e14bc67985f10cba09ec79149358a9a24d2860c5450c9e197a85fc4a1096636744884ced88361ca625587290f0124d62f2866f19da3a6c2848507126933b62f28ced20f318cc68848b38cde22cc834c50720f237f42df85e5041a41a2234d04f217e22b445f80fb209e) (ReplayFast.packedGroup 6 0x430e01690c28333020c0cc508b85fe422a864c49b1bad422e24d908a8d931b2416f50c7804a10ea7fbc40d1fed43162c3868ea187009421e50c18f2e10662dd864508be1da43b98418a17f0ef420584fa883310643f34e3b81a2027c71d50bd896e3602697c5a31a5d42ee1678c36a173252484b888c859703ec16550b18b6a1abc24d868ca15f0a04806434986560d22796c5b90bb63cb2853c5d90805427e20885f4a133105c2d185f48be3172c2f850958822257a461c5d51185384e2ec8e1285e70bcc1e0508f8b1a0f6a845c6470d15421e3b9874a9cab19b472a5085884e12d427c50658b6e10bc1c8838920ca120217ec5c305f941e62f39078a0ff08342ed828104c941f62528c8aa0f301c4133507388be237264ec4a7193941ae2e988829b6b1214243862d1b6941a61068266a0a3161c2c68612847313dc80a84f8845b08b411c859aa09f02ac82d5043893210bc27c503781f641127f9c10700d605ea165c2cb0292102c7f944778cba17c422d8476a05f016c1d483d8a03f03940665017994235d22b7c4470add39562f384688cff19fc16f47db8baa39522b7c7db0ade15d46ba4ffb8b063a741ed83870881381e27f8e071b4538e671c87f69fe7013c1df41b983723c92764c10b1a7139562d98ec88fbb32dc13247db8cca1f6c3ee88030fee39523e5c64d0f9515ee3348693100a15ec4014fa78a1215845814fa59b22369a7aacf1907a53c8e145820703660b947aa82aa9e2715342cf864d100e20140dc8d850ee60a7e28b829f0cbd3a2e17f8e8a9e0b1f743cb84748373153427f864d0cce201c4028d850ee606e43ee4eeb8b3209a2773ccaf0f613b7e32382ff0d113b262ae86128893176c33885b708913af625c90429d3716cc28f4e698b720922710cc93195e3baa70fc501213d386665c8d9c9c17124c81b4e098516381c33c4df380f23e5a1a7ced1069e0e1c30a4dd1892a3a326b9c6950e5534e61d68d389a9316d435486869a7312e42434d318b6234c260fcb87183d349e241812d09151a8e3518d270d4d34c62e983971cd534b63238495199934ae6578ec69a4f175c35c4ced9b821a5a674c10906161f22666c68b1a721a3a21fc43f1a5106fe2df81be99830cfc44c4cad80e2098a652c79b1a5132365ae8c8508a631aa632c4651865317e08c8d12988b12a46ce457b8fba1e542bd4c3b8bb2108c30a4bfd8b4a33a210ccd49043212225f7c3a3084634925ddc5cb0b4235d25d6c3070c9a199c163828b171211443a5c74b100a3baa5c4c57d1cd12c462ed8d2c9377313c6208453169d26061c58f4092bb176c78248eb8b8223aa48bc135162123c631486a091d7127417c868c918b12ec187811920e5230e2ae8614916b12ec225c10b1c4111261d384931bea352410cc449089608642cd48b38bae12f42118d2687370e6c81748a988460e8c1eb485b8502423a3d6c4230746325a3c9c387069d082e18884bd1f49008e00286b900461eb42e08ffb093a262422f820b059e1e4a3d6c6b90b823fec24e87ad203e0b3c46e885b058e117c3c9485b90b2117c4128855101a22a425e908710bd209620884a3195a1e82411c2c721211eb635c85c11ff612743d6845f059e215c16387928f5b1eb4167885b11e2424460c830110451eae10687a48f2711946174023804622fa234c5c313563862011c02311c5045e1c4834e8047168c08b882508be105c011879311521794475865306221a9c25084bd099611a43c387aa8f272084011c41708be1e4c250881f11520c4401148a98b9215143278ee68a4b19142dd8524912b12f43994117800a045c412482b88be42642a6882b1b0a187c3f4865c822f045c46d47d5858e216208bc45f0d720c04223882b11be1f5408b8871858e215a412c00511b91e4e3c98d28822f105c35c85bb0c8a117c08b90751f320b5401680f7104921460bf814290570cfc6ae9098904b110c62247d58cde41a208bcc17182a3e9c1c681168f5b0b1c42d47a1894636723b2c5e521751d862238dd08e4b0e9c1ec471d8fca0cfc76f4713884e349237fc5011c3d14862d98615194a148220cc41908a91b662a1895c837f06fc37f90951be517b60748d40800b001435688e688c311842f64659814200dc03e8c8c8c3b0a2468945ed88c63f42002d04f0cea001435845578b22190a209c4b50825140e05c814489bf401c32144af81c23d62246c3ad090d11de20584f488e700f45f7444f8a260d02218c62d0911106e19f8ff6883314fc19b851e8827108483543ed86164112190c0db08ad0c3619f90b085e742bc22c42cb89ea051c22d90aa800b00144714279862242120dcc65d089e3af2002c005209e0c4413c84b703721ccc0c585a10cf21fdc3b987f10596199417942dd8b9226ea0dcc1b9096e168433c87f90f0e1ccc16e841b11d50b7639985a10cf21fc465787f90f0e41fc07d87af08e620920dcc4b70826130425b87330316111c2d086790fee1dcc32587d5061a168433c87f11a3a1994838839903720b747f9882484f30c44827800504f20b2c25b87330b4219e43fb87730fe219940c582f385e60c3645f88e1093217242a290c1052233ca179cd1d20e20e6416d8ff311c109e618882790597421446d42798622413c0028447096e09e42f287330cde1a9c32587d505160b2c42b82fb1c16)))) (q (q (ReplayFast.packedGroup 6 0x2962882c5070a1a08d4880c1f7038543f6851868ea1d306cc42649bd8a0e14248748561137943a687490fd21ce0a7428389b90a1a26ac42681c703660b1c53646c9840e0a2c18c83150d92369a874c8a5220243a44de82ff21cd26f628389b90a1243e44de50fd8a0e26e428489bd21fa441488351218516081c0d98da71b3e0a9a88dca7b0a262b42889c5910a0e1614285838722230f641a651058a0e26e428489bd0a8644144d582ff1a85441e28389b90a1226f488085610a86141c4dc85930b0a441c79888a514fa06cc426824902822bea883c2ff220b1ac47d351018a0e26e428489bd21fb150c2b08ac09f0702c47c150f98a862c0a874c5070a121582873c0050d6943361c78e00a0c716242c786129ac70e346b14e579cae1fda82cc5a11a05405e5df8c7d098e322280acbbf190a132463e4fcf9816319c18b8bbe8c37193425290731bce186a783d0730cc13a1e71c8678991f128c6474e678ba6439a72fc383071a0ffa5d4c3831f9e3c6a4c4c989094a260a256c48f0959231e2618ba8918b046446286370c82231a0cbc035032d394e18b8c3c9c3b103463e4c3f8d6e40725a6cc3f169a114c6254e11860e3b1a352c5e30d721a9225bc4b7000a3602281c04f0a05380e1d18e868e971cfc3a544df822219c42c883b309bd155e33885570915380628485070acd36962d681149aa3081c18387468f3b16d476f43618f3620243ce8d5322310cc629e853b06620d8214cc1fb0385086e14c821b05e134d608882c1057a07e47004cdd8d06380c2f9404380860062650c5e90d6d3166312861f060e2e3e65090171e0e19e2478c967130d1c4e2638c588af31ab469a42b587464332088c8f10222001488d87130af218a446e88e3056a444c46d42b5a202368c3f88d1d0af244443d082b51166232a478c8f10af1231e82c86a68e2717a438991050af11c4e2bc8629220d118e2dc8e1c8643118c19086628cff169c7298da28c930f4c0a083d68c8f448c3f245798222239a18ec0eb20290ad6088894d056a0c7488085a70af2128425e8e19127915e63148764863b18a488988c0856b191c4a54111856a38443168649063a1c4c15a8e11094204444569101056a3844250862d060e354407d8e6709160e9c45e431d8c9a440414e85a9067e1c4c68687f90fee1fc43fe8d850ef21da46498caf0d8e231c67585790aee0ef41e08081171e22b4171867f0c4a115438e845908be24d418e4b8f856a43f470848c7856a18bc1838c5f11591c4e15a862d21d2191c4b64649894e44822aaccdd1a490ad670882b50aaa12a44654555856a446c88085a70e2619344b285d305e70c1c6ba42b59c22128403888c71b4a17a41ef911b2202169c32490f9084e34941ca90632252236c19f8d0d088e43fc3fc87f701f636143bc876903161f947ff82f308aa1c742aa8e5f056a2e3a87cce11094201c44638da50d22191c8398465093e1acc64248c7a236440489288e28e271c4c83b864712511c4e70884a1220218bc3159125224e129425488dd1b461fc468e88ad1a2603ec82a90ff072a43e44638713117943e620990f911a944a64658413117d449e83b891ea24b169c2a68da30b9619343fc87f70fe21e1c3b98c930be6197c1898f24a24735fc68644778fd211da7aac5b7074601c42118f552021447e115807f044d379e68e8de69c23384488dc64711c938468808da31c22448c880911b0c9a18b43f88c930d2643a42e988aa9c23449432691010b4e447c7085125a202446c3268deb115d446e326911aa24718bc62f5121a06a237288fc3051991446e6d187f11926446a88ec64d22370c1c34b5119860e3942111c57f0445394634c86970af2394288bc26f04d1445629e8566a22712ec3b251119b461fdc3b487f90ef2111c19f8dfb1ffe130c22a4dbf885e36fa887c5670c3140fe0858df48377017c217903f093234f40dd510d888e0cfc22c510b896a1002884cd531016346a76ac33f1daa3852883c4b70ec9441632386290d721a82816c44720590c36223830ca207001435c51018c92237a2b5c0fb21fd0e161c281fb0ad543fe8388cd91a1943f625081118c5e18b417a811105de166424550fb8932017c2e28480a1f316dc58850f7860e33ac670cce10cf543d632785a10a8a3bd2879c6910009088e11183c09e273c4c3e54bdb981620045ed50f19a523b6470a436587060d92877c095050d3ef61c78fbca1db0b1c32f4c83893a320a875c6a908ca3212874c10b1ccd439e3268692a1cb01c420150e38c2a18642da86b2811b0e240468d60a1c330245a184531801437e18b8c22a1bb024414350db888e115285fc45b08a642fa86cc0050d65435e1d1842307a530562618c149aab16dc689863f1aaa2c4269bc4230bb234da86ad03d1afe368a869c37506f23ffa762c20d05020bec76250c587321602859cce71e1e14ea851c49b0d6d3e9e2838fa6962319cc588444f86ee113a461c5b3118540d624790a2915316dc45444698cda11a275dc4b92165388e2d58e229b271aa481a47bd892a0be408882ef0c5e43143de47158b56388c0d98d92878f16ac2a18e231d761c52196c5db05020f1a025c04b065936d624d810b096236d2868c38d087540762e1901c890310bc1ec83d51d3a0e9478e8480a19f176c24050cd88460ffa865c40b07b1) (q (ReplayFast.packedGroup 6 0x441415e8f7c984b285c06d81df039629cc0c882a5039a1c8438f871922821c5c61286c10aa62b4a612c5070a123e3456a49ad86d238047b9471783be376c53981910e2e1c7c0e647178e2e376c53981cb058e45046128e41146209d454b8d8f14b60c5403b89ad158d363e0aa89f900f6363c5664ddb9bb62a5c041807f207b296c80cc9d91f2b04d455a4ddba20a2ad2612c1cb058e077c5399141032239040e6821f04ea1c9c54b86fd184a296c6c78acd010227646ed807b13f1376e2c885852256396a6c7c5070a12406456985430a9a2b5430788fa984b01f455a8d7713b204ec50b4ab183fe182c2b24a9f81b202fa51fca7b043e014a508c319152d27ce0ef81cc937b01dc04189f280b3164c2c280588faf3e5455145f383ea433228aca2d0152284216ac5f3137a1454182858b0b261f5c8b0826d0a0e23e416a863f0c56448c140882714f62ac453f8ac3062a06cc5348863228e0afc89282f0937b1f5c16a89ab137a363c55885850c561a1c3448515062a04e453449bd937a1f5c4d58a7b104e141c47c8a7d0366457c56049bd8a1223fc283854311f11f5e28488ff0a0e23e428a82d50fae150c5578313153d1f5e28a83050b16164c8ad82648a2b0b542c2862b0be614547978ac30fae04e434347d785aa17cc28a8ac31e5e141c47c863f0c56240c4de853f1562368c3fc8d85207a069c8a290568a2b17cc56185f30b0a18ac28a890313561a1c3eb8c250c1a28fc47a8e010722453a51fc5f31bb514562f9850911fe141c47c90f90be6448c306853f0a0e23e42d3910522c209bc16a8ab114fe2a446d18aed03ca06443fc87fd1b0a1b1c28a831f06e6037c0428dc68be7142447f850711f21f5c29f91571206169c6d187f90f0e28fc137860b0be62402679ca130632284251fc5930b0a141c47c915712061f5c29f8cf31b461fe46c2903d034e28fc12482d5026a452251fc50711f2455c48187d70a7e33cc6d187f91b0a40f40d382d50c7e18ac4138d8f1c46218c15f8131147d455e3eb89ab104e33cc29f850911fe141c47c864f1d7e457a6c7c60b184933ce3eb850711f20b5431f850d0c5633cc48189ab104e0a6415d8d8e99e714fc28488ff0a0e23e486a81a722c609bc30589010b9233ca3ebc50911fe141c47c85430a0e23e43eb89031356209c560915714fa06cc8afc2ff10c5455e4d585070a1a44148af81c68faf141c47c8ac11b461fe46c2903d034e455c28388f905aa18fc3158f3b0fae218a8b1c50711f20b542c9863f0b0a18ac12382bb104e363e6c78862a2c3142428681f103ad3fe631f8ff8a2bf164c2c5863d0c7e1424286850b196e0ae4133826500d605b40b38e44937b162c2c2861313794496286850b009202ac00c4c25a24a30928adc5090a1a07d40eb45f38b9217ca8acca2b147214b45194107820e33da87ed0fd15ad26be4d78a5c85ab0b547518f409c9339241be837b15c139267248af49e7b141c2858f3ca1fb2ba42968a88936b141c2858493069926be529852d14cd1b661db834c85ab1b6416a82b11e610b5636c9165136a390c8ad89af01ee457c16a49afa2b6141c87e86d9000a26bc22f8af10d0a43628a0ca731f362a1a87ec6d921fa39348ad916121b143f687e81f3228214248b191590a5a23fa8b2c2b3059d458e0178e3c83e7142428681f2a2c31b642c286851d160b3a8add15b14454566565851314e91b664da8e430b1616148ac86d922c1283653c84531419398e4ec884b93be114c4e246d9a2c618fc283850d0c560b3c35989ab1cc643f48b186b3059e1614315868f01de0adc09e90610db2212a8b1c9b522c61abc86c5163a2b226d4721858b0b0a4586309906101de288a8acc9b51c86162c2c280f71fc245648afc0f70b161614276915da0c218527f0c0f705ab3f8416a515b81ee26d4721858b0b0a45668308612a1fb26d4721858b0b0a2c0c87e80f705aa4184017861509da11ba7fccff91a2543f67218ac11c862b4c57a90fd22af04fc57d50fd88a628824dac50d0a0e26d40fc81c313563cc415890e7158526d68ab89b50b0a18ac87e86b11369455e4da86b122ab0bfc167515396062b542898a7ea2a33d4c53349b59c86141c5818ad514fe144c4da89b8a26344c454d50e9937243a44524e438a1208042838e429dcf388c7738ec6a25f0e44700510184024332700c1ff1c0129ee283850d22011b6628485070a16127436c834d067e2ad2425c84b14de1a1453d484b9356141c425912f13aa1a144f0512f844a44bc54a514f82723cfa8a6c9d5156a0eec55c4f458a0e142c7a0834d0932444a511cf451445452e4e58a55044a29428a4c1411e6928fe883813f1e6928f651e8a3f044a272202cc0590499451e31f862b0606451609882bea2870bc4181514194d6144c543513f898e0c7a89ecff905e144ee1c38f40a27318cc31f86390a1218ac1c083329b2f365c6d14f539ea6294208dc12f0236013289bcf7714b144d62c9858505020922899c2a514f1376e2c2862b1bb544c65088453152d44be3428a9ca25b18cc31e863f0c7218ac09981211b61448e28385090ac226f689189bca25704dc1e94aa194fe2a8411289e6a25329fc55882a51445449e319863d0c7e18e4315815702a636c2892c5070a1200a40138564a2472c0c2a689b58a0e14244da51079f22) (ReplayFast.packedGroup 6 0x143428589b100d600620abc04902ae280409c89f68093055c00185070a1627b478e913b14be141c2858049010229cc4e5408d860e2492024ca1714a201248128a61224a299c52f837b03ce1434285808d1396010400c809d0152289c06b8dba811b28ec5338a5f06f629440f385070a1600dc04686cb1ade1b667e9834c811b409453080e301ae295c5138cd505662962024ca6714be0dec5058a871396020452d804901b6037452b808d14c1012650b8a5114ce079c283850b0d9635bc0248a3b0db23efa024c50d0a1601247c18019144e02746dd4a5b94be2a1c4e580811416299c1bd8a1714a2079c8a58a5b1f06289c06885070a161b646c44a5b9396282c51d8f7f0db61b3c06e8a5a950f142c2838a73869a0f445314a5ba04a2982518c65b14cd285e5338a1714ae40947c74a1794ce44ec52f85070a1a142c0fc8f311eda070c14e82b11416409453080dd142e3dbc10f837b0b2616144e5824b01023a0c08d825714a5285e2c88c9713c52766286850b008200644d8c63d0c7e041c0aa80b684d3162c28385850a121584700861682af000c0ab826900063d041c3850907be334c4d889d90a16141c1a680630006285c319863d0c7e18e4315810702b236c405b805b19ed26d617d81c284d314241ef8cd314ba0f8c4da41578006141c13481571e3229720abc0032276055a083c105020d055e0018a1102ae04d455b41579422278c2c8858b00c6100c0ab497d8a0e3c6456b4269800625f44da913b04d2285e0978133142d09a62c580630b2628c4134916104d909a6031858b0b2609a2518c0631462449a374c7270dd11fd628385090fe9291e1b7900e936b44ec52f47f58c1a1fd24bec00312fa298c03d85070a160d341db83d11cde272a4bec0030b220d442c580630816100c283850b14620d340abc063142e26d48128499225a0edc319858b02ae05643538ead12fa0b52518c137026a2af250bc5910a0e1614285911093c7141c285834c92fb277c4ee89e3098625f2508c5071e3127e6665897c93b32b9c1f18adc808702c402149b187ce0fa456b46099ce6014a2b2c5070a1226c2230c0a919ed0da630485608007000c568406781e23dd2001c003142e04fc55a40038006019c55280b903d2079454b8d8f14e5000e0338aa513b21bcc0018a731f42118452340438a1a142c02140038aca2b34001836900ce2a9406d89d90de602e431f862b13f20a7415e80bf014244ac52349f980ce02e46c78a97154a036c283850d1e8e071c569821f1ed1000e0338aa5010e01ec54b89f9000628424ecc565207a2762508c257150d27662b28acd06d2019c55280db0da10da61b4836d159515960338aa501b602e431f862b1462291c0508565053a0afc05f8d8f0dda2a5c37089d91be627e24ecc067017218fc3158565057e363c54b8aa506320c4c52d815b158d15960338aa513b2296c50889d914b6019c5528acf0aca27e2567c31504b62b1a2b2c9d914b628c452380a100ce2a9406d8565017e1bb43708ab180ee3e5a4ecc067154a27640019161150d27665588a731462291c0508067154a036c2b280bf0de61b7454b8f9513b2089451f4ab19462291c0508067154a036c2b280bf0de61b7405c85070a1a363c0e38a97043e28fc4ec8241156928fe01b807f00a515965188a4700ce2a942b280db0172141c28682a514e62ad46c78f47038e090454b8ad3043e276403f8f7f0db6376c3674a319462398452d4a3180ce2a9418a8319158e2a5c12a8003150d1596283850903b207b40f48ad3152e18341c785648e2f16a476b406780ce11868958ab484cb13142304067947e2ac452d82651ade291c38b89d90142019c377858b0b2202fc00d80dd01a23efc5678a31204e0edc1c68faf1c7a01c42044a3f84ca35bc523871713b228fc56a8a96947f01fc51f8f7e95ab2ac452d829d01e63502558ca470e2e276403382651ade3e0410f8a3f152e07f404c82870c1e2b5238bcf95148e028413286ef14b603647ea80be80cf07cc543903d00ce2a5c0ee8f7d14b603645668ab10e2e1b3c372827d043e28fc55a89d90b22161432481291cb6291c7cb89f89efb019c54b8265207a35bc80c8a3f1efe291c730c12115a128fe283850d043e08947308a7280cf019c87c8a5a80cf3df44fc8fe713b200d413281f3150e40f438b8acd1ade036451f8a731fc6076c367870d0dca019c20681849fcf3df44fc81f3150e40f438b85070a1a38fc53981db156a04a4523803b026a296c06c8fe6953f028454f51238b22161411d814107a6396a7bec1f3150e40f4891871721f2296c06c8f7ca25704b45684f7d94e6076c7be512383fa09946b785070a1a3cc40e18e3f053a087c4ec8e831efe03445238f83146143e655a813915a140f65668081010a40f238bc3690e2d09960f982651462309637b8d768e2f141c2848c2484cb099438b8a969ee701d47e2426584ca2b1c2c5859304de05b41334c258bbe3dca132c3050b16164c38b82649563141c28485e90bde1584569471781d2418208dc1e10d95000e612800301be035452d8a310152055408d40038e2e2ac40ef85070a1a3df453d8e3f043e276436586c11ade1c7c0e6800300a53df653981911b8d2ac656a85070a120da46ed8ab115a5376e1b48371159738f45654c25858630946c7c63f0c56))) (q (q (ReplayFast.packedGroup 6 0x1dc4e18f83013a1184021807d00ee01ac4e1409d80fa010c01080771386095c4e78f710092279402c89db0a5a0004283850910a244144e6808d8a2623da021c0850086008400089b1066e448c55c404380ee010c89c89fb000200840248a050a1a141c71f89ef0a2614248b089f10a5a23da02cc3f70385010e0218041020a33da021c04119ee008412b80490a1a141c71f86330c7e1424021807104b61ed406381c300b205bc0ab876514d629d453882d50a5a023202cc09d0002164431e863f0a12289405b8a29145628cc8ac813d03220c9c6e589250912016439041c38a12142c1354157818e01c4010816f227218cc3b282d50c7e18ac31e85570002144c12b85070a12055c55f8a85156e35a4296899e82af0004289804104ae007c0398141047601841db81570ece1c9c5468adb0322372a0abc00106820c9c56d40c7804201040218cf7013a095c024850d0a0e38fc00d801d14722a3c53e846114422c0c30780c7017e1bb438f8fde818f14342838e3f1e761e7c56040598002141c28481910a261af407f899e80930e3c3fa4043808233dc31e863f018e02dc021809d00360322021c0210276095c28685071c7e007437e8727150a3f7c53740218106021431e863f137a274454c804119ee00840638a9d025604f405b4021945a010c31f862b0c6618f40b78557008233dc28a80b900020cdc8988a9d079a138472d89ab093d000e283850906d1000600190250006260400181571e7a01240bf85070a1a000402c81d900422bd416b81eb1e62070c54d82b1135638fc36c846309821ae479f40218006055c283850b1ede01641a681e1083e000400181571e7a01244be8a89099200824bec1f300011b66283850d038644142318f450ac90086010801d03b2141c2868a0f139e363479881c3053a087c7418fd6869b000402c834d1e620ac4560441f80b200047b6834d83e6363216bcaf503ce29e202cc0010006055c79e8e490092141c28586d915c22bd404282d712fa3dbc7b68f41069a277c0938029005e0edc5258fd91f7e28d436f84610ebe04fc02c841f0bd217bc1438a9a92fb1b644be8ad905ae012400181571e7a2b840428af51f0e3a4c50c42d793a61b644ef80490006055c79e8ae1010a392416b83b713ba292c7bc8fbe93bb000c0ab8f3d009204b47bb46d9809228440c180491422000c0ab8f3d1c92278c07085070a161b2c6b7834d0006055c79e804909923d9407083b707a2277436c8fe302d227f250dcfeb0d95284600181571e7a0124283850b1422055c0018f3d1c92012407086cf14331c340c2804894233dbc7b849e38092000c0ab8f3d15d202147b580e11c923f424e9c00302ae141c2858f6e8003000c0ab85070a16278c00089d31ede27924e9c00302ae278c00085070a160d341e889df0cb6274a4f1c5930a0e1614284850d03b2278c0f581ed03ce07845498a6d1506070c8828f8893c70764284850d155e077c0eb8a8e8003278c0248a410006055c79e8e4900022bd45748aaf009201f400185070a163d041a68f19005200bc1db8adf148e36243c18f37043e107c4fac5e9050d000600181571e7a000455489e3009201f45208e4914222a9c74987830a0e142c7a0834d005200bc1db8d89083e087c13b85e9050e2a4a000c04900fa290400185070a16000432d8a1b069a3c641db8ad91d261b6c4fa40018092290400181571e7a3924508865b00022b624f1c0491482000c0ab8f3d1c92141c7b589e31432292455580011e322b62000c1ed009201f40018e930db61b2c37785070a1a142c7a0834d005e0edc02a8d890002087c05f81c322652926024800302ae3cf47b584c90cb62aa24beca1100051b66024800302ae3cf403e8a4912fa00dc283850b1d261b6c36c49e3809201f4520800302ae3cf4283850b069a3c641db8127149200dc02a86db13c63a4c56c84c915ad278e4f181ed1eb927d602a8fe3006e27fc8928a4a93c707b40f38aa91eda29da0abc0030a0e142c78e80032276055a4e8c08300fa2742450c0e101a628d216bc9e30005055e0248157000622847a0802d13ea3d2446e85850b1645742c282d71d16282687986b091433d240bf858b0b0a13f430885651605055e0ab88a093eb00bc7a048a1809226c45208e491e9222845028a0913e9228602488a11483038451dc0df155522864508049136239247a480030b22141c2c2850b148228ec0919110948327640244a3b949e2904504c1ed1fa1228602489b11c923d2400185910a0e161428689e31f0e0f6464b8f41005e070c50089d9141229342c2800313c640bc67b809d0b220f6402489b1025222847888a149413366c0948a0893b306547cb49b1810a3d0a450c6cb1b1a1f5c12a8f9082af01240ab88a11e9205fc46e816f09e92286001858513c640bc67b863f0c5614342838f41005e164464b81c3057e444c31e80b70252366c450889b15f52286024858b0b0a185412d87d682af000c0248f4902fe162c2c885070b0a142c892834d07b2325c09d89d919aa055c3eb825b0c2a05cc27a856482af293c574909314710126001804902ae22847a089b1025e444a50bc4f113ef183c35c49d98c7e141c286862b05763d0401781c293633d044ec9112931f3d6c2a28543131d22860248157026626c244dc5091136150c2a688a09363) (ReplayFast.packedGroup 6 0x2e040ef8b98954b03ac7ed4a9ba052101c1ad4953888e186a097c2c7025e19e24a7c94112a61e844a74a9998fa2c6c1dd8c6a93f72ca41f18c028af727ec5fc45758aea15ea221c38708852a5e07980971f791d1e1038746833f067c0e04a9381ba03840718b388797024c1c383ca895f132425747398e721b7a12cc0990c1a0e3c21e422d833a09641c5851d198a08b467e8fac9517027c7a846658cca38222f3c5e721c92a260d181d6950f0a2c43146518ca2238241ec417107929f62e5906a899b1e9c2664a7983ea00c2444cc410f263122443c889094a221a53bcea518fd20f6207883c8f6f385c3db8c9e93f3144c4204967898e131463d48f192ce27e4478899c94eb19348764a7385f23aba538c28b05bd137e1d884de823b0a2c08e4a6d888e0e6419f8e1521e229ac3dc84c30ef60ef2535c33f1aba3852345c68b0d1a18bc71b43b98b96081c13b83070d2a289473587cf0771299e0168dfe94bf2c345d983bb177129760fd8201057d296e16182be82fb05ec78a817c94a70a2c7184a518aba3a6a197c32f069502be24480af0189293e2da85d70d521842524c07f0da129060408fbe86d3129c1b442ef85de3abc31f829b1c2528fe24a8df68aeb15dc2ba8f04947302940814a35945212946524a33894e1a62518c4a514521a5c34c879b1c5528b603a81951ee528ae038817687030e041fb9000945312944048e2c85c318941704a25840e172c13b8d7320a5288e1cc8efb1a19288622b866101720b0c15e40c381860afa50ec04500c128661c784428a6b14d465b46c983661b248908d95062e34ac39d4a1195621ba637481cc941f19a4862434581323cac1a28440935f12644d74a0d870e10f2505c0ad20b528161558d9f045527fe03f81dd1af228fa4fdcb15044a2f524f8c0d50191186e260861a80471a4401141998b46066220dc5a9083523c626088f0844715cc11149ef8b5640c2198c58d066127b62d48ed493d716a483649d181a227424f2c36b1f6d1b661c186d883b7076c7ef46098d521822462c30f11890aee08882ba8583044416042bd82220af24f1c1111ba512062db848093c3199470349df8b1a3fea4eec5a51dc90a4633490ac807b0a4401e49db8c9a3b0a4adc95b000127661c881ff1ad9274e7d484c70329274604f80be8a37044428d49cf87761dc24c0c0d1013e26047b049cd974e0c5460e49c98b2644f24e3c2f91e4d271619f8c68938716ec74549bd81c2037c33049b19a523b643f249af884616dc1d183d3066e0004588499f81d63d8a15fc111057d263603b89d893031b9c3b6901292fb0dcc04280df0d95251e078846690a301f40428b168feb32cc30685628f7b01c42f3830b1ba91ed669e8e9d07aa092428e900c8ee301f47df411d840e047438a83131dcd1d9e3b38bb106262e6a3b3c31921bd1d963a78d530f361ff42b8847a885710ac64b472180f60f8c03446d99d023c6a35eccb920a90ea600883a9205e3ce41ed468f825a302a304c5b50bae184a28ac64d0cc1118619f846089e32cfc5aa84c916b111b62e58cfa88c319f46bf8c9e883f09bc202437f836643521b4cc9d1946399a1b1c4a71ccd0d3610b87bc8693037c5a3434180e2402c81142d7858e30da0e8c3951ca9055e01a80750c123f12097cdcf0cc504767d28e2282270cfc64f40c7811e031a082c37f069103d6089829b1a25031e1c083f7087902762d48f00811b000419b8a22803b0fd40e14007800e008400e812f027a298a00ec0070042007408e812b14c500760038021003a02340a08a58811b0084531401d8c7a18fc05b808d000e03d409b801d00f611b4572401d803a04dc500408d800e023409b801b95e2006c50e408d8042007a021ca6108a6282a00fca610036282a00ec50d0a16383200dc4530001001e0108001066e027403f8043000e295454e81332261001e021809d00ea0084000800704ae27b44ff845313d604cc5004007811a041402491390042006c00f801d0002031c0a88a53135e297419383591f961dc400381d082a303cc83040c7820a012489c850922b22382046c1050092010c0638021011a055c52b408da2c2012431591390b0a05440468f4f142e04c4099868e82af28c4530415194f626ac0248a171e9d023600085070a1228348398a8b011a2bd2082c09d00ea02040108a5f13fa18cc2c585930c7e056c564815d02a21a9c17888ad060e0b52021cf67020a027403a8081008627f40108a5f0b1616440ae83fe820b010c04e808100fe2a6403a89fd04ae008452f8073020a0e441c190fd00020cdc2c8858507ae141c28482d6820b095c07a80010a0e14242858363006207dc0ff8a7715d243f40464043818e010c04e807f00ea00844f68a5500b200840248257135e299c1c6807300020cdc2838509131a3d4c6b081f71b1e03c46b140c7813a008408280c702ae000419b85910b0a0f6c27484e714d1055e03f807500420004283850902ae27b452a804904ae26bc16bc947067e26320abc4f109d22bf2063c09d010200840634105813a02040109139018f062c52f409d93c200844e5813913a9010e07a8f748043007c000807d00ee00840218f711386012412b89e5139e01644ed83270a5a02744e380c7139202941ac84071ea1031e000805913b60c9c89289c51f9235da04ec07d0086)) (q (ReplayFast.packedGroup 6 0x2b62567c37b06f22b3a665c1710ecd2f3e0428fdc974b3e9c894889a960b2c146658b0c974307b40f38bce973f193c47f4a9397422e7c5d2434986922a4c5c980db01be2cf240ac819102a129440941c383860f8a5cfc4c509862e7a61ac46517792a261c38a88982b305460b4c29986a30bc2618c2899e312ec35c8d808d4b12f43524cef836616ac1154bc5897e2f1221fc5d3095210fa3e2c7c51889336608c8cee98b31934163828b060e38846b344cd9bce1332208c411127a105c4b54411882238d2623c2070cd6387a5d2cc4709922e924dbc40d21291f2e25087ca8833106444f49b380e2356a28bc59f0a2d10fe326843e91e70b3c1638c229013153442047c58f36202473347658b6a1abc3434717834e153447945e1877220ea297cecd0bea013c1ca90ca866b26cc4db40b5816a0cd21a0c281201a41a44618536852b03a405941cb8b92151414a852f03960d441a042e198b20c1c3b287c519b20b8229ec33f0bb616e41408f2d0c2e14fc205871683ab17840ea853c853f1dcc2cf854d053e38c2170c2e1213933be7fc80f506162c4410d8d0099bb153471147dd8b720a0410687dd049117562ea861697e30c5c5dc4bd19aa61ff474849cd939a30f25e2c8f118a510262c59139081116362c3858d0c212b9e5738bc517a2078c5f84ccb960a01d459249d38da21b2c3798d6f00123dfc14e89d2978b07ac5e243e380020cdc1f14c1f88fa12225e0c02f00562f02220c63f14f60b02012c02d004a11025cec60f0885259e60f89671739307e4b38bbc97f70e1c6f24b7d870e417a5b6cb6d098a2df25e0ccbf1fc91a0e2c3858d0c29181634186050d69286660f8b8717560c645fd460d8132183450c4b9d9782130c5dc4b8d81423fbc0044b39973a2ce45c64cc79ca62fe2662c0a11fde2a7a638cc71115d278e2a689e2997310942148cc6833f3c3c0cf9022868b0d1421c4c6d86e231b2658c0931b5132963268eb70cbd186e22382c70c35294e3358a52989741cc6254ca3821612221b4c45f06d11a3635b868c991316bc6a8448d8d8619f2219c10b091910b6219842d006131ee01690c68f233bf43c84a7f977e32142628c888c07024c50e419580ee065472545fd8bfa180a518c5870b1a185a2b2c5651f4d203e000833714fe2a4489491531f351ffe2ec842314621ffa2eac5d518f511ce1528225101d00f601e8473172931ee63d910e84d3162c2c282690c2115d62528574993b1934183828b210e32522bac4470ae9325e07b8d408c07180c2cd4c818bb2102263dc391071a186256fc00106ee0dac56f4c778c9e3252639c2c710a928c6129840285cf0a6c1738e128ae330dc18a8c66850b0a0c142803086c3316418384a514620d8440184750d8615c261dc5b718751fb622387ed0f411d6e33d87f11a3a324c3ad47a79bce1e9a638c28b10b10abe0fb82ae98d33f8c7398f72985b17a412e4add95ba2ee212ec5631f3a352c237425184a209742cd4c218c92127a33fc67f10812ffe01d83a897c7331417d8cce97bf128c6584bc583ce07b40ee8ccf17892f760528f5093a7087c18143a9810a274a02dc05b07512f0e0ad9126832f03640cb434981b20d22543ca8711752ece0708e4e8773168c1dc4ae783d22b9a15ac5d90569272631f89c8918b12ec462430d8b520c323dac64519b916fe2df87b4943701f450d419780fa065a2ccc59920412ba6078901a9513025c220483782c61d9e3b3883694732ba45444791807628e210cceeb0431145e3c8851686bf26446b488e88347011c1af81a2976333bc2fa4b998b3e1694420443d871a10f2524c37114912e160c58464887b023c21e4b8383ca077c5e14b818b4233c47484b7f893e05125acc70916b20c0a582c07700fa2c125afc15716612d6616c8d98968f2d1c6074b558c5618fc31e8db0968f2f842968c02810f160c8474079810e01e2006d08b203a00340624b4196820c645a542af855e377a23fc47f093d2cfe2c2859107a52ce61898b82964702a480f4b21805e2c82014c029004a11aa590c02b08d52b2e0758aca88e711cc01e831718412a265908b23178a079c5f841f183e22a224aac54d0a8a25523eec7330bca1f721ecc5c507b123ce2cf8eed1de1203613b880c91af23cc20888d6844308840ab4af5828a08ec0a349b38a8a15344d941c58b763c220d0c1c503422bd2593ce9508992c865918b20907b45448a588408347068c00c4087810620f203cc83d010e01e2591c1eb03c607a45748bd096432ba45734af58a1a190a574c1d91e3e0772573c1e503da2f2a53bc10f0031259e4b38a7695bb30b418a8c5c86932a4c1a44aa981b603640688b5e954f2aa45534ad796de2c3c4e78c0095ab2b54640837118e12b561bd836d18ed2b4e0448030907b2e145908b268bf307dc0fe82be8bef17e42b685f6906f2fcc5c5831517fd20ce41e8837082220ca568cc2d06322ee203cc07916452b3e1b68c72959b07e416049f9844a27e2006c00d00c12b2e05880cc95931bbc4be4ac78b6e435a443c88711212ade503815713d1093e1b9824e87f71a7435943e38b0a16441eb43dd87c60fec1ee89e4956b020436086cf0dc21b6c7dd840d00a92aae11b83b483bb2aac55a81eb03ba2f8a55acaab17ba07845f84aab83be07b40f48bde955307840f68b7e954f) (ReplayFast.packedGroup 6 0x15e0a0807f025a16142c584e500d6007402686850d72185400083370c6616442c985070a160ac4124883d0d661a8c02c81f319f22a04017802702da2f042048e050876341c1db805680b318cc00e863d0b0a162c272806b009a1a1435c8615025a050431c8b5500b21644693849f08ca0edc55d44e589ca21cc28685070b2616141258299102921ce272801d00d618cc31e85930c7e141c286862b0256155c439829912af26ac56c487389ca2056883863f15c113960268003003a01ac2c8863d1a4e295a026cac3009a050454a8f2e809b01ac00e804d0b2218f431f9101219a29740fd8d27028203062c985850492162c319869f160244a45508814809b162c2c286170aca2c0457684c714d1007600e804d00d603544ab80c081ab183c4fb89ab093a3532060c06b08ca023204dc5850c56026a026c04d026e04cc0908a8e809b007402689ab14f618fc06084e50576142428385850c561a247c68001066e26b4439813d024e335452c916103c2001c06a86cb1ade290a439c01d009a26ac53d80c109ca1274035863f0576366c4398465226d1396060862b009a00744d58a7b0c7e07f47234269820e050a026c04d018201ac56183fb0fad097600083370c7e141c15d8a83229a3d2c551404d80d60074060825d027a049c026425d8a0e143412e8e3f15e6050a12ec63f0582325c55940c1803a01ac2c58585018226ac342826911ba3cfc80d861104b9030600e806b018204fc882812d09ca18fc15f89d512b60a0435c49d58c7e0afc2c58585150913962838509225e3e3479f88dc818304b40a0801d027e01ac0f982cf05f62e8406089e7038f07f42c585930b0a184482540c18a0e14248978f8d0119026e4d589ff0d1101be04c838d1ac1007600e81c7027a04fc099806f220e26ac4ea406f803a04fc0e385850c561a24099813d092a01ac28385090ac2000c65e91070a1a142c7ab809b018212fc03780188137142428385610b1616440778201013612fa0e3c01d026601ac23281c7220e01ac00e81c7027a13942c98585049627567b689f889cb164c2c2813d0496049c283850d053213942f988a089cb161428385090ac2162c30b83fb14aa29620eec2011c99071e09f801c808718fc283850d14c2071a00ec01d00d6119200ecab300d602345378a45003a28ec0a0813900fe341c09686850002141c1fd84e5093e0edc55d89d517c607743658d6f13ae010c0008b8708a633ca55dc07f1a0e000419b85930a0e16141588249107a015c0f98a8093ab164c31f858504922752522c6850b16161430a86b893af275c7df8a4494df0234342806b0006279e2728a5693ab0afc4adc5930c7e0fec8a144e589761aca035c06b09ca139c4abc13f1585139603584e109ce0232035c9d507c6162c03584e30002141c2c2850909ca44bc3088b0315da279c4ad83bb12ad13964ea858b00d6138c27285851d4e2b0c79785090a0e2aea4eac06b09c6050456140d78c7e0afc5d2406b80d613ac099808c809b143428580ef009a3502035c9d5027e29bc09384c10a1a142c06b804d81820064035804c99ef3db488349d593aa2aca570c2c11ead27564ea91050936130431f85070a1202347c68ae1057e28241408303139209540f0801f0042341c6a84cc19a220c0a570c5090a0e27540468f8d220a341c57084c103e6363400f80211fa12e860fe86330c7a18fc31c862b19f2096c6d84a858c222e924eaca6f0936275400f8001066e2a1489849d593aa162c2c28e430c2a28224eac58b0a0e1614284861713aa2aee2b08a9585622aea537c141027a2aca530ca61057909a601682690ac5255e4aa8956942b07f472649d58b16141c2c285090c2e15847a744738c7e0af475083e300020cdc54a8a1514de27548a6847315452abe1f1849e951f18cc31c815d02b22d52541c00114de144c56041e1951e07b40f08a82951f2abc0ef8a8e9487000455c89d5139e290a564c001066e16442c283d71b1e04ac5218a59142a2a8c5378ac115722e8456447d78fae2962439c0010a0e330443949b580020cdc319863d0c72141c286862b136a0682509c0d901be284a564cac91f412aee2c985850492000419b850719ed2a1600083191f16284a4fcc9f9152927fe0fe860f089922860008abb148622844ea8a6f152a2a141ba822513fd0ac600083370c6618f431c85070c5607e415881a093f3000428389d514de27e45604ab380022aec2298a1494ab3e4c5594a3d8042000419b8a3b10973624731405794761b2c6b7884b00ae286c51e484b9096000203fc02114aa01fc4e54af388fe04ac1f14a5780020cdc2c8858514ad2b6668f849e94c3000419b85850a1a07e47074a1f80022bcc2298a1e94772b6400040d799aa035c000833714b245344ea839f1485228652c80e11575035e45080d6944f289c51d8a609aa33f44570c00106e60dd45704d079f0e341a52bc6851841289e07180e114ad035e53080d7144d352e2328c4a997b16d4777409ba1c6026c65e90a699ef454c5508840945f162c2c28cf70c2503565178a5701aa289a517c0d301be28ba67bd1010c2d267e7708cf6880703ac4cf8f75080534f62d98f0887e317642cd83f10c2d17f61f885fc8d0f0db41ab8de9083910c621886869a570e1c21d4d01879a3cca67bc6191d52185a56cc36b06ea))))) (q (q (q (ReplayFast.packedGroup 6 0x43dc182904511550ac62d088c91bf6343425087f909f61de4397878708163ffc19b833f125623e415882cf150e415c4318c3308a63a1a158c1111bfa0ac4413429389820b640848d4505260fb409f8141059e0d24160905720b231ca160cb4b16e62c4c32c8b9a856309dc10385f7044e14fc82342af89561d5436f4299821a29da14ac4271b0509a606a88bc800300042fe425d80020fc2129c0010529094600087fe84970004301424980020b9a116c00104a102ce00080b28433000411641fd800228720f9c001141507860008e12838f000458841c380023ac20ddc00112b901160008044834700041f941a18002094a0a8c0011e0502b600080ac823700042cd41078002190a06bc5af0b5a20e206ac4a90f890306193835881371ca420e40998bb642ba00bc011002e0ec43e6408d8c9e0b242a5865e80ff193432f406f8c9a395a035cc1f0fe501a6260907280cf02645ce405980ea41ba02bc4e100cd01363268b9e80930f0c5be4043846a0aba019cf210431003624d800c804319cc177401f893210aa00ec2fb0375006e31b81a2800f0dbc54d40038b5e1d1a000c00308ca001c000801b02622af2001c18b0003000c00084648007001c00088dd08be2bc2000c0070c5600043b280328003000c00084ed0039000600380030a12142c5318021003e010c1b2800715f2164457d800115ca0dcc260858b0b0a2b6c1ff832707c201242f48615083a1a1c3c0852d0dc22a3412b8069140101260038ae507c22bec0008337167e116c26085070a120cd40248955067e43d44b9404980020c9c28386870a8625d2021c00709b62bf200fc0070a0e14248978391153a177c18c8aac8007007400f86ad05aa17a40038001066e164431e8a6315e200841ba80e10086137400184270c1e120c57c8afb153a357c79a831703d619ec55e86cd0fe20ac439b8c932236343c2ad4043800e142428584f5008612d41b34043800e298c000801d003e130419b858b0b0a006c02180e5009218541c982848093001c28385091f1a2a7418c8aad03ba2af2021c007004228dc7cf8107149900ce00385090a0e15844c78afa803f282400e401b800e006a00ecafd000f1614315806b003a001c00f813f026600cc3448a5901aa2afc46e84c7157100ce31f862b0c7a00743198007024e155c099813f003e01ac019806713ee0124319858b0d3e010c7a781fd197223c455f404380fe1592019c007027a010a00fc0070266001c00f8033000e007403585850c562ba409f868900060132019c007026600cc003801f803e04fc67b85930b0a092c4fc4033803e010c0018032808718fc315863d003a18cc00381270aae01ac5574033803e164c2c28007027e092c2868507053214242b0812700d6162c30b85f300ce228200fc13d000f007403586330b16001c019801f135629ec09b8495027211040a88d9b17861a9c4438abe803f00cc0038057008604e40a88d8f1586285c00f404380ae00cc003801d00d618cc31e863f0c5601241f181210aae127a019c0330b26161402b824b008600cc2c9858500ae092c003863f0a0e143414c82c100b2000c77f847280b300cc31f85930b0a015c125850d0a0e0a6416085090ac2001c00e806b0c6618f43158a2f0242155c0604057826e001a019c139000d007e1f1825c800f00cc134806b003a007c02b8001066e18cc2c585910c7a18fc283910500b20afc69380070d0a1a7c58082d522a644a444c84a51125001e2c8801d0c7a349c00f91050c7e016415f800700d6015c18189c904aa01bc06a8a5680df00045348b031522203c0108a1306ee1c6408d4059800e007c035801d0066015c0968ba103e64554319858b0d4e1acc0e3806f0119001e00f9105006601ac003805901aa44d406b405980d626ac2c8801d0c7a349c00083370b0a3082003c9ab043e007c8828033003a01ac31985910c7a18fc31c85090c56016469382fb03e6325c2f68f5f1b1a341c003849f06660edc56f8d89147a272a03fcb0114d2131457b405985f63d5a019c01f003a01ac319863d0c7e161431581410256155c02c807f0066183c1e68689093d00ce00f8141013601ac00e805900ae000419b89ad0342127472d83b511ba1f5c019825503c229640108a130d821b840328a03098e27f20d0c06b003a007c0a080570256026c31f862b0c7a18cc2ab8ac9093d026e31f862b0c7a0074319812b0aae050400f806b03420f3404d849e834301ac00e801f0282141c2868e3f0c7e0b046a080f7009901fe283850d1c7e015c31f82c100fe366c44d8ac080ff141c2868e3f0c7e0b046a140598c7e18ac31e801d0c6604ac2ab806b003e141c2868e3f0282164c4d587a5093d015e8978049009b299446e401f8b261614272801f009a092c021c04313f1013600f9107003e139400e806b0c6618f42c9863f0c5604ac2ab804d12ae010a026c01f0c7e0b04167401f80b2141c2728be3150226d402b8141025a164400e863d1a4e01ac02686850d72127c70283b71876289c0e18adf003e000419b8a1f11ba398c2628a1b14950166026806b0d0a1acc02c8057003a18cc31f82bf1981016602b81410b22007431e8d270b0a1394035804d0d0a1ae400083370c66164c31c85070c56087c17d8249034228e403f8001066e127c70283b71876289c0e18adf1095) (q (ReplayFast.packedGroup 6 0x300c095841b03dd0dae1b58c0908ce300220dcb0f083e30340b5841a883f2d8420d816716520fa47dd86e50df22a2c0938b42883705fc204c06505861d9a1fec065058608b441b43f3999630321bbc36b1fa107e60b68766839b302c0e681ef845a2e2a0e6c1cd161e0edc601806503b200ac017810f01be07bc60283c918020dac50d8b6f024e11bc87041ef80fa300c1b68a1b1d562dbc37081ef20ba3eec26381f9165107be60189fb07c207e20e6c3b700ca07641e683d1180a30041b9822d1716037c04281cd0d822f3438f81fb03de2f845a381d2839b300c193837300ca07640158027005e037c042897d0d821cd438f844f181e29e45f0819103b20732032c065181605045fc406580ca2fca14dc07d03b2009c017810f0d823f6450d86e1180a0edc7dd83df087509960ec826518120a660878e0483f305a46064065845a2e2c587807d03f22f34013802f005632fc5f081910402303c0ec810f00ca2d8406981cd0e3e1c9c36086fd06fa0ddc6bb8c091802251c5a14065845a2e2c587806501c203646048b4301523c6a0e7c13f181501960ec8027005e00ac65f820103f22f345f08191045a2e2c0328b2902c22dbc0b78c0d00fa303c08781cf0e1a1b6c0c28771098a131c1db8c09180a01c486841cf8e461b3c74981cf06fa300c29386d91811019603e8be1006a1ba4032422d97f204e4605410f9816043c0c58b8a821f126c1f98b610982043c0b08b6f045a2d0c06c80a105320504587807d006e3d6449a8185043e0a745ac429987e62d84087816d198d08b61f98b61021e05b409f8cc6821f05fc594810f16de0a6c1fe813d161e0fcc5b08cd5027e00ec11684d1181a0ea41f380df00b20a645f9422d88162c3c0bf84c118120a4c07084af0c320e7c116857a85372ca40878b6f00ee12642608b4301b2061438486e11c960a6c60283e713f630347e184d121c10a6e1ef84d309c2303487083e90535043e1f98b61025a043a1ffc0d917fd0fce0c58c0b07e60ff660283fb89c201421f9c3f303162e2c0428c0b09823e7c0938b6e87e7062c5c5808501a613041f8cb4307af027c6b843459f8630021a1c13b198d0a6e6ee8c0285330adc2bd422d876e0eec72e8c0083ef0db41b98c0307fa3002087c163198d04362648c30810f131c2628c268033006417b81091d5d007e58e8b0d098a2c6200cc019053604346e4401985ee166469085c50ce6006411687c88033017c17b82111cca007c2cc8d210b8a19cc087801910b6070c11683431b8a0f5c3178344803f0bdc2cc8ce304221e9469081f700be007c24c818d010e05241a1829887db16bc70c43e38bb610d414286168787364464f43b1806a01f455a8fd087270fec34e8ccc86cb014427b426b87ea09aa1acc05109e9089e2d7867d1bc6089a170c3b905c10d4609f82be86833be4187863705f2371206ac72f0f0e035219dc55d1b0e3c3c7f4433597f2412486e8b2f18d22c52199c6ab21790cb60118d8086430b1c406430d85f2271c176d0a319690ba617f8d2c85c3172c2d28207144a09dc3d789dd063617d418f81e506f6037c50d419f833e3c3c0fb8cac859319345dd42c185160c1c3268b8e856312942664269821612b2133ccdf08e9035e71c867c81ab27740d387b4816b0e442c68e5e814f2fc462e408d83ce2f52028c29300a21ab485e40518592126c05a90d901aa123c4d482930932099c02882fb11920e64562832d0a7a23e2028c111053a0a5422380d71192236441383991c3219f487f84a10ff21fdc3f884fb0ef21da43b9840b1ffe369420d83370676014447c8a510b66147c47f853f188e023485086ff06421b3410280a70da9099e24d90d9052a12641338ce920ae0b3c24d90d9088e126406b88c911b2209c1cc867d1d96307461987f9094204fc3bc90bf1695099e82b82cf21b2232454388d90b5a343470c87f90fee12843bc873f09f6102c7ff88631db60aa206ac0b5091e23ba05ac267016a0a4c247849b04d219341828cc90212086c4d4844701aa37ac250867b0fee1dcc07a81bf1a263fcc00c8c730512197c4f086ff0a7e234446985b31e1509a605a82670c9a042430e856e84cf12642478293016a193416c849b135213040848267060a355c66482e905da0b3c3ea867b027e05043fc87f706920b04397877309ce197c29f82890c5e0b842ed864d1182208442c845108c215f429088e884cf33a432682e10cf21fc46498ceb0ba623340dfc10907d902d6149848f0932236c05a81bf060a356c03882691a0a0cd20dfc64d0b7237ac33b856f09420a24456828b037e109c2ec820d050201c469282670c2a442c2ca853f06a20d0429b85cf065a217a0dfc44704d2215468690ff05f61fe43fb80fb0ef21da418681bf11a102d624c848f0526236c06a8333016a0c14822856b056102d621382ef0fe2324c68e87f70ed21fe46c284471be212843268d0f0ade33ac31182890ada15dc82a80fb145622b433280711a4a442c2ca8fc311c222fc05a88570222294408388df0a661c7420f8d96866b0c1c455433381aa232a177c67d1a1a2072173c307115d0b862d785ad10690a4e14982d58d2212da149c2930593126c47242938526123c46d42b1920e24f481b82e08527126c35888e309320a4c15888bf1d221fc464990590b9643fc07d864d1e4a) (ReplayFast.packedGroup 6 0x31635b8c9a815b02b406242bba18613f20e5c5cb039509f6326830705160b1c62c8c9d2066388415d80e10eae1f840d8831b21da020c2a9827c844f081c11342bb85160c1c3a58d94856b16b46ba42a586f20df4637429b8816324c3e584f28533135427384eb09c60322086c7df0ad22faa043c087021a30aa149c29318c2132462d4293898a1c4a13fc479073222fa132c5cb1761098e3d384ca82ff16a40bf424d8a8e2f5a0fbc49d117d072e34a87cf08d9067e2de872482fb174c64441538b9a427a0a6c4a30fdd04ae0a4904f0299024e049806080cf019c088c5e903ee12f410586530c9618a418885e302220d04009819f115e206c3348152802701c470d820d0b860c046fb827f04da32dc0eb824d002604ac0be419f897a019c10586530c960c442f1866b103e054e2d281cb11c1019e03388e5097a360435488e28223125421940678cea07dc25e8d810d5a237433a81f7062201c46ad84bd1b021ab410586530c9622cc0cf811102a6178c45688bf103e0bbc2d882070ff21fdc39787730fce356c40f88e10a7e150c46f8fe91d36148465b806704c5067e33a81f702a6082c1888071116618a43258d5b033e22b4177881f0fee1dcc39f88571dc643b40d9853f1fd2237a127c6912205041e0889007020d08b61038bd105bd07de25e8691220636020e5c1cb0f821f4c03881f705ba080c88b41f78a0217242a281cb0f7e1f0416887d3072a15520a9c1f7037e0c3c0a984bd118a37b4084817902f62c8c72d8b7e82a73be431b830f112a12f41d1822d02a61a9421182b50b6e1f64084864905d5054e18784bd1f6622542f186ad1b16054c36c810902f108b625e830f1f6622cc0c586b883f3138c02841f79df218dc25e8d23023e344a0f7c3510575073e00b8366839b12e422541c18b9a0e5c20783ee833b16b42e984a71a1a1fe43bc877f1956065e0ab8c38831f16e41409069033a091a0bfc447073236da0a9c4b308420322087c74d100e3942071c5cb0b4a09dc1038695144a1f3c29740c9852613d2032c66d0b6a078201ac5cb060e0b8467d402f81520332013c0271812043c8394027845a2e2c0718b6101a600bc5948035004e30142638c0d02d22dbc05280650dee0322032c7031ade038c5b0802f165200d41168b8b004e30142638c0d02d22dbc052845b00ca2c3c01b8a41139e370c0814065845a2e2c0178b29006a009c60284c7181a05cc6058141198d009e116802f1652009c6b180f101ee2fcc3b38b43005e2ca40b38b6f01c62d841168b8b004e35dc71d86fd0dee0a7415287271ade2fe45e680651e1e07045f0818f13e500d60718b61005e2ca40138153180a358c0788b431aee08b45c586f50e122fe40bf807d006a2c3a0bfc0e316c208b48158b8a82a708b45c580e316c2034c04283f1045a2e2c04280e316c2034c0178b29021e054c606816902e6251c0c2870b1ade0d0c56b4153805e2ca41168b8b02a62dbc0b3819682a703c41168b8b01c62d84069810f02a62c3c1cf83bb128e30020a9c0e316c200bc594822d1716009c0448ad31fb60e246018c011fda101c5ee40e3821e038c8398c0881c700bc594822d171605bc6068027021e03ac6b18c05098e237201ac141181500be0178b6f0d1e08b45c5802f16de05fc0b18b6101a605ac6068153021e302c0958b0f006a0ea4602838d1b9a038a0cbc125198d05fe0178b6f045a2e2c3478cc682a700bc5b7822d1716302c0a98c0d02d604b46634153845a2e2c60480e1098a00bc5b78c0b025628b458740e3845a36b2017c22d17162ac437286f9005e2f745b04065843e09047c08b0e805f00bc032822d17162ac437286f116860364004829d01c60b4c3b340e3845a2e2c5a180d9131a043c0b88c0d07fe13146028fab181101961168b8b15621b8c38186e50de200ec031802704c60c440178b4301b20284004898d02060a740328b6102e20b346068bf3094a415a032cb430dca1be46bb402f839e2fe2013c22d081200bc5a1806505323024071802716de054c0b1816b02ce2e2c5b08c0d1652131403b83d6805f009c5b781271815009e14c8027076e01941618c0901c600bc5b08197161e05fc6054197845a2e2c1cf84c507e505fe1e8813d21c100be0328c0901c6009c1db81d9045a2e2c0bf8d6f0ee22c3c0cb86fb005e302a0cbc065014a27c20bfc22d17161bdc5d9402f879a0f446028bcf1801009e0bf806503b2009c017810f045a2e2c06f81cd161e065c60681ef07023014263839f07760d120f7cb8b00fa00dc0878b290752301421d83df1f761b9437186cf181640147e68c00832f07bc0cb8c0a83df08b45c5817f03b2043c1c0816f180a2d840fb8fd8832f08b45c581cd161e019406f817f05862ca40cb829b19962d820cbcb29171636b409f8b4303de0f7c1fa8ead032e105460241ef83b2009c017810f08763014127837b1802303c082855f19a50736032822d1716106c605417f83de0ff45b781cd1806019416181d90056009c017817f083e2c3c1b58b2904ca30141b68fd903f22d82132c02f004e00ac0ec8065180607341fe8b6f083e2c3c1b58b2900fa043c801826518190dae03e80df07620dac60243b186da0ec21b5c10f08760f7c72586e50d9e291c1b5441b82fe106a20fcc0b02fe019420dc2c3028236b21fecc0b07fa))) (q (q (ReplayFast.packedGroup 6 0x19a404d8573013a004c22386270002258c33c87f70e7e066a009c09d013615cc004828b001613fc3348447067e189c32a80128137111c04d809d80aa1ec470a8d330002258a04dc8c9001613fc33483990b521f1c19f8a6d1c2a27b48788a6b0f720df43bd83bd010217ac1f2809a80ab002c00484ff0cd2027422380c91072243c2d581b30516081c2a981d71b4e447c11581eb017606bc02a80bd0db60aac79187230e821cec07e8d850c4e146419c81d38d7e074c36941d7851606cc223872d0e7e294c0cdc657054d02ee103828b036616ac22386cf0d821b6c38f81d50176075c115872d0e561d8c5298caf05ca03fc0e9851903360ce435d41d38a56074a0ebc1af00a90756103828b036616ac7918a0501fe01520d7c037074207520c9c1b30b56281411584530785032604e8447001600241cc85a9067e064c41381b308c2044c8788a6b0f72128422d877b077a06bc20580c8835f24ec145865b0f6d064e42385a9036629b48528932813b232404e884682970cfc2d483990cf243fc3fc87f71b0a1de43b48e1507823ffc10581b1006e0dec0408d7a813b16a400484610366044c53689eb13da1ee407d804f0f1a443405c890305f2052c24d88dc8017253400590a913620e6404e8081082e1f943d88d1d20e2103c0c982af1efd064e00488230017002c46440c9800a3762005c0090fca1ee43c6910d017642a43d88d1d20e200dc19f8447136235ac1cc809d09860de404085a909fe19a4005870701923dfc36d86df0ebe10741f283e102021f1c19482090d7d032633484ff088e0e6419f85a9215226c4004809d0fca1ec43dc8d6b06f2130c3c68d1d20e200dc88680bb00161c1c04080c909860de404d40c99a3a41c41cc866903ad002e040876f0dba107402983e507c21f1c19482050015002628784ff0cd221e41cc833f0b52111c0fa84c103ee12840c990a90fca35ac04e80810f621ee422d8379081634743c69071221a082c01b80a100121bb437987010ede1b74368805303b2087c0d781c9019210740ebc3e50202081c3e340c9843e07642f48273019243bc5e58ed1178d064e43c81f503261fe42d48d0d03ae229a0c9c53f0b520cfc1cc8d850ef238541de8e2f03ce02041bd825d0072088c73f819284bb0cfc2d487791c5e0e641de8081081607dc26084ff141e0a442e383e5114a35940da88a704161da43fb86788417111c19f910d01ba11520fbc5a9067e0e6427f8d2913621d8487887990f2e1e6c29f81e706fa1de43b487fb077a38bc886840b0102037436587190326283c14885c7114a06d46d188a6836b00142da86108327064c11181b483eb41cc43c8471110e1d820ebc33f0732126c002818b03ae128469487610f32116c3bc90b509f9075e27b84f908b6102c0bf41d5888e081c14582e50e9e1e6c23d40238d52008a0c7c7d30ee641cc331405189ae134402840879de619f2009cd0b08a9000604385c300263a2c24d8edf19420002043c5c300263b7c6e8818f0001004e67480010bd20c0404381d5092a004c0118cb48027004c0ea808703ae2374000849511d2127441588be83ab021c000901d059a063e2f48022810f063c0fa8013031e00042f48c3f092a075404389a283ab00042f48c3f092a267424e882b12a1004e23880010bd20c040098cb50046021a009c25d098200042f4820b002607dc61f401384ba082c0ea8001104a19b400981c311a1004e0008825002624fa0eac5e508d20e5412e84c120e6111c23880010bd215340ea82c70cc61f8c3ca847509420cb20eac25d098241cc00088250416063c2f48301002621bc0ea87ab0c9e1c5a0eac20d10de220402f87ab1cca194c0ea8ccf070a0a5a105c25d031e0004105882b1321082e12e8001082e004c41282d280270c442f2820b112a12f4314801285a725a422f817e852f420c167905708ca41cc35b8c3284bb063c46e81f58936001480e41d789361aac80e41d192122eb443a418f83a22eb400085c30602063c3488087124507462e183010002063c34880871115063e0c78869060e0834713418f8a9a167c32685cb058e08347608eb51dd1021e00085e906020bb479440018002021c180818f09363a3424d82cf10c20b1c60c418f80022372043c30121622372032c2011af900860438b931722130c5cb400183a20b4c47380010982074423282ef0602170c0328069031e008442d88be80430da448f802112c9063e2528c4c80cb117c17781d105a613040c788f1000211940328c83117d063e0e882ef05c222fc032c307146a236a000c1d105de0002010c10904220082000c2d3098212fc2ec84a10602170c336864d041a11a4140846300e2097400082dd072a41e474786151ab6063c34b81f503ae146c2ae8535072605c40b580651e1a200c09e8297016e1e54222847511b50bbe2608301092a352a175c4951d910b8624e87ac85bb0c144d942d386020c446c941d189820c040e8907308ca313c01182cd947e125408584bb0c5a12120e8c2e105ba0b4c24e84c1059a111c1758d2903a10bae17582e105ba0b4c24e879b05fa25841778a2885fb1304839876085d70b8418082ea83a311d40e8894e85df0c141838d5712150bae26086b705fa32d444e861b13710b8626082cd13050b7626082cd098226244cc42d3898230fa166c495187d) (ReplayFast.packedGroup 6 0x27644dd809501da02ac7da8cb316ea310c624825707ba2cba08ac5e914cd03fe2c7823303f903f673d8015043103261c68e84818b17e414340c1850210e410f800119d2237406086b501fa03fc06289391232067449b40c580020a0410f8115138225e42e984a7081a0c1c63f8c5d0d32095412d815f02d6200c5f38b31018a2ee45bb8749046e2ac40648bd70dca29c438d8e40822b0a0446a8d0d0ff21de42d6821f081a3874655804f018a095c5f38c49046a04e40968bd717722ddc0ed8e771f0103fe000895f12c2250448583070ba6129c670869881fb33a4000826f01fe04543fc87f10ffa1e1c6498caf0d8e03f4482890d0b42054a07ec0fd0b42054c4a285cb060e446489f85f481fb03f44b18943060e28ca08ac0ff19d20004140821f04de045474880fd12c6250c18384a7136e317434c8c7f04aa096c0af880717ce03145dc8787046e06040c1824d0bed0456748890c81ff33a400081150fa21f3c361877d01fe052c686891a82971b0c3bb84170b46087c0a58b3102ae32aa0a5cce90002018c0e084a71a1a24ea07fc001022a1f44361814b082e2bac57785a3043e03fc62e814d072e0b4416d8c4916ee08ec096811f018a05a480b414d8b460c1c340897a8297168c34080fc822b09bc69790990b96236207fc417043e096c062823b189103f62e585cd12f5032610f82db1892317411d825b0189030646e80010502087c1378cf10182252c4b6826f132e10342d185cd02a61f443e787770efa26142518197022903060008cf1018222fc20b88cb0b9a2e02060c94912d6087c68685ad0ff21fc43fd87790efe34743628cab02ae260c2d68ff719560e5c2068c8f094609fc86983ef099e0fac7c085d10e720302062cb5f162d02f61cb85cd0b461de43bf87870b020efc61c822102a502ee08c8cfe813b1724774405d860e081c698405ba1da373c6864053a0e61fb2009c50f0012004c2db80390932014c69f8f19000a10bc2db83a3214e176466b8d3704a2095c141838b0c624452029c09d001200e400980bb00a60014287842f093216dc1e9906700b6163402e853f1a8a2a1c43190570e2a209a02ec3030252355202dc3a50b6e126402d842f0d5e3b3c67a81b5146218b43178135027604a40ff8ed309fa41947a6828520f603ac72240538a1e00e40098009013a02ec02e83371e323344029804f10c616dc413866d193e1eec3988cef0406176c08d4053893210bc0028053114e221440c83ed18fa0f8463a4053800a111c029845508b6062c6df40bb801200e424c80130a1e0014240409d8012004c28780390002436487d40538f1e1da46c287f7193e368c42740398012004c01c80530b6e0e8c0e34053931602742878009002600e4029842307462fbc2f384a11e3222a402f88911256266c42386c90f5102762878009002600e402980090026108c1d184470a1e2fbc03884a12022266c448892b1e32099c14588a90afe013c02f8193108d014e24e8f54807300241db8053093a237404e80bb1122111c3348039029a0b1c05e40398072247205ec1b309fe1e643cb8d850e7e327c15682a708a6188415040bb85f2415c1678c18813b0004413405380a6368c481405380a6236202ac281041a39a2029c7f11a3a1e8447a40398366014a009c039002600242e082f9093a23ac002868c802700e443180131272000441188308073004c49580090032218c480854d104e0dfc48140138026002402a8039013709dc42340399122004c423828b0012004c02a82d90a1e0edc0d989ef023a4484396854f0aa20b143b1873f193e0aac229809b007201cc05d409b893200145ed4039876e143c04d8039018a1ad204dc303093a026c7028c0710022f6204dc1c9050e2f2202ac50f076e229442690e900a716ac804811d040e0a2c22384ff0cd209c413a80530f6e385c19e83390e821cec05d872f195e189c05e8cef05ca07540d780fd0db61c8c0e9405384ea09c408e85ab06260b1476380bb0e9a0cf47f84039804e0cd40ff854d18a9004e00480530b4e00e4009902d11b9004e004805f0002014c2d380390d6a004c4b740398cf21fc46578d1d0fee1da402f85c50316126472c800500aa02e40a280fb007206f4145888480ab111c22b845908b60cdc27b83db09420e5464840538002266a009c21f07be004a01cd09b0d79004e0e1807113d20164503400b82123552004c0091192111c19f800b00aa004c01c845508b20bdc10880010732153432a80531b0a36cc70a85b9054627844e040538ff23434481403985ee0844000833f0b520e6429f878f0f121da46c287791b6634743fb8e151c5e160c2dc9071034e013c07d82451b921f2431b82550a7600e42a08900807334344df40139192002402a8001002624ec005821f0295004e02a800b0026144404d87f10072000433c89628073026c3c487750016004c2898009036214441458055043e0e642238e2f041611541de808106fa1b2c6b78f7f00a600e43a8409b8012002c02a8013013a347483880ff01fa0a2c27f8669088e189c69483990a2606ac288821f013605fc22a837b0f1e1de471780811efe1b6c3ae86bf0a0a0f84294835a81370024005828b09fe026a04ec00109fe111c289851112c619e43fb876908aa0a2c04dc669088e1954313401380120a2c02a800b09fe)) (q (ReplayFast.packedGroup 6 0xc6c1ce90b717f9035600080fd0d5e035442140fd8d5e0a640908f2701aa03fc00083071e4a21045cc864d01fa278c14481b881fb03f442040ff824203546a280fe82430bfc000812101aa2eb4408412185f2000406a882c81ff000440d40fd9d720c844ed40d581aa0be46a280d5915a1abc14c8307040e03f42e582771e4a3ae440388df01aa3c9a07ec6af11c503ce02e896a81df0b1c65240e78c9a172c2a68cdd1e261d8c6c284a10fa611da06ac5a501a90376404884881b7093c35840d387320b2c87f40d18732111c35e867901f61fe43fb87790ed20efc2818456819717345fe40c79672304418b8bea816341cc32684a50092111c4a982891bce0b0c15e8789215502ae2a685cb19ba06cc3d8829b0a2d02a635b8006813f102c27884c709862cf204bd01511b9025624f80510af1023e3268447218241f2012c5e9004902364d380131371022e1498bab118e2eba004c00912b1022627e805109f5020e181800680fb18ec124407b8b1203fa03bc18b037d01d61b782a480e713ac0fc40598ec60a7a02bc66b1db901263348574806719c401940418ce602ca017c8b9120500560a282b30291001e003802f000e01cc03b801516ca01045a780d118a226ec090813716ea2c54040807518922cbc274838700b1001e03b8c4f002a2d940208b4f013e001c02b8b2f009231246d78c51024204dc5ba8b1520521bdc37d8d6f0dce29042068fba8093015c00384c100ee313c020804900f6001c260840b00ee313c0208b4f1376114c1c383cb18a20f2421d8889012e32d423f814280f7015c597801516ca01045a783df00f601f44c08c4280fb015c00384c100ee313c02083f50093314c2628ba70092314203dc07b000d015e03b8c4f000e015c62984c31892023c2628ba7002a2d940208b4f013e034481486fb00f61b444dd838700f901ee03b845d189d015e003807700f6015a03ec1d901de03cc018407b811e0fe42608077008231444dd83c91a55015e0ae8dae800f01dc627801516ca01045a780070df23a22003c041169e00545b280d10e1a1e0c0038185174d001e03b8c4f18a2001c62484e920e5001e628814b00ee313c628800709ae41ca003c077189e01ec621836f008226ec00a8b65169e027c0688c5300ae0f84597841d2052001c37d85450da2315404580ee80f7010403b89bb189e31447e1849920e501de00a8b6500822d3c068846509822e145d3807707ad01661e480c70875015e627801516ca029462983e7194e40a2020c14d00ae01040288c5080832e9c02c804116ea314400a8b65189e034c09e8b1500fa00dc46e8daf01562f7473886f70df611c46b786d10ee23e040ec83b7043e09c424f8bf9196a1134306879d18aa2004046405980ae11942688c5080af2e9c6298057002a2d945d380771f3e2dd4020c12718a100be03b8ba6802b01645d380cb18a6005426384c50106312200ac07b189e3c5c02c8ba700ee01ec62780eb0082310c0448c4906da2b2c066802f16ea00540c28711032a1c2438783b71fa22cbc3b5876f2102076420e8c41064e0eec1ab8b150a922b4c1c88c54811301ec041c31d189d01de0428077189101ee02c80cb08b601ea017c0eb00b22e9c06c802f169d010604180590196314c0208161165e0f9c624836509c23142020c08300b22c8c1ef80cb18a6022404a84e11376050c24c8ddd0082310c1f48b2e812b01640a3408980b2020c0658c53189213ec1f08f171885020e59183df00b2032c62980830286051c04a8c4907c20f9c6218b2f1bba02244dd8e05154902561e58d01071a26ea041c3df0196314c0b180b102c2042c5978bc507ce34646248025019901de562808300fa01dc5fc8b15165e05ac020407b86ca237202bc4c7098a31246288057189d01660a78b75012a313c0658c5302aa2cbc0a68b4f01ba31440c580591892012604b89bb00920e1c1e4844308763f0c640405989860de403d83e71c9604dc37286eb162a1b3c3af805903b2107410f82730bd243bc5fc40958316039c066814f16ea036c58a80a9169e039c0aa8b2f00ea03f472586e5012a3f8460e40fd8196314c1ef83e91752310a06dc13718a1025616180db012a39f436740cb82b2032a04acc1d03be07a40f681e501de2f945fc8c5517aa025462040cb974e032c0b88c3d01d20c5c8308bf881df30740f280fd17a9032e0b889cc81570dd41be836f015613146208c551886314c1e4810507ea09ac30687db0871031e0208b1507ee310c05280cb0df6031c60e83df07ee310c05280cb0df61db44f28c4102b630f4077860d18aa0dc41aa832502bd03be1898026818f2a5c3d98c55004e07ac524404181de01c472d85b9018e310c0bf80270082090c5ea81e30112283421e843903223102077ce5b041a05fc0138089158a091c0d18181188203bc62a8f2d03d6031c21e84391886064662784c103162e9c04180e106ed03be0bf8027071e07ec0c38ad3174e0c6460e80f701de26ea0c0c387141a3cb40dd851d1f5905fe72d821f008202245628aab046208fc5ea81a304b20a0412b8c55141a031c5f28c41188606440db8e751b9505ae1e283cf034103f660e8ac503be07a40f68be517f203f462a415f870e0d1a0a6c13318a1052e0908b7481db1fd430681c31e5502ae1b7837518860cac6204095866e) (ReplayFast.packedGroup 6 0x104424a804d1d16270c2c38ca304be271446f404d85d6016402688bf00020d3403085e1122101861a68061117e016402284a7009a0bac04684110cce0c1c5c480bd021d01361a6804d011a249a026c0b7011a013205bc08d00b20bac05b80f3117d02de02c8307011a011417583b7217225ac70884a7221102ce006808d00b21a4435b85c109220e9c0858430811b0164348800d05d2023400882eb10f5023602c804506d222fc085844880c300444344059801a237408580610892042c24a80610b820e9c218808d00b1018604682eb12de12541a68001011a0bac0068847125622fc10385b10cd610341cb80610b6a3a2c055c0111121018621c899915c6173482080ca80b3003435b405781d602ca029c0bb18bd011e5d18319183100e620b88dc8037006c29c40119a8e011c00889270002004441680111046248c0008039002209dc16385a5007e24942ee829d0ca642cc29f806700a600344888277058e16940c7815280a700440068920808f0b1c14e8047007100460068039058e0044329829d0d42119483982cf182e1a1461740118022003423282c700b200e4145829d00a609bc02b82a71c2e069c11280610c9e011c8398c950fc61d2476388df0b76191464c8f99182e245c5c34047801a011a030c00d11f6011e839804680af004402c80390e761d1465787eb1d8e0c1402b864b0c9e1e8c4c94057858e00347834053858e016489088df0c8a014c0d3801100b200e40068ee320121d142d887eb117e12746a4907318ee264a029c03919ce149429f838b066e014c25d88b50216125482f848680a7011402c8011058e00e4033828b053a014c280864f00ae43b43f487e30fd61f0c39e86c705520a9c19181ad035203640c1806108be011c223897080c3193c2e887850a620d4c6e34053801a41cc02389a500a625da008c00d08ca0b1c02c80450072019c103828b04ee16944118da1007e069c03084bb002219140554011802220944b940ab8bd2003423285bb19ce326410081ff08be2fb2030c5e9001a360447b85bb0c8a339c2928c9904020e2c0868e950d0a30a202cc00d11ba00e4033800100b2018441f808d8976042c24a80798622353a030c8251075016614e8039058e00348398047009b00044214047801a1aa41678c64807300e45d68d47001a0b1c01c8059115e254c4584039807219141638001053a003403088dd20e63c1c331864b0c9e14fc6738db9034e3c3c19b8047061a0cec0264047801a41cc02c8079126224943f68047123901e602c800d1dc61d0c477878d0139018603087e30e7a023419b878b001a01e404ed07321b5023601c82c70a4a069c153407980b223ba030c2c7001a188478387e30f160a2c31280390c8a000414e800d20e6115419b81c512560424539403980b20a74008800d0072264202cc34d008a003417588e700b2117c64e40598c9a41cc64a87e119260d8c4884045801a237201fc64f013900a600686451bae0cec35b40118022351c4574011802225fc08e853f0d9206cc2d588232012316413788ef0c1223b2008c001107d003619980112162035467a849b00020164090818b09fa13e409584b5005236ac09b800c8023126c0008059024203fc06a84c1031613f427c803f022e12d40148b21117e072466d8a990276396c02280611c4a43740088ae700f2009c3b38fb915a22d040b88ad515521b047e886e1164a1c845da40458cda16d409e83b50bb6011201fc0d5092e18bc31685c100b2126c0c584fd000203fc090803f0cda00a459081c919b602343b382870902419486783e30276159c075907b025202dc0ba8cfd0341023627e84f9164200a4250845b0c9a0c1471688050ee63254330865d0a7e433c1438027063232ec430403f807e048400980ff132101666a38001024200fc07f814300b2109c217803f01fe02ac0468909087e2452046c0ff00b210bc04640ab82420164213842f01fe02ac4208bad01ba0742055c0ff011b1e4c24d80d51b7a22fa02cc12101aa03fc01f849b015610842388059011a039c45b4059807e048406a80ff093602ac210840b1732050c071864d00b2210448a82770952099202cc64d088e19a42a685f10fa61f4402c8795188a219a071c0ff0b82126c205830701c63acc4204143802623e2073c307175a29f4441889d102e0e742d582071cd502ae3c980ab029631aa055c40b001207440a68b9901ce050c2778865015620a20a6c90b175a21da0a5c33f11bd039e00481d101ce050e1838eb303a1039e43280e7105104f62da85d4826f03c415d40dd90da017443f403f81aa36d4477803f01aa126c17c81090d1500fe06a8db5024200fc2e985cb01fe037409e889704fa268206ec0d50936062c8428913175a21f201fc0d52116050c18380ff007e1934675880510061dcc3a48137000203744498897102615340e540dd8c9a43b470880dc807f050c06a8db5060e193467588030e9203fc06a8bad0002224c409849b0316081c2d587af210a0b7c735887d051a0a3c01f839a828703fc06a8121026e21ac4968001093620bc09e85b50eca18a432682c71d7e0f1c29f89250bb6184c29d825505ce23ca09ec13710d624b44978823000220ba09bc0d51b69048606a908a81ff0354864409d8a8a027206ac0d5000903f60e58695077239b476687cf063e)))) (q (q (ReplayFast.packedGroup 6 0x2dac553808101b5005e08580790272005c09986411a6a042c23280ba802f01ac085801708ca19bc24583b30266025c08380bb91ba0b3c4388c1b182e2d1460a80e71825025e34d800680d7042c46e846502561a9c6a78637026604e469a82cf10e2117c60b4043813a36aa020c14515ea0ed201fc089012d00d610f8277004e04646a08871002200fc0848d1300862f4c14480f500b20b6401a830910c6028c3a980d7019a1be46bb8b62806b21c4020808f212200d446f40418b96087c00881091a2618dc317887104ee009c08c8d4116e619f477b8ff50ffa0dec0f386c706463f640208b62807f087c13b802702323504008830b10e2308a01ac21f000e09dc01380110b4a172c0848d130c5e18dc02188710c9a3ba401f853f0176148c6f04003806a000c188830506160b2445d4035861602c4001c311060a000c06e8ca101fa009c12d81c50146102c03580d51d7600d40418b35077231a451240358b96380c2508699100e200c405872f0f0e1d243638034838b028c40f85cb0b4a17d434a87ce837b1e4455840fd84ee207a06ec81f04ee000c18880a3103e1304001830501ba02ac2e582070b4a03f206ec5cb040e1694258848f0216121c1ca8e6a8137062c08584b1211a05dc72d848f0291000e188830501ba026c2e5800281bb0c440e2882706220714182848d040e1d6406e8027000e095412d867d045a1fc41468caf044e0b8c0d3831f063606f45c1813f17d2284459a41c58b960c14001c003103d070618382c8815b02b40a241bf8c4a0a243108a20837b1ff436387f1195e0b7c18d828914b501f603e88e280b317a402c406d8bd201b2087c10f11c5000600088e28133026447140a98bd202a2062c5e9018903762f480dc80ab0154471407b80f6238a0ddc29511c506e64cf88e2809317a402441b78fba238a0dacbef11c506ce34188e28363356447141af885a238a0d6c28511c506ae2f48e9e835317a459341a38b7e238a0d0d05111c5067683188e283373cb447141979a6e238a00ec01d11c506566df88e283273b1447141919186238a0c7c5e913bd061e83f88e2830b41944714183a086238a0c0c34f11c505fe22488e282db10d4471416b880a238a0a8c15111c5057e6ad88e282b7346447141598bd21e7a0a9c55d11c502f62f480bc829f182c471414d8c0e238a0a5c5ff11c5050e2fd88e2827b176c47141378bb2238a095c5d711c504862dc88e2823b16dc47141198bd2158a08bc28111c5044e30788e2820b10bc47140e98852238a06fc42711c502d621b88e2813f0a0c47140918c32238a03ec9af0f5a004203dc5d90169012616a804880ef165c03d407581220512036c5c507b22a241ed405981be02f4350404b89e2027c5a984c5167500c601880bd1b0100c60bc82d50bae1a9c59186370062012c46e403181d241d41678ea3159a00c2025c2d508ca346402c860f1525006e0b68b36801702740a4400996162c1c2618b08800302dc6a28ce920ee002c0848d130616086c02586370bb6085c07a867300021a44004807703c2339403887bd0756181c3008605050640440f8801b06ba041403681870276050403a8c8c8013000403e8d4519d241dc00581091a260c2c10d804b0512002446f88591b46207c3fb81b30e7e1f54153400991be207c00488551a0a214a004cda30fee1cfc1638e16800300042ed81091a2618dc2508d1511cd000603e8d4519d241dc00581091a260c2c10d804b0c6e00248268001059e21c42329073185d00264c38dfb001101f66a28ce920ee002c0848d130616086c0258cd90b3a02dc34087f91b0a22fc40f88570226237a025c6370c5e0c2c2ed82171a7a0cec2d98d0919b2071c03e804b04d9043e2ec8425016a259a026c119009903462d680d0821b123c846908881ff12a473340f38cfa207a073ce790792005c04140d3894216b422380d281c7020c0ab8b1a80eb100c0ba4045959e011403a8c7881bf18dc0848e32812b02fc003401582160052000c0010129037600090e681b700044e940d58002235a065c00121b1031e0008d5e817f000435940bd8002036a05dc00111f902de00088e4816700044b640b1800224a2055c0011309028e000899a813b0004181408f8002223a041c001093d01ae0008844809b087410d806b1a760bc2024c00119e101161bd837d18d900be2e982b480530004017402381b22632008c00101050036000882711b2240c1f688ee8003008c84b849d008a003446e800100220124026864b0c9e023c05b80291145023e0338023001a2374022849d212e0044839808f111a209443d408f801a43aa026c011001a01343f187950f161e8404e8337011e425c033801110f5023e84b849d001a02dc4428dd7158e1ada026d097001a3c1c02680ab00ce31ca026c7e70a7e00348398011212e111c41287a117be1e5c20580b3149e2232024d073088e254c32684a500920ac46f3826301be1e243f08085013a115c3f38373014602fc0f68f848047008c022c04d11b5008e022808f0162239c17f804d0046001a058c00d05fe02c2047c011008a02ec45f84a5001a41cc3b0808f10b902ee026800d0022218c1679073004621c463240b78026227a059c0130831023601b8cc480c30c5c01340599672031c18a831917e90136059808d008a0bac0068439117e) (q (ReplayFast.packedGroup 6 0x1b6001800100d901be02b82fb103e236c17a806d8cfa1fc464980ff00da232a01ad119006901b6001864d0cfa062c3fb877301be12d41ac845b0cba198429f82c300e23494200816b1ffa0e0c13788ad035a089c0d380c280d7010448f817d119901a60208e671c5a0c1c489406780de3432032c18b0329018e68687f11a3a1fdc3b487f90ef2034c69440178242083466180168037000c04c40098012006a006c009001900a6004802880270024009405980120d7a02bc0090195014e00480be809b00244ca40418012261a01fc009014500ee0048990802b119400480bf0076005446e845f190d00ee46e8039094e232a01cc00911cd00ce5b48e3b16b900560048033007e002401984bf0216010400a8465017e237404a814108be2de45ad8b1900763092019c009097e00240198039017e2374085814508ca40541e58c8c8067002401c8033017e2efa019c0330276352a019c009017e00cc01c814922ca013459a81730ae101360048033002a02fc25f8471037a2dea019c009024a025200ac009017e00cc00a8165166e049c5b44015801200cc05f8015166e2da401fc13f012900560048039017e05c401f8041009a051407284bf0ae205240a28003002a077450a81a1015d013600480bf08ca012409f907316b5012600480948083002405f803908ca014a01fc009017e119401f8c4b02762d7201fc009009100ce0198041007d01260a080948083002405f816f08ca41cc599403f801202fc01f403b806e02846b786ef0e063e0454f8101043e0a7416c80108067002405f803302ca2da409680948067002405c8039012a012401d8465097e00240a088dd017e4054001803302fe31ea019c0090ce2237405f901500c6000c02080ed028600ca020c009009a19c446e80bf202a018c00180411946190402b819d0361015e0018af50296053412580110bf206ba020c3b3074e01040d0403b88ca002401c80bf0076014e8398bbc8077002405c8039028a02fc01d907316f100ee00480bf00c600e4582803b20e62c6201dc009014200ec06c80bf0006014c23886d7171a087c14e80010021014e02b83b718d1012600480bf02e200fe232907316cd00e600480390272025201cc00908ca02fc8398c84806b399c4554017827a005a018c5ad1de9002605b82d511ba019c4658003001219ec3f88d1d0062367446d40318006002425188da804f000c0da402580060002011cbad0161000e00180b68037031c05140038006006c2d08d030049000e00188db0046006e00d88e68047009c0118031082622fc0c590ff01f6411418282c880630704455402799d241dc6a280bd004d008e00d80a91942008c67482f5004f00d440f4023915a006c0548ca100060b640188027006a004401c8071007e01240a08129026a04ec59a8b7b177e008c5ae404981c6020c59a4039803600e201fc05f156e070a01cc36111cd009e00d80a905f623741b088470b42006c650803111ba1a043fc872f04ee081c01382290036328405482fb00e2000c6168069190a2ccc04183b71d5900c600d88d906c2233a012c00311b5006e00181110061000e024801b008a042c65080a905f6000c0128d390072102c01f802700a604d47e7403f8216016417d804500ca04c403589f51c0a00fa035c0451f3a00fa032c0c5031201d202cc6370c82137c2444053881617bc13b883307aa067c19b867e807300940858d39008a328400d80a905f6000c032903f0896190401c815d031204c409a818f018a00ca01cc10b1a720bec0018045007200540ac8027014e3a8c0d540398ece06a456e4025808a328400d80a905f6000c14e810b08e2124c09c8141027e009401c8ebd1f8100e65bb8bb9162e02345ab4025892622fc0228038803701140298025117e00e40228049015232840298025043e042c238805904f6019409c8141027e006c5bb8e99162d006e13d80451942009410f810b1f82045425c80c901ce01ac03688dd021611c400f815700f21b5c74b80a500362c7a03ccb6d16f101b66318c5708a62d42035c10b060a3af2032c045021634e40324059804e08bc11e8b81004a011433885c702360eb4060405380a602f40084053808a042c2388059194202a401a8053061612e423e804d207e04e40a0813f117e19ec7e088330ff22c5c5dc8b5716ee1de43c381991d2d00966fc8e0b070e017c1d384930ce2042c022903f039a18b431a832f00da009410980ac80cb3f0463e405780a2020a025c4db001d0116258800f831640e410a848f001e09a4338844b04f2042c81a848702f205dc31686410c6a0c141308331034a011402b81f3009613da02bc20f0572026a025c0cb117e1944465802f016d0116085848f028a051c120810c801f19c4225848f206a18b431a804b001e015c27a400fa06a18d4320862d2076003c085848f0ce22fec2768b2304a6011415f88711691012e27c831d09ed01160a281470482024a018c8db11960b5441288dc804318946388a23117d002e72d800a801309e40044017822e41a2004c4bb002e042c232812b1a2e019c18886a70e66353c0bc8635039e122c6fa800920ea3a8c0328d7d0876027c0d940098062050446e873302561a9c31b815b001206dc04e400982f22c8c1a4814103de32dc22f8a19029e044c02280210116012c18a8bb70012) (ReplayFast.packedGroup 5 0x2c72d819b002a008c0018015020a22fc06f80390c9a00bc465400b802a000c01381450172011408288bf053a21c41678c37004600942d6867900161fdc02a873f1c51009e0c58014803300540c580030032009c14e8113059e00f2013c015000605ec0828013053a066c0134019802a000c08280b5053a0b3c26e80311646051c0a280770076010c7d18673003100ee14e82cf15ea1d9a018c01500061374009819b002a000c14e8175020a009e72d81490002027200cc1510ecd004e00a8045006214fc009803f001202cc2e980ee80270054013818b0942004c00a8003058e14fc14e8a7500ce0b043f188bf0d861264082818301e6368c0a7801900be068c4914013802a062c250829d0082004c00180150a7e054c026864f00b622fc0028182804f005429f8027058e01b40024027802a062c00a829d004e014401d80331f620b5a01dc53f117e16b433c87f70fe21dcc68e805b14ea187c6458040804f005400180310a7e0a740c188bf00760964044845b004d00ee16783ae806f011400a40338006019400a4031816e0a740188015000622fc24c807d029e000c00a8499023a34fc1c580df026e12d46c587d9065606441a540318a7e0a7443880670071009e2d6812e803f130400ac0530029004e009803a802b00e400a83df11ba012403784a5003e04c409a811f02722d7458d8b7b006e028408187050e0e1be43738d771f762da40aa8b34803f000c05b88dd002a009c0cb88bf1a1a1fe43bc85ad00de1284024864d003e2efc80b8aff098e03a40188b1b077e01dc1ca857702a201846ba4031800602dc46e8015004e065c45f8d0d0fee1dcc037801f177e131428a84a114fe19340878f7b177e013c0a28c95062a00cc0b18c66803f000c05b88dd002a009c0cb88bf1a1a1fdc3b9806f094a1284024864d025a04fc0a090730a2a30d44de846500f2007c5ad8037058e2e32013c06f0942193400a80b70a7e009c45f9073006101be32680b700de15b4670869280df000c00088ad016e19e43f88c93223901b603f8ca50fc615b46f7406b90e242ea031c003000200a202bc023003a19f43f88c93008e03fc43d800300460074326818b01be12d4438835908b6021a023c01d10b1008e00e8025011e008c01f401d816e015c020802505ce01bc00e845b0cf61fdc3b987690c9a06fc5c788ae803b000c02b867b0fe2324c012804105ce01bc0c581f9003a207c716806b0942037c27a401d800604f40c58121003a045c0c9820d17ee06041238047056e2d3202bc0570006062c037806d103e007433d88bf0fe20e6468e80711922018c25084e306b101c60c584e700c5))) (q (q (ReplayFast.packedGroup 4 0x37c45f80b31b82346a006c0150022003c0c68015001a011400e400d802a000c006907706ca022425080df0cf61fc46498caf006900360018015006e00741b28089000e128406f82fb001900460058856801f002c42b8015001e012c00e400f802a000c07b80eb031a00ac0168007001e123c24c8051025a138445f8a2b027a32a40dc83af01220164004853f0c8d003e00a818d001e0054005801f01e203ac0c680cf16ba31f45df8b69010a15644e8400f8006005422d840b020a136445f800f016e034446d400b80060004001801100160a7443882cf0026026404e8c188023000c0008015053a01cc005801300360042005c015001613a41fd400b802a000c005810500260a741678027003232c409081230252005c0b381610336061c10684ed1986008200bc003002a0a74167800b0026009c00c8129020a32c4091801702c6057a00bc0150006066c00b84ed004303e40b64019802a002c14e8871059e006426e84d902d22e6c5898c33165a038400f8a2c80330a7443882cf186e0054001800f0046002c07d829d020a042401088bf0b5a02d443886790fee1cfc15482a70172069c02a80428017002c14e806a8017005400f800b004e0a7443882cf09ba13b40bb8b2306922e545b8898d1655002e00a8003008a006418281050026) (ReplayFast.packedGroup 3 0x1e00a8041003a001c17d881f12ca017448f40098156001600a80050046004445f803f001a19340318ced0942004c0044005802a002c00f801b000a001c00b88bf1bf6128487f867b0fee1da4223800d031608e40a080210112116c7e3845714be214449a4021802a37ec25084e106c9006e00b88bf1a0a37ec250800d0036232c009c0150006004a00dc0150016006600e8856802f002c00a8011003a00143ad805710f6396440f40138316037c0dd807b08d5004600a8003001a1264019818508d5003e00584a90ba60bcc435400d802a01140018015001a00fc0c6800f0022007483b83650112065401480ab0942)) (q (ReplayFast.packedGroup 1 0x11400a800b000a000445f804700210006005801500060014004800d0002001c25a80190025001e0058d0d0fe2324c2d680410c9a001c43e800f00d1) (ReplayFast.packedGroup 0 0x2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23793 : (runProg 6 (evenMask 217) (s23793,get4 s23793 0) p23793).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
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
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h27 h30 h32 h42 h43 h46 h58 h64 h78 h79 h87 h91 h96 h106 h107 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4333 u27 27) u43 43) u91 91) u107 107)
  have u66 := (R (R (R (R Z4334 u27 27) u43 43) u91 91) u107 107)
  have u3 := (R (R (R (R Z4335 u27 27) u43 43) u91 91) u107 107)
  have u67 := (R (R (R (R Z4336 u27 27) u43 43) u91 91) u107 107)
  have u60 := (R (R (R (R (R Z5478 u27 27) u43 43) u91 91) u107 107) u124 124)
  have good : Claims4 f s23793 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3881,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1016 68),(R Z6086 u46 46),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2025,(R Z7666 u64 64),Z2025,Z2025⟩,Z2898⟩,⟨⟨(R u4 Z347 4),Z5368,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u87 Z1212 87),Z6402,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2334,(R Z7842 u64 64),Z2334,Z2334⟩,(R (R (R (R Z3184 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z5505 u27 27) u91 91),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u78 Z1546 78),(R Z6706 u64 64),(R u78 Z1546 78),(R u78 Z1546 78)⟩,(R u57 (R u53 Z2518 53) 57),Z3441⟩,⟨⟨(R u32 Z777 32),(R (R Z5791 u43 43) u107 107),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u68 Z1851 68),Z7421,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2736 53),Z3689⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z5094 u27 27) u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1079,Z6162,Z1079,Z1079⟩,⟨Z2058,(R Z7701 u46 46),Z2058,Z2058⟩,(R u57 Z2922 57)⟩,⟨⟨(R u1 Z392 1),Z5408,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1291,(R Z6490 u64 64),Z1291,Z1291⟩,Z2401,Z3259⟩,⟨⟨(R u78 Z682 78),(R (R Z5552 u43 43) u107 107),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R u32 Z1631 32) u64 64),Z6934,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,Z2608,Z3500⟩,⟨⟨(R u65 Z845 65),Z5824,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u53 Z1891 53),(R Z7448 u30 30),(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u53 Z2755 53),Z3753⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5159 u43 43) u107 107),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1119,Z6250,Z1119,Z1119⟩,⟨Z2081,(R (R Z7747 u30 30) u64 64),Z2081,Z2081⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z472 78),(R (R Z5446 u27 27) u91 91),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1339,(R Z6562 u30 30),Z1339,Z1339⟩,Z2454,Z3323⟩,⟨⟨(R u78 Z698 78),Z5659,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1735 u2 2),(R Z7081 u64 64),(R Z1735 u2 2),(R Z1735 u2 2)⟩,Z2667,Z3568⟩,⟨⟨(R Z911 u66 66),Z5871,(R Z911 u66 66),(R Z911 u66 66)⟩,⟨(R Z1949 u46 46),(R Z7487 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u117 Z2787 117),Z3787⟩⟩,⟨⟨⟨(R Z277 u66 66),(R (R Z5323 u27 27) u91 91),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨(R u87 Z1172 87),Z6330,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u60 (R u42 Z2256 42) 60),Z7788,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,(R (R u60 (R Z3075 u58 58) 60) u64 64)⟩,⟨⟨(R u4 Z564 4),(R (R (R (R Z5476 u27 27) u43 43) u91 91) u107 107),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1470 u30 30),Z6654,(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2491,Z3382⟩,⟨⟨(R u79 Z742 79),Z5704,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z7237 u64 64),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R Z2713 u124 124),Z3629⟩,⟨⟨(R u4 Z980 4),(R Z6014 u46 46),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1982,(R Z7577 u64 64),Z1982,Z1982⟩,(R u117 (R u87 Z2845 87) 117),Z3858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3885,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u53 Z1041 53),Z6106,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2029,(R Z7681 u64 64),Z2029,Z2029⟩,Z2902⟩,⟨⟨(R u68 Z361 68),(R (R Z5383 u43 43) u107 107),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1235,Z6426,Z1235,Z1235⟩,⟨Z2346,(R (R Z7850 u46 46) u64 64),Z2346,Z2346⟩,Z3206⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z5526,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R (R (R Z1579 u15 15) u23 23) u27 27),Z6788,(R (R (R Z1579 u15 15) u23 23) u27 27),(R (R (R Z1579 u15 15) u23 23) u27 27)⟩,(R u121 (R u117 Z2544 117) 121),Z3469⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R (R Z5798 u43 43) u107 107),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u68 Z1859 68),(R Z7430 u46 46),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2741 117),Z3707⟩⟩,⟨⟨⟨(R u68 Z170 68),Z5103,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1100 u30 30),Z6178,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2066,(R Z7719 u46 46),Z2066,Z2066⟩,(R u121 Z2930 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z5419 u27 27) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1311 u30 30) u58 58),Z6510,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2415,Z3292⟩,⟨⟨(R u78 Z686 78),(R (R Z5557 u43 43) u107 107),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1680,(R Z6981 u64 64),Z1680,Z1680⟩,Z2621,Z3517⟩,⟨⟨Z869,Z5837,Z869,Z869⟩,⟨(R u117 Z1907 117),Z7455,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2759 53),Z3759⟩⟩,⟨⟨⟨(R u65 Z212 65),Z5168,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1125,Z6270,Z1125,Z1125⟩,⟨(R u121 Z2126 121),(R (R Z7758 u30 30) u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2981 121)⟩,⟨⟨(R (R (R Z514 u3 3) u15 15) u27 27),(R (R Z5453 u27 27) u91 91),(R (R (R Z514 u3 3) u15 15) u27 27),(R (R (R Z514 u3 3) u15 15) u27 27)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z6578,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,Z2472,Z3341⟩,⟨⟨(R u78 Z702 78),(R (R Z5676 u43 43) u107 107),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1761 u66 66),(R Z7124 u46 46),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2673,Z3591⟩,⟨⟨(R Z916 u66 66),Z5966,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1961,(R Z7508 u46 46),Z1961,Z1961⟩,(R u53 Z2807 53),Z3803⟩⟩,⟨⟨⟨(R (R (R Z306 u3 3) u15 15) u23 23),(R (R Z5331 u43 43) u107 107),(R (R (R Z306 u3 3) u15 15) u23 23),(R (R (R Z306 u3 3) u15 15) u23 23)⟩,⟨(R u87 Z1179 87),(R Z6346 u64 64),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R (R (R Z2291 u106 106) u107 107) u124 124),(R Z7804 u46 46),(R (R (R Z2291 u106 106) u107 107) u124 124),(R (R (R Z2291 u106 106) u107 107) u124 124)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z580 68),(R (R Z5482 u27 27) u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1495,Z6666,Z1495,Z1495⟩,Z2495,Z3388⟩,⟨⟨(R u79 Z746 79),(R (R Z5719 u43 43) u107 107),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1818,(R (R Z7289 u46 46) u64 64),Z1818,Z1818⟩,(R Z2717 u124 124),Z3641⟩,⟨⟨(R u4 Z987 4),(R Z6028 u64 64),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1995,(R (R Z7629 u46 46) u64 64),Z1995,Z1995⟩,Z2859,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5079 u43 43) u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1058 117),Z6122,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2038,(R Z7688 u30 30),Z2038,Z2038⟩,Z2906⟩,⟨⟨(R u68 Z372 68),(R (R Z5389 u43 43) u107 107),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1256 u27 27),(R Z6446 u64 64),(R Z1256 u27 27),(R Z1256 u27 27)⟩,Z2382,Z3211⟩,⟨⟨(R u78 Z635 78),(R (R Z5533 u43 43) u107 107),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z6834,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,Z2573,Z3475⟩,⟨⟨(R u1 Z814 1),(R (R Z5806 u43 43) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1864 68),Z7438,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2747 117),Z3713⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),Z5114,(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨Z1105,Z6202,Z1105,Z1105⟩,⟨Z2071,Z7724,Z2071,Z2071⟩,(R u121 Z2935 121)⟩,⟨⟨(R u65 Z424 65),(R (R Z5424 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1325,(R Z6530 u64 64),Z1325,Z1325⟩,(R u79 Z2431 79),(R (R Z3312 u96 96) u124 124)⟩,⟨⟨(R u78 Z690 78),Z5565,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u65 Z1698 65),(R Z7026 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2635,Z3534⟩,⟨⟨Z879,Z5843,Z879,Z879⟩,⟨(R u117 Z1914 117),(R Z7460 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2763 53),Z3775⟩⟩,⟨⟨⟨Z244,(R (R Z5313 u27 27) u91 91),Z244,Z244⟩,⟨(R u87 Z1157 87),Z6294,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u42 Z2140 42),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u42 Z2140 42),(R u42 Z2140 42)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z548 4),(R (R Z5458 u27 27) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z6614 u46 46),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,Z2481,Z3355⟩,⟨⟨(R u79 Z733 79),Z5686,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1765,(R Z7144 u64 64),Z1765,Z1765⟩,Z2679,Z3596⟩,⟨⟨(R (R Z941 u3 3) u27 27),Z5982,(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨Z1968,Z7520,Z1968,Z1968⟩,(R u53 Z2818 53),Z3827⟩⟩,⟨⟨⟨(R u87 (R u79 Z327 79) 87),Z5355,(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨(R u32 Z1193 32),Z6366,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2295,(R Z7822 u64 64),Z2295,Z2295⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z587 68),(R (R Z5488 u27 27) u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1499,(R Z6674 u46 46),Z1499,Z1499⟩,Z2500,Z3415⟩,⟨⟨(R u79 Z750 79),Z5728,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u4 Z1828 4),(R Z7349 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2724 53),Z3649⟩,⟨⟨(R u68 Z1002 68),Z6050,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2005,Z7641,Z2005,Z2005⟩,(R Z2880 u64 64),Z3873⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z5087,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z6146,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2046,(R (R Z7693 u30 30) u46 46),Z2046,Z2046⟩,Z2910⟩,⟨⟨(R u68 Z379 68),Z5397,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1279 121),Z6470,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u78 Z2389 78),(R Z3235 u64 64)⟩,⟨⟨(R u79 Z641 79),Z5538,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1623 32),(R Z6877 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R Z2585 u58 58),Z3489⟩,⟨⟨(R u1 Z828 1),(R (R Z5813 u43 43) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u53 Z1879 53),Z7442,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2751 117),Z3738⟩⟩,⟨⟨⟨(R u1 Z181 1),Z5137,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1115,Z6226,Z1115,Z1115⟩,⟨Z2077,(R Z7731 u64 64),Z2077,Z2077⟩,(R u121 Z2939 121)⟩,⟨⟨Z440,(R (R Z5429 u27 27) u91 91),Z440,Z440⟩,⟨Z1331,(R Z6546 u30 30),Z1331,Z1331⟩,(R u79 Z2442 79),(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R u78 Z694 78),Z5583,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u42 Z1720 42),Z7071,(R u42 Z1720 42),(R u42 Z1720 42)⟩,Z2660,Z3560⟩,⟨⟨(R Z888 u2 2),Z5859,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨Z1928,(R Z7478 u64 64),Z1928,Z1928⟩,(R u117 Z2783 117),Z3782⟩⟩,⟨⟨⟨(R u78 Z262 78),(R (R Z5319 u27 27) u91 91),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1162 87),(R Z6310 u30 30),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),Z7782,(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,(R u60 Z3062 60)⟩,⟨⟨(R u4 Z557 4),(R (R Z5463 u27 27) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1447,Z6634,Z1447,Z1447⟩,Z2485,Z3373⟩,⟨⟨(R u79 Z738 79),Z5697,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R (R Z1789 u3 3) u43 43),Z7164,(R (R Z1789 u3 3) u43 43),(R (R Z1789 u3 3) u43 43)⟩,(R u60 Z2684 60),Z3615⟩,⟨⟨Z970,Z5998,Z970,Z970⟩,⟨Z1974,(R Z7557 u46 46),Z1974,Z1974⟩,(R u117 Z2835 117),Z3833⟩⟩,⟨⟨⟨(R u4 Z340 4),Z5362,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u32 Z1200 32),Z6382,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2319 u46 46),Z7835,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨Z595,(R (R Z5498 u27 27) u91 91),Z595,Z595⟩,⟨(R u78 Z1536 78),(R Z6690 u46 46),(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2504,Z3425⟩,⟨⟨(R u79 Z754 79),Z5748,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u4 Z1836 4),(R Z7391 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2729 53),Z3675⟩,⟨⟨(R u68 Z1010 68),Z6070,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2012,(R (R Z7651 u30 30) u64 64),Z2012,Z2012⟩,(R Z2885 u64 64),Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3882,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,Z6090,Z1023,Z1023⟩,⟨Z2026,(R Z7672 u64 64),Z2026,Z2026⟩,Z2899⟩,⟨⟨(R u4 Z351 4),Z5369,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u87 Z1215 87),Z6406,(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2342,(R Z7843 u46 46),Z2342,Z2342⟩,Z3199⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z5508 u27 27) u91 91),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R Z1548 u96 96),(R Z6710 u64 64),(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u57 (R u53 Z2524 53) 57),Z3443⟩,⟨⟨(R u32 Z778 32),(R (R Z5792 u43 43) u107 107),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u68 Z1853 68),(R Z7424 u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2737 117),Z3691⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z5095 u27 27) u91 91),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1082,(R Z6166 u64 64),Z1082,Z1082⟩,⟨Z2059,(R Z7704 u64 64),Z2059,Z2059⟩,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z395 1),Z5411,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1296,(R Z6494 u30 30),Z1296,Z1296⟩,Z2403,Z3260⟩,⟨⟨(R u78 Z683 78),(R (R Z5553 u43 43) u107 107),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z6940,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,Z2610,Z3501⟩,⟨⟨(R u65 Z851 65),Z5827,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1900 117),(R (R Z7449 u30 30) u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u53 Z2756 53),Z3756⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5161 u43 43) u107 107),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1121,(R Z6254 u30 30),Z1121,Z1121⟩,⟨Z2082,(R (R Z7753 u30 30) u64 64),Z2082,Z2082⟩,(R u121 Z2945 121)⟩,⟨⟨(R u78 Z478 78),(R (R Z5448 u27 27) u91 91),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1394,(R (R Z6566 u30 30) u64 64),Z1394,Z1394⟩,Z2459,Z3331⟩,⟨⟨(R u78 Z699 78),Z5661,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1744,(R Z7117 u64 64),Z1744,Z1744⟩,(R u60 Z2668 60),Z3569⟩,⟨⟨(R Z913 u66 66),Z5954,(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1951,(R Z7500 u64 64),Z1951,Z1951⟩,(R u117 Z2788 117),Z3789⟩⟩,⟨⟨⟨Z281,(R (R Z5326 u27 27) u91 91),Z281,Z281⟩,⟨(R u87 Z1176 87),(R Z6334 u46 46),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u60 (R u42 Z2258 42) 60),(R Z7790 u64 64),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,(R (R u60 (R Z3078 u58 58) 60) u64 64)⟩,⟨⟨(R u4 Z566 4),(R (R (R (R Z5477 u27 27) u43 43) u91 91) u107 107),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1471 u30 30),(R Z6657 u46 46),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2492,Z3384⟩,⟨⟨(R u79 Z743 79),Z5707,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1814 u67 67),(R Z7247 u64 64),(R Z1814 u67 67),(R Z1814 u67 67)⟩,(R Z2714 u124 124),Z3633⟩,⟨⟨(R u4 Z982 4),Z6018,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1984,Z7586,Z1984,Z1984⟩,(R u117 Z2846 117),Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),Z3886,(R (R (R u1 Z18 1) u2 2) u3 3),(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨(R Z1044 u23 23),Z6110,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2030,(R (R Z7684 u46 46) u64 64),Z2030,Z2030⟩,Z2903⟩,⟨⟨(R u68 Z365 68),(R (R Z5384 u43 43) u107 107),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1242 57),Z6430,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2347,Z3207⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z5528,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z6790,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,(R u121 (R u117 Z2550 117) 121),Z3470⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R Z5801 u43 43) u107 107),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R u68 Z1860 68),(R Z7433 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2742 117),Z3708⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5104,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1101 u30 30),Z6182,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2067,Z7720,Z2067,Z2067⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z5420 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6514,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R Z2426 u15 15) u43 43),Z3293⟩,⟨⟨(R u78 Z687 78),(R (R Z5558 u43 43) u107 107),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1689 65),(R Z6988 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2622,Z3527⟩,⟨⟨Z873,Z5838,Z873,Z873⟩,⟨(R u117 Z1909 117),Z7456,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2760 53),Z3761⟩⟩,⟨⟨⟨(R u65 Z214 65),Z5182,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1126,Z6274,Z1126,Z1126⟩,⟨(R u121 Z2128 121),(R (R Z7759 u30 30) u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z2999⟩,⟨⟨(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R (R Z5455 u27 27) u43 43) u91 91) u107 107),(R (R (R Z515 u3 3) u15 15) u43 43),(R (R (R Z515 u3 3) u15 15) u43 43)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z6602,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,(R (R Z2475 u46 46) u64 64),Z3351⟩,⟨⟨(R u78 Z703 78),(R (R Z5678 u43 43) u107 107),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1762 u66 66) u106 106),(R Z7127 u64 64),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u60 Z2675 60),Z3593⟩,⟨⟨Z917,Z5970,Z917,Z917⟩,⟨Z1963,Z7510,Z1963,Z1963⟩,(R u53 Z2808 53),Z3806⟩⟩,⟨⟨⟨(R u87 (R u79 Z321 79) 87),Z5332,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u87 Z1180 87),Z6350,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R Z7814 u46 46) u64 64),(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z581 68),(R (R Z5483 u27 27) u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1496,(R Z6669 u64 64),Z1496,Z1496⟩,Z2496,Z3390⟩,⟨⟨(R u79 Z747 79),(R (R Z5721 u43 43) u107 107),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u4 Z1822 4),Z7302,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z2718 u124 124),Z3642⟩,⟨⟨(R u4 Z989 4),Z6030,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1999,(R Z7633 u30 30),Z1999,Z1999⟩,Z2865,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5080,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1059 117),Z6126,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2040,(R Z7689 u30 30),Z2040,Z2040⟩,Z2907⟩,⟨⟨(R u68 Z373 68),Z5391,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1268 121),Z6450,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u78 Z2383 78),(R Z3232 u64 64)⟩,⟨⟨(R u79 Z637 79),Z5534,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1611 32),(R Z6838 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,Z2576,Z3477⟩,⟨⟨(R u1 Z817 1),(R (R Z5807 u43 43) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1865,Z7439,Z1865,Z1865⟩,(R u117 Z2748 117),Z3733⟩⟩,⟨⟨⟨Z175,Z5127,Z175,Z175⟩,⟨Z1110,Z6206,Z1110,Z1110⟩,⟨Z2072,(R Z7726 u64 64),Z2072,Z2072⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z427 65),(R (R Z5425 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1326,(R Z6534 u30 30),Z1326,Z1326⟩,Z2435,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u78 Z691 78),Z5571,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1700 65),(R Z7030 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2647,Z3550⟩,⟨⟨Z882,Z5855,Z882,Z882⟩,⟨(R u117 Z1917 117),(R Z7467 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2780 117),Z3776⟩⟩,⟨⟨⟨(R (R Z249 u2 2) u14 14),(R (R Z5315 u27 27) u91 91),(R (R Z249 u2 2) u14 14),(R (R Z249 u2 2) u14 14)⟩,⟨(R u87 Z1158 87),Z6298,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u42 Z2151 42),(R (R Z7767 u30 30) u64 64),(R u42 Z2151 42),(R u42 Z2151 42)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z551 4),(R (R Z5459 u27 27) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1444 u91 91) u124 124),Z6622,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,Z2482,Z3357⟩,⟨⟨(R u79 Z734 79),Z5689,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1771,Z7158,Z1771,Z1771⟩,(R u60 Z2680 60),Z3609⟩,⟨⟨(R (R (R Z942 u3 3) u23 23) u27 27),Z5986,(R (R (R Z942 u3 3) u23 23) u27 27),(R (R (R Z942 u3 3) u23 23) u27 27)⟩,⟨Z1971,(R Z7521 u64 64),Z1971,Z1971⟩,(R u53 Z2820 53),Z3828⟩⟩,⟨⟨⟨Z334,Z5356,Z334,Z334⟩,⟨Z1195,Z6370,Z1195,Z1195⟩,⟨Z2310,Z7825,Z2310,Z2310⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z589 68),(R (R Z5492 u27 27) u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1531,Z6678,Z1531,Z1531⟩,Z2501,Z3417⟩,⟨⟨(R u79 Z751 79),Z5738,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u4 Z1831 4),(R Z7352 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2725 53),Z3651⟩,⟨⟨(R u68 Z1004 68),Z6054,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2007,(R Z7642 u64 64),Z2007,Z2007⟩,(R Z2881 u64 64),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z5088 u27 27) u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),Z6150,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2052,(R Z7694 u30 30),Z2052,Z2052⟩,Z2911⟩,⟨⟨Z384,Z5403,Z384,Z384⟩,⟨(R u121 Z1280 121),Z6474,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u78 Z2390 78),Z3244⟩,⟨⟨(R u78 Z679 78),Z5540,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z6880 u46 46) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,Z2601,Z3491⟩,⟨⟨Z833,(R (R Z5816 u43 43) u107 107),Z833,Z833⟩,⟨(R u53 Z1883 53),(R Z7443 u64 64),(R u53 Z1883 53),(R u53 Z1883 53)⟩,(R u117 Z2752 117),Z3739⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z5139 u43 43) u107 107),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1116,Z6234,Z1116,Z1116⟩,⟨Z2078,(R (R Z7737 u30 30) u46 46),Z2078,Z2078⟩,(R u121 Z2941 121)⟩,⟨⟨(R u42 Z450 42),(R (R Z5430 u27 27) u91 91),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1336,(R Z6550 u30 30),Z1336,Z1336⟩,(R u79 Z2443 79),Z3317⟩,⟨⟨(R u78 Z695 78),Z5586,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u42 Z1723 42),Z7076,(R u42 Z1723 42),(R u42 Z1723 42)⟩,Z2661,Z3563⟩,⟨⟨Z895,Z5864,Z895,Z895⟩,⟨Z1937,(R Z7479 u46 46),Z1937,Z1937⟩,(R u117 Z2784 117),Z3783⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R Z5320 u27 27) u91 91),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u87 Z1163 87),Z6318,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2242,Z7784,Z2242,Z2242⟩,(R u60 Z3072 60)⟩,⟨⟨(R u4 Z560 4),(R (R (R (R Z5473 u27 27) u43 43) u91 91) u107 107),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1461,(R Z6638 u46 46),Z1461,Z1461⟩,Z2486,Z3375⟩,⟨⟨(R u79 Z739 79),Z5698,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R Z1790 u3 3) u43 43),(R Z7166 u64 64),(R (R Z1790 u3 3) u43 43),(R (R Z1790 u3 3) u43 43)⟩,Z2689,Z3619⟩,⟨⟨(R u4 Z973 4),Z6002,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1975,(R (R Z7563 u46 46) u64 64),Z1975,Z1975⟩,(R u117 (R u87 Z2836 87) 117),Z3835⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z5364 u43 43) u107 107),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u32 Z1202 32),(R Z6386 u46 46),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2320 u46 46),(R Z7836 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R (R (R (R Z3181 u30 30) u46 46) u58 58) u64 64)⟩,⟨⟨Z599,(R (R Z5499 u27 27) u91 91),Z599,Z599⟩,⟨(R u78 Z1543 78),(R Z6694 u46 46),(R u78 Z1543 78),(R u78 Z1543 78)⟩,Z2505,Z3427⟩,⟨⟨(R u79 Z755 79),Z5752,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u4 Z1837 4),(R (R Z7394 u46 46) u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2731 53),Z3677⟩,⟨⟨(R u68 Z1012 68),Z6074,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2013,Z7655,Z2013,Z2013⟩,Z2891,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3883,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1030 53),Z6094,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2027,(R Z7677 u64 64),Z2027,Z2027⟩,Z2900⟩,⟨⟨(R u4 Z352 4),Z5372,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u87 Z1218 87),(R Z6410 u30 30),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2344,(R (R Z7845 u46 46) u64 64),Z2344,Z2344⟩,Z3200⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z5521,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1553,(R Z6730 u64 64),Z1553,Z1553⟩,(R u57 (R u53 Z2525 53) 57),Z3445⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R Z5794 u43 43) u107 107),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u68 Z1854 68),Z7428,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2738 117),Z3692⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5097 u27 27) u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1088,Z6170,Z1088,Z1088⟩,⟨Z2062,(R Z7708 u46 46),Z2062,Z2062⟩,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z398 1),Z5414,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,Z6502,Z1302,Z1302⟩,Z2404,Z3261⟩,⟨⟨(R u78 Z684 78),(R (R Z5554 u43 43) u107 107),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1659,(R Z6945 u64 64),Z1659,Z1659⟩,Z2611,Z3503⟩,⟨⟨Z859,Z5828,Z859,Z859⟩,⟨(R u117 Z1903 117),(R Z7450 u30 30),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2757 53),Z3757⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5163 u43 43) u107 107),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1123,Z6258,Z1123,Z1123⟩,⟨Z2083,(R Z7754 u30 30),Z2083,Z2083⟩,(R u121 Z2977 121)⟩,⟨⟨(R (R Z490 u66 66) u106 106),(R (R Z5449 u27 27) u91 91),(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R u32 Z1406 32),(R (R Z6568 u30 30) u64 64),(R u32 Z1406 32),(R u32 Z1406 32)⟩,Z2461,Z3337⟩,⟨⟨(R u78 Z700 78),Z5662,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1750,(R Z7118 u30 30),Z1750,Z1750⟩,(R u60 Z2671 60),Z3570⟩,⟨⟨(R Z914 u66 66),Z5958,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1954,Z7501,Z1954,Z1954⟩,(R u117 Z2789 117),Z3799⟩⟩,⟨⟨⟨(R (R (R Z302 u3 3) u15 15) u23 23),Z5328,(R (R (R Z302 u3 3) u15 15) u23 23),(R (R (R Z302 u3 3) u15 15) u23 23)⟩,⟨(R u87 Z1177 87),Z6338,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R (R (R Z2289 u106 106) u107 107) u124 124),(R Z7792 u46 46),(R (R (R Z2289 u106 106) u107 107) u124 124),(R (R (R Z2289 u106 106) u107 107) u124 124)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z574 68),(R (R (R (R Z5479 u27 27) u43 43) u91 91) u107 107),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1472 u30 30),(R Z6658 u46 46),(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2493,Z3385⟩,⟨⟨(R u79 Z744 79),(R (R Z5717 u43 43) u107 107),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z7256 u30 30) u64 64),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,Z2715,Z3635⟩,⟨⟨(R u4 Z984 4),Z6022,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1985,(R (R Z7596 u30 30) u64 64),Z1985,Z1985⟩,(R u117 (R u87 Z2847 87) 117),Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5073 u27 27) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z6114,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z2032,(R Z7686 u64 64),Z2032,Z2032⟩,Z2904⟩,⟨⟨(R u68 Z366 68),(R (R Z5386 u43 43) u107 107),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1253 57),(R Z6434 u46 46),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2376,Z3208⟩,⟨⟨(R u78 Z631 78),Z5530,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u87 Z1594 87),(R Z6792 u64 64),(R u87 Z1594 87),(R u87 Z1594 87)⟩,(R u121 (R u117 Z2551 117) 121),Z3471⟩,⟨⟨(R u78 Z797 78),(R (R Z5802 u43 43) u107 107),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u68 Z1862 68),(R Z7434 u30 30),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2744 117),Z3710⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5106 u43 43) u107 107),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1103,Z6186,Z1103,Z1103⟩,⟨Z2068,(R Z7722 u64 64),Z2068,Z2068⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5422 u27 27) u43 43) u91 91) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z6518 u46 46),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2429,Z3298⟩,⟨⟨(R u78 Z688 78),Z5560,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u65 Z1692 65),(R Z6991 u64 64),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2623,Z3530⟩,⟨⟨Z875,Z5839,Z875,Z875⟩,⟨(R u117 Z1911 117),(R Z7457 u46 46),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2761 53),Z3762⟩⟩,⟨⟨⟨Z225,Z5189,Z225,Z225⟩,⟨Z1127,(R Z6278 u46 46),Z1127,Z1127⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7760 u30 30),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R (R (R Z543 u67 67) u91 91) u107 107),(R (R Z5456 u27 27) u91 91),(R (R (R Z543 u67 67) u91 91) u107 107),(R (R (R Z543 u67 67) u91 91) u107 107)⟩,⟨(R (R Z1441 u91 91) u96 96),Z6606,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,(R (R Z2477 u46 46) u64 64),Z3352⟩,⟨⟨(R u78 Z704 78),(R (R Z5679 u43 43) u107 107),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R Z1763 u66 66) u106 106),(R (R Z7133 u30 30) u46 46),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,(R u60 Z2677 60),Z3594⟩,⟨⟨(R (R (R Z938 u3 3) u23 23) u27 27),Z5974,(R (R (R Z938 u3 3) u23 23) u27 27),(R (R (R Z938 u3 3) u23 23) u27 27)⟩,⟨Z1965,(R Z7511 u64 64),Z1965,Z1965⟩,(R u53 Z2809 53),Z3823⟩⟩,⟨⟨⟨(R u79 Z322 79),Z5334,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u87 Z1181 87),Z6358,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R (R Z2293 u107 107) u124 124),Z7818,(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z583 68),(R (R Z5484 u27 27) u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1497,(R Z6670 u64 64),Z1497,Z1497⟩,Z2497,Z3412⟩,⟨⟨(R u79 Z748 79),(R (R Z5723 u43 43) u107 107),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u4 Z1825 4),(R Z7306 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2721 53),Z3645⟩,⟨⟨(R u4 Z990 4),Z6042,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2000,Z7638,Z2000,Z2000⟩,Z2866,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5081,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z6130 u30 30),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2041,(R Z7691 u30 30),Z2041,Z2041⟩,Z2908⟩,⟨⟨(R u68 Z377 68),Z5392,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1270 121),(R Z6454 u30 30),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u78 Z2384 78),(R Z3233 u64 64)⟩,⟨⟨(R u79 Z638 79),Z5536,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1612 32),(R (R Z6847 u30 30) u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R Z2581 u58 58),Z3481⟩,⟨⟨(R u1 Z819 1),(R (R Z5810 u43 43) u107 107),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1871,(R Z7440 u46 46),Z1871,Z1871⟩,(R u117 Z2749 117),Z3735⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5130,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1113,Z6214,Z1113,Z1113⟩,⟨Z2073,(R Z7727 u46 46),Z2073,Z2073⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z428 65),(R (R Z5426 u27 27) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1327,(R Z6538 u30 30),Z1327,Z1327⟩,(R u79 Z2436 79),(R Z3314 u96 96)⟩,⟨⟨(R u78 Z692 78),Z5572,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u65 Z1703 65),(R (R Z7033 u46 46) u64 64),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2648,Z3553⟩,⟨⟨(R Z885 u2 2),Z5856,(R Z885 u2 2),(R Z885 u2 2)⟩,⟨Z1919,(R Z7473 u64 64),Z1919,Z1919⟩,(R u117 Z2781 117),Z3778⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R Z5316 u27 27) u91 91),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R u87 Z1160 87),Z6302,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R Z7768 u30 30) u64 64),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,(R u60 Z3060 60)⟩,⟨⟨(R u4 Z554 4),(R (R Z5460 u27 27) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z6626 u64 64),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,Z2483,Z3359⟩,⟨⟨(R u79 Z736 79),Z5693,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R (R Z1787 u3 3) u43 43),Z7160,(R (R Z1787 u3 3) u43 43),(R (R Z1787 u3 3) u43 43)⟩,(R u60 Z2681 60),Z3613⟩,⟨⟨(R u87 Z956 87),(R Z5990 u30 30),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1972,(R (R Z7530 u30 30) u64 64),Z1972,Z1972⟩,(R u117 Z2833 117),Z3829⟩⟩,⟨⟨⟨(R u4 Z335 4),Z5357,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1196 32),Z6374,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2316 u46 46),(R (R Z7829 u46 46) u64 64),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3158⟩,⟨⟨(R u68 Z590 68),(R (R Z5493 u27 27) u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u78 Z1532 78),Z6682,(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2502,Z3422⟩,⟨⟨(R u79 Z752 79),Z5739,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u4 Z1833 4),(R (R Z7361 u30 30) u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2726 53),Z3671⟩,⟨⟨(R u68 Z1006 68),Z6058,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2008,(R Z7643 u30 30),Z2008,Z2008⟩,(R Z2883 u64 64),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R Z5090 u27 27) u91 91),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R Z6154 u46 46),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2055,(R (R Z7696 u30 30) u64 64),Z2055,Z2055⟩,(R u57 Z2920 57)⟩,⟨⟨Z387,Z5404,Z387,Z387⟩,⟨Z1288,(R Z6478 u46 46),Z1288,Z1288⟩,(R u78 Z2394 78),Z3247⟩,⟨⟨(R u78 Z680 78),Z5541,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R Z6882 u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,Z2602,Z3495⟩,⟨⟨(R u65 Z840 65),Z5822,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1885 53),(R Z7444 u30 30),(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z2753,Z3741⟩⟩,⟨⟨⟨(R u1 Z192 1),Z5141,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1117,Z6238,Z1117,Z1117⟩,⟨Z2079,(R (R Z7740 u30 30) u64 64),Z2079,Z2079⟩,(R u121 Z2942 121)⟩,⟨⟨(R u42 Z456 42),(R (R Z5443 u27 27) u91 91),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1337,(R (R Z6554 u30 30) u46 46),Z1337,Z1337⟩,(R u79 Z2447 79),Z3319⟩,⟨⟨(R u78 Z696 78),(R (R Z5654 u43 43) u107 107),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u42 Z1726 42),Z7077,(R u42 Z1726 42),(R u42 Z1726 42)⟩,Z2665,Z3564⟩,⟨⟨Z899,Z5865,Z899,Z899⟩,⟨(R Z1945 u46 46),(R Z7482 u64 64),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 Z2785 117),Z3784⟩⟩,⟨⟨⟨(R u78 Z269 78),(R (R Z5321 u27 27) u91 91),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u87 Z1164 87),Z6322,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u42 Z2253 42),(R Z7786 u64 64),(R u42 Z2253 42),(R u42 Z2253 42)⟩,(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩,⟨⟨(R u4 Z561 4),(R (R (R (R Z5474 u27 27) u43 43) u91 91) u107 107),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1464,Z6642,Z1464,Z1464⟩,Z2488,Z3376⟩,⟨⟨(R u79 Z740 79),Z5701,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1797,(R (R Z7169 u46 46) u64 64),Z1797,Z1797⟩,Z2693,Z3620⟩,⟨⟨(R u4 Z976 4),Z6006,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1976,Z7567,Z1976,Z1976⟩,(R u117 Z2843 117),Z3837⟩⟩,⟨⟨⟨(R u4 Z345 4),Z5365,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1205 u23 23),Z6394,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2322,(R (R Z7839 u46 46) u64 64),Z2322,Z2322⟩,(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,⟨⟨Z618,(R (R Z5501 u27 27) u91 91),Z618,Z618⟩,⟨Z1544,(R (R Z6698 u46 46) u64 64),Z1544,Z1544⟩,Z2506,Z3428⟩,⟨⟨(R u79 Z757 79),(R (R Z5789 u43 43) u107 107),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u4 Z1838 4),(R Z7396 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2732 53),Z3680⟩,⟨⟨(R u68 Z1013 68),Z6078,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2021,(R Z7656 u46 46),Z2021,Z2021⟩,Z2893,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3884,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1032 53),(R Z6100 u64 64),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2028,(R Z7678 u46 46),Z2028,Z2028⟩,Z2901⟩,⟨⟨(R u4 Z353 4),(R (R Z5382 u43 43) u107 107),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1234 u96 96),Z6418,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2345,(R Z7847 u64 64),Z2345,Z2345⟩,Z3205⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R (R Z5523 u43 43) u107 107),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u32 Z1557 32),Z6787,(R u32 Z1557 32),(R u32 Z1557 32)⟩,(R u121 (R u117 Z2538 117) 121),Z3446⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R Z5795 u43 43) u107 107),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u68 Z1857 68),Z7429,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2740 117),Z3696⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5101 u27 27) u91 91),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1098 u30 30),Z6174,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2064,Z7718,Z2064,Z2064⟩,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u1 Z404 1),Z5417,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1310 u30 30) u58 58),Z6506,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2409,Z3263⟩,⟨⟨(R u78 Z685 78),(R (R Z5555 u43 43) u107 107),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u1 Z1663 1),Z6976,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2613,Z3505⟩,⟨⟨Z864,Z5834,Z864,Z864⟩,⟨(R u117 Z1905 117),(R (R Z7452 u30 30) u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2758 53),Z3758⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5164 u43 43) u107 107),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1124,Z6262,Z1124,Z1124⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z7756 u30 30),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,(R u121 Z2979 121)⟩,⟨⟨Z493,(R (R Z5450 u27 27) u91 91),Z493,Z493⟩,⟨(R u60 (R u32 Z1407 32) 60),Z6570,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,Z2463,Z3339⟩,⟨⟨(R u78 Z701 78),(R (R Z5675 u43 43) u107 107),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R Z1760 u66 66) u106 106),Z7123,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,Z2672,Z3589⟩,⟨⟨(R Z915 u66 66),Z5962,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1957,Z7504,Z1957,Z1957⟩,Z2806,Z3801⟩⟩,⟨⟨⟨(R (R Z303 u3 3) u15 15),Z5329,(R (R Z303 u3 3) u15 15),(R (R Z303 u3 3) u15 15)⟩,⟨(R u87 Z1178 87),Z6342,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R (R Z2290 u106 106) u107 107),(R (R Z7793 u46 46) u64 64),(R (R Z2290 u106 106) u107 107),(R (R Z2290 u106 106) u107 107)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z577 68),(R (R (R (R Z5480 u27 27) u43 43) u91 91) u107 107),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1478,Z6662,Z1478,Z1478⟩,Z2494,Z3386⟩,⟨⟨(R u79 Z745 79),(R (R Z5718 u43 43) u107 107),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7286 u64 64),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R Z2716 u124 124),Z3639⟩,⟨⟨(R u4 Z986 4),(R Z6026 u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1986,(R Z7622 u64 64),Z1986,Z1986⟩,(R u117 (R u87 Z2848 87) 117),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5076,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1056 117),Z6118,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2033,(R Z7687 u64 64),Z2033,Z2033⟩,Z2905⟩,⟨⟨(R u68 Z367 68),(R (R Z5388 u43 43) u107 107),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1254 57),Z6442,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R u78 Z2378 78),Z3209⟩,⟨⟨(R u78 Z633 78),Z5531,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u79 Z1595 79),(R Z6828 u64 64),(R u79 Z1595 79),(R u79 Z1595 79)⟩,Z2560,Z3472⟩,⟨⟨Z811,(R (R Z5803 u43 43) u107 107),Z811,Z811⟩,⟨(R u68 Z1863 68),Z7436,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2745 117),Z3712⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5107,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1104,Z6190,Z1104,Z1104⟩,⟨Z2070,(R Z7723 u46 46),Z2070,Z2070⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z5423 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1319,Z6526,Z1319,Z1319⟩,Z2430,Z3304⟩,⟨⟨(R u78 Z689 78),Z5562,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1694 65),(R (R Z7000 u30 30) u64 64),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2634,Z3531⟩,⟨⟨Z877,Z5842,Z877,Z877⟩,⟨(R u117 Z1913 117),Z7458,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2762 53),Z3763⟩⟩,⟨⟨⟨Z228,Z5192,Z228,Z228⟩,⟨Z1128,Z6286,Z1128,Z1128⟩,⟨(R u42 Z2138 42),(R (R Z7762 u30 30) u64 64),(R u42 Z2138 42),(R u42 Z2138 42)⟩,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z546,(R (R Z5457 u27 27) u91 91),Z546,Z546⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z6610,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,(R (R Z2478 u46 46) u64 64),Z3353⟩,⟨⟨(R u79 Z732 79),Z5683,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R Z1764 u66 66) u106 106),(R (R Z7136 u30 30) u64 64),(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,Z2678,Z3595⟩,⟨⟨(R (R Z940 u3 3) u23 23),Z5978,(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z1966,(R Z7512 u30 30),Z1966,Z1966⟩,(R u53 Z2817 53),Z3826⟩⟩,⟨⟨⟨(R u87 Z323 87),Z5352,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨Z1182,(R Z6362 u30 30),Z1182,Z1182⟩,⟨(R (R Z2294 u106 106) u124 124),Z7821,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z586 68),(R (R Z5487 u27 27) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1498,(R Z6671 u64 64),Z1498,Z1498⟩,Z2498,Z3413⟩,⟨⟨(R u79 Z749 79),(R (R Z5724 u43 43) u107 107),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u4 Z1827 4),(R Z7342 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2722 53),Z3647⟩,⟨⟨(R u68 Z999 68),Z6046,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2001,(R Z7639 u46 46),Z2001,Z2001⟩,Z2878,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5084,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z6138,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2044,(R Z7692 u30 30),Z2044,Z2044⟩,Z2909⟩,⟨⟨(R u68 Z378 68),Z5393,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1271 121),Z6462,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2388,(R Z3234 u64 64)⟩,⟨⟨(R u79 Z640 79),Z5537,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1614 32),(R Z6873 u64 64),(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R Z2582 u58 58),Z3488⟩,⟨⟨(R u1 Z825 1),(R (R Z5812 u43 43) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u53 Z1874 53),Z7441,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2750 117),Z3737⟩⟩,⟨⟨⟨(R u1 Z180 1),Z5131,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1114,(R Z6218 u46 46),Z1114,Z1114⟩,⟨Z2076,(R (R Z7729 u46 46) u64 64),Z2076,Z2076⟩,(R u121 Z2938 121)⟩,⟨⟨Z436,(R (R Z5427 u27 27) u91 91),Z436,Z436⟩,⟨Z1328,(R Z6542 u30 30),Z1328,Z1328⟩,(R u79 Z2437 79),(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R u78 Z693 78),Z5582,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1712,(R Z7052 u64 64),Z1712,Z1712⟩,Z2649,Z3559⟩,⟨⟨(R Z887 u2 2),Z5858,(R Z887 u2 2),(R Z887 u2 2)⟩,⟨Z1924,Z7474,Z1924,Z1924⟩,(R u117 Z2782 117),Z3780⟩⟩,⟨⟨⟨(R (R Z254 u2 2) u14 14),(R (R (R (R Z5318 u27 27) u43 43) u91 91) u107 107),(R (R Z254 u2 2) u14 14),(R (R Z254 u2 2) u14 14)⟩,⟨(R u87 Z1161 87),Z6306,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R Z7775 u64 64),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,(R u60 Z3061 60)⟩,⟨⟨(R u4 Z555 4),(R (R Z5462 u27 27) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6630,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,Z2484,Z3372⟩,⟨⟨(R u79 Z737 79),Z5694,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R Z1788 u3 3),(R Z7162 u64 64),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u60 Z2683 60),Z3614⟩,⟨⟨(R (R Z967 u67 67) u91 91),Z5994,(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,⟨Z1973,(R Z7556 u64 64),Z1973,Z1973⟩,(R u117 Z2834 117),Z3830⟩⟩,⟨⟨⟨(R u4 Z339 4),Z5359,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1197 32),Z6378,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2318 u46 46),(R Z7832 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u68 Z592 68),(R (R Z5494 u27 27) u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u78 Z1534 78),(R Z6686 u64 64),(R u78 Z1534 78),(R u78 Z1534 78)⟩,Z2503,Z3424⟩,⟨⟨(R u79 Z753 79),Z5743,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u4 Z1834 4),(R Z7387 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2728 53),Z3672⟩,⟨⟨(R u68 Z1008 68),(R Z6062 u30 30),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2010,(R (R Z7648 u30 30) u46 46),Z2010,Z2010⟩,(R Z2884 u64 64),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R (R (R Z5093 u27 27) u43 43) u91 91) u107 107),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1076,Z6158,Z1076,Z1076⟩,⟨Z2056,Z7700,Z2056,Z2056⟩,(R u57 Z2921 57)⟩,⟨⟨(R u1 Z389 1),Z5407,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1290,Z6486,Z1290,Z1290⟩,(R Z2395 u106 106),Z3258⟩,⟨⟨(R u78 Z681 78),(R (R Z5551 u43 43) u107 107),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6900 u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,Z2607,Z3498⟩,⟨⟨(R u65 Z843 65),Z5823,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1888 53),(R Z7447 u30 30),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u53 Z2754 53),Z3750⟩⟩,⟨⟨⟨(R u1 Z193 1),(R (R Z5157 u43 43) u107 107),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1118,Z6246,Z1118,Z1118⟩,⟨Z2080,(R (R Z7744 u30 30) u46 46),Z2080,Z2080⟩,(R u121 Z2943 121)⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R (R (R (R Z5445 u27 27) u43 43) u91 91) u107 107),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨Z1338,(R Z6558 u30 30),Z1338,Z1338⟩,(R Z2448 u107 107),Z3321⟩,⟨⟨(R u78 Z697 78),Z5657,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u42 Z1729 42),Z7079,(R u42 Z1729 42),(R u42 Z1729 42)⟩,Z2666,Z3566⟩,⟨⟨Z908,Z5868,Z908,Z908⟩,⟨(R Z1948 u46 46),(R (R Z7485 u46 46) u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u117 Z2786 117),Z3786⟩⟩,⟨⟨⟨(R u78 Z274 78),(R (R Z5322 u27 27) u91 91),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1165 87),Z6326,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u60 (R u42 Z2254 42) 60),(R Z7787 u46 46),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩,⟨⟨(R u4 Z563 4),(R (R (R (R Z5475 u27 27) u43 43) u91 91) u107 107),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1469 u30 30),Z6646,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2490,Z3380⟩,⟨⟨(R u79 Z741 79),Z5703,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1803,Z7191,Z1803,Z1803⟩,Z2696,Z3621⟩,⟨⟨(R u4 Z978 4),Z6010,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1977,Z7576,Z1977,Z1977⟩,(R u117 Z2844 117),Z3854⟩⟩,⟨⟨⟨(R u4 Z346 4),Z5367,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u87 Z1209 87),(R Z6398 u64 64),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2325,(R Z7841 u64 64),Z2325,Z2325⟩,(R (R (R Z3183 u30 30) u46 46) u58 58)⟩,⟨⟨Z619,(R (R Z5502 u27 27) u91 91),Z619,Z619⟩,⟨(R u78 Z1545 78),(R (R Z6700 u46 46) u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,(R u57 (R u53 Z2512 53) 57),Z3430⟩,⟨⟨Z758,(R (R Z5790 u43 43) u107 107),Z758,Z758⟩,⟨(R u68 Z1848 68),Z7412,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2735 53),Z3684⟩,⟨⟨(R u68 Z1015 68),Z6082,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2024,(R Z7659 u64 64),Z2024,Z2024⟩,Z2895,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23793 ok23793)
