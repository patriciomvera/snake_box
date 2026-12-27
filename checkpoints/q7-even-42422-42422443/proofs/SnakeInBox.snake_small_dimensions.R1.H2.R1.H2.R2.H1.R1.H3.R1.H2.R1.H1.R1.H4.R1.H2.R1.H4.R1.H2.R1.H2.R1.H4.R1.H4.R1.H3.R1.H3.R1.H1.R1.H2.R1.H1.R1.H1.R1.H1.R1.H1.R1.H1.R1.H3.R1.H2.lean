import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s31077 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3539315) (lf 101166076067876) (lf 548875)) (node (lf 11879653541) (lf 837765192095219756) (lf 11879653541) (lf 11879653541)) (node (lf 62127843434573) (lf 139654620758136) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114734831) (lf 990874390923231246) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624254603) (lf 11678031918) (lf 14899675192) (lf 13624254603)) (node (lf 12550824083) (lf 8855274920576303972398) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631495) (lf 122055723606036) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549861) (lf 7969669061156398088212) (lf 16980549861) (lf 16980549861))) (node (node (lf 172051) (lf 138547391594580) (lf 172051) (lf 172051)) (node (lf 12685090993) (lf 1144016568389894202) (lf 12685090993) (lf 12685090993)) (node (lf 193520556703776) (lf 16845865020) (lf 193520556703776) (lf 193520556703776)) (node (lf 14093884496544902529086) (lf 7969930269934786052116) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 34636831121431) (lf 1134993975837818910) (lf 34636831121431) (lf 34636831121431)) (node (lf 5302231115) (lf 9150621001731984375886) (lf 5302231115) (lf 5302231115)) (node (lf 136904835899561) (lf 792710503452639244) (lf 136904835899561) (lf 136904835899561)) (node (lf 3342661) (lf 103364428267546) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 127554355527716) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 1080966172666970156) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085556937) (lf 9372081021903331885156) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 972855590743441422) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 112159850864772) (lf 102263641767994) (lf 127555966140476) (lf 112159850864772)) (node (lf 1396180759832100902) (lf 1080959575597416494) (lf 1396180759832100902) (lf 1396180759832100902)) (node (lf 48934106603545) (lf 124804905025562) (lf 48934106603545) (lf 48934106603545)) (node (lf 17114783975) (lf 846758097832902676) (lf 17114783975) (lf 17114783975))) (node (node (lf 963857191877664902) (lf 15301927012) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 97926090784102505085681668) (lf 9371972912422530613306) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 124809469689944) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 738672804677025814) (lf 3260681) (lf 3260681))) (node (node (lf 122056462221454) (lf 102265185058846) (lf 122056462221454) (lf 122056462221454)) (node (lf 114912724082829) (lf 1035953265466703956) (lf 114912724082829) (lf 114912724082829)) (node (lf 811051) (lf 7674593209172499939340) (lf 811051) (lf 811051)) (node (lf 3424597) (lf 846766893925957664) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1630343) (lf 10604306462) (lf 11140579366) (lf 1630343)) (node (lf 34637904994319) (lf 131948912214060) (lf 34637904994319) (lf 34637904994319)) (node (lf 5704933395) (lf 1022420478901846028) (lf 5704933395) (lf 5704933395)) (node (lf 974931) (lf 91268994875406) (lf 974931) (lf 974931))) (node (node (lf 7600842271574581174406) (lf 13690830853) (lf 15570108478) (lf 7600842271574581174406)) (node (lf 11585104750433446215706) (lf 8412724199592309817390) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1117015867454570648) (lf 2056224) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 1121531563521933528) (lf 747678906165018644) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12416393365) (lf 1117015861816655968) (lf 12416393365) (lf 12416393365)) (node (lf 118211393151171) (lf 123158993305676) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563297027211302) (lf 7969633027961332547596) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244321) (lf 101165136543766) (lf 3244321) (lf 3244321))) (node (node (lf 6778298403) (lf 10603888670) (lf 6778298403) (lf 6778298403)) (node (lf 8707854109071898132620) (lf 138552827412566) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1663147) (lf 882782497342472204) (lf 1663147) (lf 1663147)) (node (lf 3514795) (lf 122058407641120) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1187973) (lf 1105964) (lf 114361021104176) (lf 1187973)) (node (lf 1071953480082866318) (lf 1026943867054456876) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 48934106587159) (lf 675621314609987604) (lf 48934106587159) (lf 48934106587159)) (node (lf 1859763) (lf 9529966606) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 1135020364721520718) (lf 14765654096) (lf 11879456909)) (node (lf 499757) (lf 8855355991966666555450) (lf 499757) (lf 499757)) (node (lf 140202833862815) (lf 16845684774) (lf 140202833862815) (lf 140202833862815)) (node (lf 1711436586065756220) (lf 990895282047123476) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 1812111373) (lf 1144040758250029158) (lf 1812111373) (lf 1812111373)) (node (lf 7047028805) (lf 117661569302606) (lf 7047028805) (lf 7047028805)) (node (lf 66527500754985) (lf 675616912067182604) (lf 66527500754985) (lf 66527500754985)) (node (lf 3473717) (lf 846761396367786010) (lf 3473717) (lf 3473717))) (node (node (lf 1035923583015338118) (lf 8412724190796216795166) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131406606508239) (lf 136354475212896) (lf 131406606508239) (lf 131406606508239)) (node (lf 16980484325) (lf 127552744914956) (lf 16980484325) (lf 16980484325)) (node (lf 3391851) (lf 14899970080) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 103365099356196) (lf 1335429)) (node (lf 15637815465) (lf 11677319212) (lf 15637815465) (lf 15637815465)) (node (lf 101553310987325458780586000) (lf 9371972933313251541088) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16040911055) (lf 693632412101591054) (lf 16040911055) (lf 16040911055))) (node (node (lf 11476885643) (lf 1035923580733145134) (lf 122058407657532) (lf 11476885643)) (node (lf 3825508373) (lf 112161863598126) (lf 3825508373) (lf 3825508373)) (node (lf 122609976533143) (lf 15234924564) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147495) (lf 693635708623208468) (lf 8121147495) (lf 8121147495))) (node (node (lf 83572884127876) (lf 14362001413) (lf 83572884127876) (lf 83572884127876)) (node (lf 1540272) (lf 123157785346106) (lf 1540272) (lf 1540272)) (node (lf 123709890961617) (lf 1859646) (lf 123709890961617) (lf 123709890961617)) (node (lf 140204511707358) (lf 118757188632596) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 34636696870927) (lf 783713202218582046) (lf 34636696870927) (lf 34636696870927)) (node (lf 13758980235) (lf 1144031961552699476) (lf 13758980235) (lf 13758980235)) (node (lf 9150666052579048063144) (lf 936825693675978764) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3440973) (lf 120956614328346) (lf 3440973) (lf 3440973)))) (node (node (node (lf 565253) (lf 3441023) (lf 828753595062485030) (lf 565253)) (node (lf 33538124849165) (lf 13690830892) (lf 33538124849165) (lf 33538124849165)) (node (lf 132505178579089) (lf 9372063008604333998182) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856689) (lf 9529720846) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 81605370651179753903570950) (lf 12483354682) (lf 13153894462) (lf 81605370651179753903570950)) (node (lf 1515577) (lf 117659421818926) (lf 1515577) (lf 1515577)) (node (lf 103971162662587912732344344) (lf 1022431474957811738) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 66527500640313) (lf 972858889278324756) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214797335) (lf 16107217008) (lf 2214797335) (lf 2214797335)) (node (lf 125907840344261) (lf 9372062984415078187066) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076771388835266596) (lf 15235481688) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244303) (lf 82467533094934) (lf 3244303) (lf 3244303))) (node (node (lf 6509830175) (lf 9297996769550045495326) (lf 6509830175) (lf 6509830175)) (node (lf 121510062301381) (lf 1080990361923141716) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941731) (lf 7674638245168773726220) (lf 1941731) (lf 1941731)) (node (lf 3408215) (lf 120957419438112) (lf 3408215) (lf 3408215)))) (node (node (node (lf 598023) (lf 1134993976442454046) (lf 118758396592166) (lf 598023)) (node (lf 91277957943850287122169870) (lf 1035945568885194796) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 48933972369477) (lf 1022435872064864268) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056437) (lf 96766553096206) (lf 2056437) (lf 2056437))) (node (node (lf 2214731791) (lf 1080976069681348684) (lf 8560226106682844512324) (lf 2214731791)) (node (lf 1126003273486450858) (lf 9150611976940543574062) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103322218701) (lf 124805576114212) (lf 139103322218701) (lf 139103322218701)) (node (lf 1121531562716496056) (lf 91269397528596) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1269787) (lf 1080989263820882020) (lf 1269787) (lf 1269787)) (node (lf 7896134315035445444742) (lf 136353133035596) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143297191) (lf 666609712812425228) (lf 131407143297191) (lf 131407143297191)) (node (lf 3440941) (lf 936831191234363414) (lf 3440941) (lf 3440941))) (node (node (lf 1026913085091496068) (lf 1144001175227105310) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535523106831) (lf 8855464093750886432854) (lf 44535523106831) (lf 44535523106831)) (node (lf 8389533805) (lf 9395748876) (lf 8389533805) (lf 8389533805)) (node (lf 3457381) (lf 14764458016) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1253521) (lf 131950321729580) (lf 846777889176649784) (lf 1253521)) (node (lf 26941189365777) (lf 1144037459110920236) (lf 26941189365777) (lf 26941189365777)) (node (lf 12618104419557713788950) (lf 1022408384810631188) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389599349) (lf 7969885230639977381902) (lf 8389599349) (lf 8389599349))) (node (node (lf 1543675923) (lf 688133) (lf 1818844) (lf 1543675923)) (node (lf 16980091067) (lf 7896134307331279798330) (lf 16980091067) (lf 16980091067)) (node (lf 140202699514015) (lf 16845766704) (lf 140202699514015) (lf 140202699514015)) (node (lf 139104664395965) (lf 891794094777942036) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 4093911061) (lf 1135043454465704056) (lf 4093911061) (lf 4093911061)) (node (lf 13490512069) (lf 9150548944137946316878) (lf 13490512069) (lf 13490512069)) (node (lf 108807751456828358694338600) (lf 999881590043754508) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3424567) (lf 972862187813208090) (lf 3424567) (lf 3424567))) (node (node (lf 3825541159) (lf 8486529181489698734110) (lf 3825541159) (lf 3825541159)) (node (lf 113813078204559) (lf 131956697071716) (lf 113813078204559) (lf 113813078204559)) (node (lf 1957999) (lf 7674512145478718750734) (lf 1957999) (lf 1957999)) (node (lf 3375473) (lf 6936723459416915230756) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1044925280483262500) (lf 1335431)) (node (lf 3959791659) (lf 1144009971319816236) (lf 3959791659) (lf 3959791659)) (node (lf 123709085573325) (lf 9372081019704308629600) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040714415) (lf 999883789201260558) (lf 16040714415) (lf 16040714415))) (node (node (lf 5167489035) (lf 1116988374025961518) (lf 990900782289698876) (lf 5167489035)) (node (lf 1387172460931514388) (lf 8486430111093989425198) (lf 1387172460931514388) (lf 1387172460931514388)) (node (lf 8191327264458147414166) (lf 1022425977131155478) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 693635710636474388) (lf 8523800663) (lf 8523800663))) (node (node (lf 5838725143) (lf 1080981565829988357) (lf 5838725143) (lf 5838725143)) (node (lf 5570601027) (lf 136351925076026) (lf 5570601027) (lf 5570601027)) (node (lf 123709958062288) (lf 15235334214) (lf 123709958062288) (lf 123709958062288)) (node (lf 3449251) (lf 14899380244) (lf 3449251) (lf 3449251))) (node (node (lf 87421577519247) (lf 8412499010814847860766) (lf 87421577519247) (lf 87421577519247)) (node (lf 42336231399437) (lf 16107044948) (lf 42336231399437) (lf 42336231399437)) (node (lf 9150666052578913616040) (lf 9395503116) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3457359) (lf 990899680496353306) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1613957) (lf 139647037456389) (lf 7231970444888118886438) (lf 1613957)) (node (lf 90673421238059478307651596) (lf 1144026463994478636) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8265082710607389065360) (lf 1022395190134030348) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367919587504) (lf 8560027918612425900046) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 113810124972175) (lf 1080966174076698682) (lf 120960775290942) (lf 113810124972175)) (node (lf 16711622825) (lf 9371909855430677545006) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930391) (lf 138003608715290) (lf 136904298930391) (lf 136904298930391)) (node (lf 113643491687329514818043960) (lf 6125057704176870785044) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 3825410069) (lf 16643981319) (lf 3825410069) (lf 3825410069)) (node (lf 1026932878448541828) (lf 8412643151291691417676) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229092) (lf 2056412) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3227927) (lf 1044917583901622294) (lf 3227927) (lf 3227927))) (node (node (lf 11208532131) (lf 9371864810638310735902) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323533) (lf 1144046255204073556) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958115) (lf 7231952416195958210572) (lf 1958115) (lf 1958115)) (node (lf 3178841) (lf 120958090608672) (lf 3178841) (lf 3178841)))) (node (node (node (lf 598021) (lf 95666437472300) (lf 7231952435987167510576) (lf 598021)) (node (lf 97318524477583) (lf 1144031961552699436) (lf 97318524477583) (lf 97318524477583)) (node (lf 12544308436063486623812) (lf 9396051980) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056439) (lf 846754799432466446) (lf 2056439) (lf 2056439))) (node (node (lf 3288473613) (lf 113255335444485) (lf 127556503011396) (lf 3288473613)) (node (lf 1126002723126591642) (lf 9372026949020989390894) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 138553499295948) (lf 16845668388) (lf 138553499295948) (lf 138553499295948)) (node (lf 1040507) (lf 96766955749396) (lf 1040507) (lf 1040507))) (node (node (lf 837756402512576650) (lf 1144039658134208517) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8486466157489704943750) (lf 9371954907919625748556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076843046387410583718) (lf 6936642381429482881036) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3408175) (lf 990910675344359446) (lf 3408175) (lf 3408175))) (node (node (lf 1368103) (lf 9150548917749667250206) (lf 1368103) (lf 1368103)) (node (lf 12322920481182758551566) (lf 9150621006130030886998) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7315693645) (lf 7969930265536739541004) (lf 7315693645) (lf 7315693645)) (node (lf 3424615) (lf 891820483057057824) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1646745) (lf 139646903238700) (lf 882806686598283320) (lf 1646745)) (node (lf 11216124826914660876304) (lf 1144046255204073516) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 119311441748167) (lf 1022418280415428628) (lf 119311441748167) (lf 119311441748167)) (node (lf 8389566565) (lf 118756785979406) (lf 8389566565) (lf 8389566565))) (node (node (lf 12013707411) (lf 125351037140997) (lf 12013707411) (lf 12013707411)) (node (lf 8523341883) (lf 9298086856935755857978) (lf 8523341883) (lf 8523341883)) (node (lf 1144037465621381278) (lf 1022435875017654328) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 1139548161054572732) (lf 1044916484390240276) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1279055281669750796) (lf 783713199668428830) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 14027399365) (lf 126457662455886) (lf 14027399365) (lf 14027399365)) (node (lf 136905372803303) (lf 6789095450437302304780) (lf 136905372803303) (lf 136905372803303)) (node (lf 3391803) (lf 6936714446720102334490) (lf 3391803) (lf 3391803))) (node (node (lf 7046766629) (lf 8855473070163815612446) (lf 7046766629) (lf 7046766629)) (node (lf 8781650092566125297862) (lf 131956831289446) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584210991) (lf 8559955861018387841038) (lf 7584210991) (lf 7584210991)) (node (lf 3482023) (lf 91270471270436) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597579) (lf 3416479) (lf 114360215797796) (lf 1597579)) (node (lf 11745452171) (lf 963872580610506796) (lf 11745452171) (lf 11745452171)) (node (lf 132505178595529) (lf 9298240002412830916708) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992464) (lf 846754799298019342) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 112709673787531) (lf 1144009971790233646) (lf 118759872987196) (lf 112709673787531)) (node (lf 4228325415) (lf 963865983540953134) (lf 4228325415) (lf 4228325415)) (node (lf 9076798001593970114710) (lf 16845553686) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974935) (lf 990876590349172756) (lf 974935) (lf 974935))) (node (node (lf 118208171532435) (lf 1144031962157006934) (lf 118208171532435) (lf 118208171532435)) (node (lf 13624729795) (lf 8855446063959214129210) (lf 13624729795) (lf 13624729795)) (node (lf 1876195) (lf 15235416144) (lf 1876195) (lf 1876195)) (node (lf 3383707) (lf 7969687076654419230742) (lf 3383707) (lf 3383707))) (node (node (lf 87421510402190) (lf 9371729702649489375262) (lf 87421510402190) (lf 87421510402190)) (node (lf 100344827885064449117683724) (lf 1026943867054456916) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 892971) (lf 738667308863750156) (lf 892971) (lf 892971)) (node (lf 3293521) (lf 14765211674) (lf 3293521) (lf 3293521)))) (node (node (node (lf 581639) (lf 918821194328277022) (lf 936839987327385638) (lf 581639)) (node (lf 26941189349415) (lf 117653516222508) (lf 26941189349415) (lf 26941189349415)) (node (lf 8855446076609772716176) (lf 124803965255692) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085497268139327664) (lf 7305658328797149446158) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 113811198828687) (lf 927853682350473292) (lf 14899970110) (lf 113811198828687)) (node (lf 34638710399003) (lf 131953073193006) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930377) (lf 15234220064) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905641238745) (lf 990882087907393556) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 5973155865) (lf 17046683653) (lf 5973155865) (lf 5973155865)) (node (lf 98530627489893313900199942) (lf 9371873843126332932172) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892455) (lf 16846225512) (lf 1892455) (lf 1892455)) (node (lf 3440925) (lf 7674593214670058078230) (lf 3440925) (lf 3440925))) (node (node (lf 12013854883) (lf 8855364983772758523934) (lf 12013854883) (lf 12013854883)) (node (lf 130306960629901) (lf 125358687682646) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859787) (lf 846753699920838668) (lf 1859787) (lf 1859787)) (node (lf 3375457) (lf 120958627545120) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1187975) (lf 112155286667271) (lf 11811668016) (lf 1187975)) (node (lf 131403384938639) (lf 16107044908) (lf 131403384938639) (lf 131403384938639)) (node (lf 12544308434414017740820) (lf 936826794463068174) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056419) (lf 972855590743687182) (lf 2056419) (lf 2056419))) (node (node (lf 5436219409) (lf 13825515598) (lf 14765572166) (lf 5436219409)) (node (lf 8389107771) (lf 918836584202731578) (lf 8389107771) (lf 8389107771)) (node (lf 140202833862871) (lf 138003608813606) (lf 140202833862871) (lf 140202833862871)) (node (lf 2056379) (lf 7969822183543728963604) (lf 2056379) (lf 2056379))) (node (node (lf 102264984453258) (lf 1117019160351539302) (lf 102264984453258) (lf 102264984453258)) (node (lf 5973286983) (lf 963883575726997582) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755045) (lf 7969660049559096819724) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309873) (lf 14899396630) (lf 3309873) (lf 3309873))) (node (node (lf 783718705347707014) (lf 131951999451166) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912858300559) (lf 9372081014206750490710) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315497005) (lf 122060555780108) (lf 7315497005) (lf 7315497005)) (node (lf 3228009) (lf 972891874627551264) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1812062219) (lf 95663149137925) (lf 12348538936) (lf 1812062219)) (node (lf 16174686377) (lf 7896044228741662457902) (lf 16174686377) (lf 16174686377)) (node (lf 122610110881943) (lf 1022431474555158548) (lf 122610110881943) (lf 122610110881943)) (node (lf 958565) (lf 14899331086) (lf 958565) (lf 958565))) (node (node (lf 14161207443) (lf 131950321729620) (lf 14161207443) (lf 14161207443)) (node (lf 4228243487) (lf 1026922976333430842) (lf 4228243487) (lf 4228243487)) (node (lf 53332287299617) (lf 15235219512) (lf 53332287299617) (lf 53332287299617)) (node (lf 1720444884832141422) (lf 990899680093700116) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 18144022454295) (lf 10603560990) (lf 18144022454295) (lf 18144022454295)) (node (lf 15638077641) (lf 139651802185806) (lf 15638077641) (lf 15638077641)) (node (lf 136904835915945) (lf 7969687071156861091852) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522875) (lf 96767358402586) (lf 3522875) (lf 3522875))) (node (node (lf 11342766245) (lf 9372026940224896368670) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092566125265038) (lf 136355548954736) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735119) (lf 6936651389728249266190) (lf 8523735119) (lf 8523735119)) (node (lf 3391859) (lf 96768029491236) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 846766894060372004) (lf 77978150488493595035746308)) (node (lf 12416524453) (lf 918829986595848236) (lf 12416524453) (lf 12416524453)) (node (lf 62128917192783) (lf 139654889193596) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 999881590177972238) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403045515) (lf 1008901983103090734) (lf 936852081955291196) (lf 10403045515)) (node (lf 102266595197074) (lf 9150422825756193669166) (lf 102266595197074) (lf 102266595197074)) (node (lf 122609976631447) (lf 124809469132820) (lf 122609976631447) (lf 122609976631447)) (node (lf 138555110105316) (lf 990874391325884436) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 5704425491) (lf 138547525812308) (lf 5704425491) (lf 5704425491)) (node (lf 12617973936) (lf 117660227125306) (lf 12617973936) (lf 12617973936)) (node (lf 123710025212121) (lf 124808529051710) (lf 123710025212121) (lf 123710025212121)) (node (lf 1148555360443678942) (lf 990906277163565076) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 34636831121423) (lf 1144001175226777630) (lf 34636831121423) (lf 34636831121423)) (node (lf 5302214667) (lf 9371981930616901648462) (lf 5302214667) (lf 5302214667)) (node (lf 136905372803273) (lf 828739301008474124) (lf 136905372803273) (lf 136905372803273)) (node (lf 3260743) (lf 882790193923866650) (lf 3260743) (lf 3260743)))) (node (node (node (lf 106501) (lf 3359103) (lf 792724798043455526) (lf 106501)) (node (lf 33538393350181) (lf 1135009369000722476) (lf 33538393350181) (lf 33538393350181)) (node (lf 132505178579145) (lf 9298240003512342544486) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 120955808776206) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1171471) (lf 963872583764852794) (lf 972885277557686334) (lf 1171471)) (node (lf 1396180759832100886) (lf 1116988373153251374) (lf 1396180759832100886) (lf 1396180759832100886)) (node (lf 66526963769431) (lf 137999044558874) (lf 66526963769431) (lf 66526963769431)) (node (lf 17114783959) (lf 81368021467156) (lf 17114783959) (lf 17114783959))) (node (node (lf 963857191810515078) (lf 15435874309) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97926681079912863791333380) (lf 9298239979323086733370) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731139018789) (lf 122060287205464) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293449) (lf 792716001010778134) (lf 3293449) (lf 3293449))) (node (node (lf 999886538786652302) (lf 8264979101420431556638) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 121509793849541) (lf 1080989262411497556) (lf 121509793849541) (lf 121509793849541)) (node (lf 614443) (lf 990883186882166796) (lf 614443) (lf 614443)) (node (lf 3473749) (lf 90164114522144) (lf 3473749) (lf 3473749)))) (node (node (node (lf 139271) (lf 1026907583170199557) (lf 7969885243834116915238) (lf 139271)) (node (lf 34637770743823) (lf 136347495596076) (lf 34637770743823) (lf 34637770743823)) (node (lf 14430134467) (lf 124803965501452) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 7674638246268285353998) (lf 811091) (lf 811091))) (node (node (lf 7600842271574514024582) (lf 13691297868) (lf 7674737355146901635140) (lf 7600842271574514024582)) (node (lf 11585104751532957843482) (lf 8486511175887282241582) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1117012018962432152) (lf 1022408385884373028) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121531563521933496) (lf 7231871355800711905300) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14563877013) (lf 1117015860944044039) (lf 14563877013) (lf 14563877013)) (node (lf 127007486173379) (lf 125358016593996) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407277777095) (lf 990869992742436876) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277089) (lf 846759197478977558) (lf 3277089) (lf 3277089))) (node (node (lf 3020234789) (lf 1008893184392724510) (lf 3020234789) (lf 3020234789)) (node (lf 8707854107422429315212) (lf 139652339056726) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224444023323630321834) (lf 120955674804236) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375461) (lf 12616957984) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1253509) (lf 125353251864620) (lf 118759067680816) (lf 1253509)) (node (lf 1071953480082833550) (lf 1035951066443415596) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 48934106488855) (lf 1022401787740766228) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 7305793436785970806798) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 1144027563506122757) (lf 14899871824) (lf 14026940557)) (node (lf 8389107757) (lf 9150503897146556252218) (lf 8389107757) (lf 8389107757)) (node (lf 140202699579599) (lf 936845486160740400) (lf 140202699579599) (lf 140202699579599)) (node (lf 1711436586065690684) (lf 999902481301864468) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 4093861909) (lf 1135039056419192944) (lf 4093861909) (lf 4093861909)) (node (lf 5973352521) (lf 8412679181188222074958) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642341) (lf 675616914080448524) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506485) (lf 84666556350490) (lf 3506485) (lf 3506485))) (node (node (lf 1384489) (lf 8855446048566051340318) (lf 1384489) (lf 1384489)) (node (lf 122609573945487) (lf 138553498501216) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906676941) (lf 5682263785514463297550) (lf 15906676941) (lf 15906676941)) (node (lf 3457387) (lf 1802272) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1597573) (lf 3449251) (lf 882795691482005540) (lf 1597573)) (node (lf 15637881001) (lf 1008901980485435436) (lf 15637881001) (lf 15637881001)) (node (lf 101553901283135817486237712) (lf 8855473106447699329120) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911023) (lf 7231817309306648477710) (lf 16040911023) (lf 16040911023))) (node (node (lf 13624369291) (lf 1035923578652311559) (lf 1044938474622795836) (lf 13624369291)) (node (lf 4093943829) (lf 9371864819434403758126) (lf 4093943829) (lf 4093943829)) (node (lf 135804653068439) (lf 16845537300) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147479) (lf 6125012668180596998164) (lf 8121147479) (lf 8121147479))) (node (node (lf 10000416900) (lf 14362386518) (lf 10000416900) (lf 10000416900)) (node (lf 1507504) (lf 125356808634426) (lf 1507504) (lf 1507504)) (node (lf 1013431976714764496) (lf 15235317828) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 1148555360443678942) (lf 122060555845652) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 34636696838159) (lf 7895990176750040891422) (lf 34636696838159) (lf 34636696838159)) (node (lf 13893198019) (lf 15033172052) (lf 13893198019) (lf 13893198019)) (node (lf 8855486620552901755048) (lf 972854491231813644) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3457357) (lf 122056125956122) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1155205) (lf 3473791) (lf 7674674288259443916838) (lf 1155205)) (node (lf 90671650296583557193433100) (lf 1008918473160097836) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 132506252353737) (lf 9372081023002843512934) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057660081) (lf 738668408375377934) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 81605370723245044590043142) (lf 1026922978548154426) (lf 13288128574) (lf 81605370723245044590043142)) (node (lf 466985) (lf 8486466139891008454702) (lf 466985) (lf 466985)) (node (lf 103972048137830297584074776) (lf 972862188551864346) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466164312) (lf 120956211429396) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 3825410071) (lf 16107044871) (lf 3825410071) (lf 3825410071)) (node (lf 918844288368394372) (lf 9372080998813587701818) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130307766132933) (lf 16846094424) (lf 130307766132933) (lf 130307766132933)) (node (lf 3260687) (lf 972859988789952534) (lf 3260687) (lf 3260687))) (node (node (lf 6509830169) (lf 9371783745845017919518) (lf 6509830169) (lf 6509830169)) (node (lf 114912724033677) (lf 1117019159478976596) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056429) (lf 990888684440387596) (lf 2056429) (lf 2056429)) (node (lf 3424599) (lf 11140382752) (lf 3424599) (lf 3424599)))) (node (node (node (lf 139269) (lf 1134993976576671774) (lf 14765309990) (lf 139269)) (node (lf 91277957943849737030778894) (lf 1080981565829988396) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 48933972369429) (lf 124809334849548) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007267) (lf 7305739393590442262542) (lf 2007267) (lf 2007267))) (node (node (lf 3288473615) (lf 1135019265209892940) (lf 8560262135479863541828) (lf 3288473615)) (node (lf 1126003273486450842) (lf 9371972905825460846638) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 138553499295948) (lf 936838889090973732) (lf 138553499295948) (lf 138553499295948)) (node (lf 1121530463204868280) (lf 6936768486617095995412) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 3959676955) (lf 1117018060839911524) (lf 3959676955) (lf 3959676955)) (node (lf 8486430125394151096454) (lf 138552156323916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 6051198665889813790732) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457325) (lf 10066837526) (lf 3457325) (lf 3457325))) (node (node (lf 1026913085091496068) (lf 117658348077086) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 43435743043599) (lf 9150611998930776129622) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194637) (lf 990899679556829196) (lf 7584194637) (lf 7584194637)) (node (lf 3539301) (lf 14898675744) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1384593) (lf 136348368306220) (lf 7231970454783723536440) (lf 1384593)) (node (lf 62125695688749) (lf 1080990361923141676) (lf 62125695688749) (lf 62125695688749)) (node (lf 12618104419557713690646) (lf 747678910258659348) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8121131109) (lf 8560181040999756775438) (lf 8121131109) (lf 8121131109))) (node (node (lf 1812127763) (lf 1089620) (lf 15571058792) (lf 1812127763)) (node (lf 16912982202) (lf 113262180548666) (lf 16912982202) (lf 16912982202)) (node (lf 1144037465621446862) (lf 101161714040888) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 139104127525053) (lf 972858889278570516) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4093911053) (lf 1144050653720461432) (lf 4093911053) (lf 4093911053)) (node (lf 14027399367) (lf 9298122896727891165262) (lf 14027399367) (lf 14027399367)) (node (lf 108807751488355205353373736) (lf 82472767504396) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3473719) (lf 120956614082586) (lf 3473719) (lf 3473719))) (node (node (lf 7046766631) (lf 8855464062964560855070) (lf 7046766631) (lf 7046766631)) (node (lf 122609439694991) (lf 136354743648356) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584211047) (lf 7969660050658608447502) (lf 7584211047) (lf 7584211047)) (node (lf 3408241) (lf 747687702258040868) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 11006361636) (lf 1597575)) (node (lf 3959808043) (lf 918836583665713196) (lf 3959808043) (lf 3959808043)) (node (lf 132505178595533) (lf 9150621013826612281444) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762097385646) (lf 84671925010446) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 3020038157) (lf 1135002772535476270) (lf 990906279847919676) (lf 3020038157)) (node (lf 1387172460662915092) (lf 8855364992568851546158) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 9076798002144061571222) (lf 124809469149206) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1040503) (lf 7231817312605183361044) (lf 1040503) (lf 1040503))) (node (node (lf 84023517438318590189256710) (lf 1080981567239487574) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 13356277955) (lf 138550948364346) (lf 13356277955) (lf 13356277955)) (node (lf 123709823844560) (lf 16845946950) (lf 123709823844560) (lf 123709823844560)) (node (lf 3482023) (lf 127553281785876) (lf 3482023) (lf 3482023))) (node (node (lf 122606218076311) (lf 8855220868584682405918) (lf 122606218076311) (lf 122606218076311)) (node (lf 44535388872717) (lf 16643981396) (lf 44535388872717) (lf 44535388872717)) (node (lf 909421) (lf 6125057699778824273932) (lf 909421) (lf 909421)) (node (lf 3178833) (lf 114359544709146) (lf 3178833) (lf 3178833)))) (node (node (node (lf 122887) (lf 86870478651422) (lf 990895283255083046) (lf 122887)) (node (lf 90673421238057828838834188) (lf 963883575726948396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8855378520966094717072) (lf 1022398488668962828) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8892402629997261095088) (lf 90169483231246) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 113811198713999) (lf 1135009369605242938) (lf 122060286918718) (lf 113811198713999)) (node (lf 16711622809) (lf 123156980039726) (lf 16711622809) (lf 16711622809)) (node (lf 123709622509721) (lf 1044959918455324698) (lf 123709622509721) (lf 123709622509721)) (node (lf 136905775456473) (lf 6936714443421567451156) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5972893717) (lf 16912449541) (lf 5972893717) (lf 5972893717)) (node (lf 1026932878649892996) (lf 8486430127586663841868) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8707908163813707907236) (lf 1859806) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277079) (lf 10066591766) (lf 3277079) (lf 3277079))) (node (node (lf 11476967587) (lf 113260301500446) (lf 11476967587) (lf 11476967587)) (node (lf 130306960629957) (lf 1144050653250650196) (lf 130306960629957) (lf 130306960629957)) (node (lf 2056431) (lf 7674674273965792755724) (lf 2056431) (lf 2056431)) (node (lf 3227993) (lf 11811553312) (lf 3227993) (lf 3227993)))) (node (node (node (lf 598033) (lf 102263507337260) (lf 101166881374256) (lf 598033)) (node (lf 131403519221927) (lf 15033172012) (lf 131403519221927) (lf 131403519221927)) (node (lf 12544182333624451366932) (lf 15234859020) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2023651) (lf 990895281644470286) (lf 2023651) (lf 2023651))) (node (node (lf 5435957261) (lf 113258623828046) (lf 8560226107782356140102) (lf 5435957261)) (node (lf 1548349) (lf 9372062977818008420398) (lf 1548349) (lf 1548349)) (node (lf 16913244364) (lf 1022425978204897318) (lf 16913244364) (lf 16913244364)) (node (lf 1007675) (lf 6936804515414115024916) (lf 1007675) (lf 1007675))) (node (node (lf 86871821664394) (lf 1144039658604183652) (lf 86871821664394) (lf 86871821664394)) (node (lf 1646665) (lf 9371972922318135263308) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 666609714825691148) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457327) (lf 118757322850326) (lf 3457327) (lf 3457327))) (node (node (lf 6912598055) (lf 123155906297886) (lf 6912598055) (lf 6912598055)) (node (lf 12322920481182758518798) (lf 9372026971011221946454) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7315693613) (lf 990906276626694156) (lf 7315693613) (lf 7315693613)) (node (lf 3457383) (lf 936856480001851424) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1646761) (lf 139646432804871) (lf 936849882932035640) (lf 1646761)) (node (lf 11879702697) (lf 1144052852273938476) (lf 11879702697) (lf 11879702697)) (node (lf 119311441748119) (lf 1022420479438716948) (lf 119311441748119) (lf 119311441748119)) (node (lf 8389566549) (lf 122060555796494) (lf 8389566549) (lf 8389566549))) (node (node (lf 14161191059) (lf 125353251864660) (lf 14161191059) (lf 14161191059)) (node (lf 34638576082975) (lf 963872580610719802) (lf 34638576082975) (lf 34638576082975)) (node (lf 9371954918370892693662) (lf 138003608961080) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 1139548160517701820) (lf 9932619796) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1279055281267048460) (lf 837756396002181150) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 14564270277) (lf 131955220676686) (lf 14564270277) (lf 14564270277)) (node (lf 132506789404873) (lf 6936669403027247153164) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440955) (lf 90170288537626) (lf 3440955) (lf 3440955))) (node (node (lf 3825606697) (lf 9150620975343705309214) (lf 3825606697) (lf 3825606697)) (node (lf 8191291231262545068174) (lf 136354877866086) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523735143) (lf 81373390077966) (lf 8523735143) (lf 8523735143)) (node (lf 3506545) (lf 6789194542823244169252) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 118758262374436) (lf 1335443)) (node (lf 12550758563) (lf 12482723884) (lf 12550758563) (lf 12550758563)) (node (lf 132506252353743) (lf 9372026978707803340900) (lf 132506252353743) (lf 132506252353743)) (node (lf 13577312605488510992432) (lf 78069486583822) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 79174300680324) (lf 1144009971924451374) (lf 122060556173372) (lf 79174300680324)) (node (lf 4228325399) (lf 11677630510) (lf 4228325399) (lf 4228325399)) (node (lf 1777753) (lf 124804904779802) (lf 1777753) (lf 1777753)) (node (lf 17114800375) (lf 84672327663636) (lf 17114800375) (lf 17114800375))) (node (node (lf 711652314142883974) (lf 15033171973) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8338874188302428700867) (lf 9298167921729048674362) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892579) (lf 16846028880) (lf 1892579) (lf 1892579)) (node (lf 3178761) (lf 990876590483390486) (lf 3178761) (lf 3178761))) (node (node (lf 999886538786652302) (lf 7600896314765679738910) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12249124497688531386380) (lf 1035951066443415636) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909411) (lf 7674584201973245181964) (lf 909411) (lf 909411)) (node (lf 3342673) (lf 14899429402) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1171591) (lf 963857187447488517) (lf 972868784883220518) (lf 1171591)) (node (lf 26941189349391) (lf 688172) (lf 26941189349391) (lf 26941189349391)) (node (lf 1728595) (lf 1022407284762116108) (lf 1728595) (lf 1728595)) (node (lf 974965) (lf 7674593210272011567118) (lf 974965) (lf 974965))) (node (node (lf 6420178585566483398790) (lf 112155823800325) (lf 1802302) (lf 6420178585566483398790)) (node (lf 11585104751533025091626) (lf 136351119769646) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 136904298930329) (lf 15235514400) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641238713) (lf 90169885884436) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10268893333) (lf 17046741118) (lf 10268893333) (lf 10268893333)) (node (lf 98531217821732469624815622) (lf 13690896460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273252903) (lf 639588115048153100) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490077) (lf 91269531746326) (lf 3490077) (lf 3490077))) (node (node (lf 12013887651) (lf 9150512888952648220702) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898132676) (lf 126458199326806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859755) (lf 990895281510252556) (lf 1859755) (lf 1859755)) (node (lf 3408225) (lf 12348489760) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1253511) (lf 8926167084) (lf 7674728336952530599984) (lf 1253511)) (node (lf 792729753094504590) (lf 16643981356) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12544308436063486509076) (lf 1022431474152505358) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 2056403) (lf 120955809021966) (lf 2056403) (lf 2056403))) (node (node (lf 9731956877) (lf 13825531982) (lf 14899789894) (lf 9731956877)) (node (lf 4094124077) (lf 112162668904506) (lf 4094124077) (lf 4094124077)) (node (lf 123710025162911) (lf 1044959919260631078) (lf 123710025162911) (lf 123710025162911)) (node (lf 2072701) (lf 101165002326036) (lf 2072701) (lf 2072701))) (node (node (lf 2214813717) (lf 1135033558861054054) (lf 2214813717) (lf 2214813717)) (node (lf 7047028807) (lf 13825114190) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642343) (lf 990873291277369356) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375413) (lf 127553416003606) (lf 3375413) (lf 3375413))) (node (node (lf 8486285992611741450374) (lf 136350046027806) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 122609573945543) (lf 125359358771296) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175177957) (lf 1044956069225103372) (lf 16175177957) (lf 16175177957)) (node (lf 3260777) (lf 120960238354464) (lf 3260777) (lf 3260777)))) (node (node (node (lf 9597722763) (lf 963865983540641797) (lf 114361557975096) (lf 9597722763)) (node (lf 16174686353) (lf 102266258800686) (lf 16174686353) (lf 16174686353)) (node (lf 135804250415303) (lf 1022435872601735188) (lf 135804250415303) (lf 135804250415303)) (node (lf 958549) (lf 127552879132686) (lf 958549) (lf 958549))) (node (node (lf 12013756563) (lf 131950455947348) (lf 12013756563) (lf 12013756563)) (node (lf 8523341871) (lf 1080966172667183162) (lf 8523341871) (lf 8523341871)) (node (lf 193520556769360) (lf 16845832248) (lf 193520556769360) (lf 193520556769360)) (node (lf 14093884496544902529086) (lf 8560172037099036901396) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 18144022454287) (lf 1008893184392396830) (lf 18144022454287) (lf 18144022454287)) (node (lf 15638143177) (lf 8412724217184495861838) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803301) (lf 990876589812301836) (lf 136905372803301) (lf 136905372803301)) (node (lf 3350935) (lf 101165404979226) (lf 3350935) (lf 3350935))) (node (node (lf 11879653543) (lf 9298275992726942973982) (lf 11879653543) (lf 11879653543)) (node (lf 8781650092016033906830) (lf 138554572243056) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735087) (lf 675618013592076302) (lf 8523735087) (lf 8523735087)) (node (lf 3424627) (lf 6936804524210208047140) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 1138821) (lf 3375481) (lf 7231970443788607258660) (lf 1138821)) (node (lf 15637749925) (lf 95663149137964) (lf 15637749925) (lf 15637749925)) (node (lf 62128917192781) (lf 8486529217773582450784) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194287) (lf 82472901722126) (lf 16175194287) (lf 16175194287))) (node (node (lf 11476787339) (lf 1026916379263352837) (lf 972880879511126076) (lf 11476787339)) (node (lf 4094107685) (lf 9371783754641110941742) (lf 4094107685) (lf 4094107685)) (node (lf 118211661586583) (lf 1044959918052671508) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 999881590580625428) (lf 2023543) (lf 2023543))) (node (node (lf 696341) (lf 139646903238740) (lf 696341) (lf 696341)) (node (lf 12617973936) (lf 8855401027962940342330) (lf 12617973936) (lf 12617973936)) (node (lf 123710025212113) (lf 118753900298302) (lf 123710025212113) (lf 123710025212113)) (node (lf 140204511772910) (lf 114359142055956) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 17044242358287) (lf 6862972508620426952734) (lf 17044242358287) (lf 17044242358287)) (node (lf 13893214411) (lf 14362001492) (lf 13893214411) (lf 13893214411)) (node (lf 136905372803241) (lf 846753699786391564) (lf 136905372803241) (lf 136905372803241)) (node (lf 3342663) (lf 936833390257618970) (lf 3342663) (lf 3342663)))) (node (node (node (lf 172037) (lf 3383707) (lf 990888686185218086) (lf 172037)) (node (lf 26941055082509) (lf 1144016568389681196) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353741) (lf 9372026979807314968678) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191877809) (lf 122055320403982) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 43433863667727) (lf 12482723845) (lf 120959432949822) (lf 43433863667727)) (node (lf 1396180759429300246) (lf 1135002771931168814) (lf 1396180759429300246) (lf 1396180759429300246)) (node (lf 53332287348761) (lf 1022425977399590938) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781975) (lf 882786895388737556) (lf 16577781975) (lf 16577781975))) (node (node (lf 1253401) (lf 15436128358) (lf 1253401) (lf 1253401)) (node (lf 112713432342723) (lf 9372026955618059157562) (lf 112713432342723) (lf 112713432342723)) (node (lf 107598678076773038304280644) (lf 1044959922616074328) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326217) (lf 828744798566613014) (lf 3326217) (lf 3326217))) (node (node (lf 2214846489) (lf 8855274911780210950174) (lf 2214846489) (lf 2214846489)) (node (lf 112713566560397) (lf 1117018059967332436) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288176133264657432618) (lf 6789194529629104635916) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490133) (lf 11006148640) (lf 3490133) (lf 3490133)))) (node (node (node (lf 204807) (lf 1080950779503951877) (lf 108862791794726) (lf 204807)) (node (lf 34637770711055) (lf 139646433132588) (lf 34637770711055) (lf 34637770711055)) (node (lf 14430134419) (lf 1022425976460066828) (lf 14430134419) (lf 14430134419)) (node (lf 13651140118578578866258) (lf 990888684574605326) (lf 13651140118578578866258) (lf 13651140118578578866258))) (node (node (lf 1187857) (lf 1026932874152804428) (lf 990900782826569796) (lf 1187857)) (node (lf 103916399648923) (lf 8855446057362144362542) (lf 103916399648923) (lf 103916399648923)) (node (lf 9150593986187843141784) (lf 1022418281489170468) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121531563521802424) (lf 7305658332095684329492) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14564139161) (lf 1144037459580928096) (lf 14564139161) (lf 14564139161)) (node (lf 127008023044291) (lf 126457528238156) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777063) (lf 78074720927756) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375405) (lf 990895282181341206) (lf 3375405) (lf 3375405))) (node (node (lf 6778363941) (lf 1080950779504394270) (lf 6778363941) (lf 6778363941)) (node (lf 8707854109071898083468) (lf 8486511197877514797142) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941613) (lf 122055186432012) (lf 1941613) (lf 1941613)) (node (lf 3391845) (lf 107756703432736) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1384581) (lf 126452763508780) (lf 14765391920) (lf 1384581)) (node (lf 1071952929991475342) (lf 1080987063388209196) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 47834326425623) (lf 81370504495124) (lf 47834326425623) (lf 47834326425623)) (node (lf 9224480056518695862450) (lf 7674728318260832927758) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027202705) (lf 1144027564110495822) (lf 14765719640) (lf 14027202705)) (node (lf 1024061) (lf 9371864826031473524794) (lf 1024061) (lf 1024061)) (node (lf 122609976598687) (lf 936845487771353136) (lf 122609976598687) (lf 122609976598687)) (node (lf 14020088513050675347516) (lf 103364025614356) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4093861901) (lf 1144046255204073477) (lf 4093861901) (lf 4093861901)) (node (lf 7047094345) (lf 8486466157483194499150) (lf 7047094345) (lf 7047094345)) (node (lf 62129454227529) (lf 7969669056758351577100) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522869) (lf 882790193923620890) (lf 3522869) (lf 3522869))) (node (node (lf 2751782949) (lf 9298167906335885885470) (lf 2751782949) (lf 2751782949)) (node (lf 131405666967695) (lf 139653010145376) (lf 131405666967695) (lf 131405666967695)) (node (lf 16980484301) (lf 666610812324053006) (lf 16980484301) (lf 16980484301)) (node (lf 3506539) (lf 1818656) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1138823) (lf 3506553) (lf 936838887815757860) (lf 1138823)) (node (lf 1400875) (lf 1035923578652311596) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298454544) (lf 9298240000213807661152) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718415) (lf 7969687072256372719630) (lf 17114718415) (lf 17114718415))) (node (node (lf 7453250302387237781643) (lf 1080959575597105157) (lf 12616974396) (lf 7453250302387237781643)) (node (lf 7852040213) (lf 7896134300734210031662) (lf 7852040213) (lf 7852040213)) (node (lf 135804116066455) (lf 1022408384944848918) (lf 135804116066455) (lf 135804116066455)) (node (lf 991351) (lf 6789095454835348815892) (lf 991351) (lf 991351))) (node (node (lf 10201768068) (lf 1026938369496236037) (lf 10201768068) (lf 10201768068)) (node (lf 12617973936) (lf 126456320278586) (lf 12617973936) (lf 12617973936)) (node (lf 123709958095064) (lf 16845930564) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162371) (lf 1044956069761974292) (lf 3162371) (lf 3162371))) (node (node (lf 10551816850933027127310) (lf 95668115193886) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 13893197963) (lf 15301640276) (lf 13893197963) (lf 13893197963)) (node (lf 9150634525732254580904) (lf 120955674558476) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490125) (lf 1044919782925123610) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1220741) (lf 3539327) (lf 101166210285606) (lf 1220741)) (node (lf 90673421238059478307651620) (lf 1035940071326973996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353681) (lf 9298276037806919712880) (lf 132506252353681) (lf 132506252353681)) (node (lf 132506789224625) (lf 7305649321597894688782) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 96216999387275) (lf 1035930177802911802) (lf 120960238354494) (lf 96216999387275)) (node (lf 466969) (lf 8855401021365870575662) (lf 466969) (lf 466969)) (node (lf 103972048137830297449857048) (lf 1022435873004388378) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 13872496543863466164280) (lf 122055723057172) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5972893719) (lf 16643981317) (lf 5972893719) (lf 5972893719)) (node (lf 8412634141899923931268) (lf 7896134317226884448332) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134705543946405) (lf 1802339) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326223) (lf 120956345647126) (lf 3326223) (lf 3326223))) (node (node (lf 6509830161) (lf 112160789856286) (lf 6509830161) (lf 6509830161)) (node (lf 130306960662733) (lf 1144040757645852756) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941707) (lf 96766418878476) (lf 1941707) (lf 1941707)) (node (lf 3473751) (lf 96761184387104) (lf 3473751) (lf 3473751)))) (node (node (node (lf 204805) (lf 1144001175697211422) (lf 127554489745446) (lf 204805)) (node (lf 97318524510375) (lf 1117010363385823276) (lf 97318524510375) (lf 97318524510375)) (node (lf 46734814781461) (lf 124809469067276) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007251) (lf 8560117990604973473806) (lf 2007251) (lf 2007251))) (node (node (lf 5435957263) (lf 1144026463994478597) (lf 14765555780) (lf 5435957263)) (node (lf 1126003273486385306) (lf 8855473078959908634670) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 15034196172) (lf 1044959919126413348) (lf 15034196172) (lf 15034196172)) (node (lf 2056315) (lf 7674638249566820237332) (lf 2056315) (lf 2056315))) (node (node (lf 102815008776339) (lf 1117018059967332359) (lf 102815008776339) (lf 102815008776339)) (node (lf 8486466154191170060422) (lf 139651667968076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 6124985642184786214924) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3506477) (lf 990900779739562006) (lf 3506477) (lf 3506477))) (node (node (lf 125355399856260) (lf 8486466131094915432478) (lf 125355399856260) (lf 125355399856260)) (node (lf 12322920481182758551622) (lf 9371972927815693402198) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7584194605) (lf 107761535320076) (lf 7584194605) (lf 7584194605)) (node (lf 3359079) (lf 127550328651808) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1646737) (lf 138547391594540) (lf 990895284463042616) (lf 1646737)) (node (lf 62125695672361) (lf 1144040757645852716) (lf 62125695672361) (lf 62125695672361)) (node (lf 12618104419007622332438) (lf 792714904921833492) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8121131093) (lf 108861181181966) (lf 8121131093) (lf 8121131093))) (node (node (lf 10134659219) (lf 688135) (lf 15571075176) (lf 10134659219)) (node (lf 4228341807) (lf 8855364999165921312826) (lf 4228341807) (lf 4228341807)) (node (lf 1008928926440472734) (lf 124806918291512) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 1139548161054703836) (lf 120956211675156) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 4093812749) (lf 1144052852743716988) (lf 4093812749) (lf 4093812749)) (node (lf 14564270279) (lf 123159127523406) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404901) (lf 693631310576697356) (lf 132506789404901) (lf 132506789404901)) (node (lf 3522871) (lf 122056125710362) (lf 3522871) (lf 3522871))) (node (node (lf 3288670245) (lf 9150611968144450551838) (lf 3288670245) (lf 3288670245)) (node (lf 122609439662223) (lf 138553766936676) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523751535) (lf 990873291411587086) (lf 8523751535) (lf 8523751535)) (node (lf 3441009) (lf 7969741127546529169444) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 990899681167441956) (lf 1204363)) (node (lf 11745452195) (lf 927843783054671916) (lf 11745452195) (lf 11745452195)) (node (lf 114912858316945) (lf 9298194966416557129828) (lf 114912858316945) (lf 114912858316945)) (node (lf 1974385) (lf 747675606019473422) (lf 1974385) (lf 1974385))) (node (node (lf 5167521805) (lf 1135002772669693998) (lf 114361826410556) (lf 5167521805)) (node (lf 1387172460931350548) (lf 9150512897748741242926) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 9076770979996205891734) (lf 138003608682518) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 7674539170375017906196) (lf 7986798679) (lf 7986798679))) (node (node (lf 118207768879251) (lf 1117010363385823237) (lf 118207768879251) (lf 118207768879251)) (node (lf 13624713411) (lf 139650460008506) (lf 13624713411) (lf 13624713411)) (node (lf 827491) (lf 1022435876628267088) (lf 827491) (lf 827491)) (node (lf 3514795) (lf 6936669408524805292054) (lf 3514795) (lf 3514795))) (node (node (lf 122606218076303) (lf 9150368773764572102686) (lf 122606218076303) (lf 122606218076303)) (node (lf 59928551661581) (lf 16912449620) (lf 59928551661581) (lf 59928551661581)) (node (lf 893027) (lf 6789140486433576091660) (lf 893027) (lf 893027)) (node (lf 3244369) (lf 118757591285786) (lf 3244369) (lf 3244369)))) (node (node (node (lf 188423) (lf 783713205641134110) (lf 882796790993633318) (lf 188423)) (node (lf 90673421238059478307602444) (lf 13825065004) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8855446076609906966672) (lf 1022399588180606988) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085498367919390896) (lf 6936723447322287325198) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 113810124955787) (lf 1144016568860000314) (lf 1044953867785797694) (lf 113810124955787)) (node (lf 136351858360472) (lf 125356003328046) (lf 136351858360472) (lf 136351858360472)) (node (lf 136903762043081) (lf 15234973722) (lf 136903762043081) (lf 136903762043081)) (node (lf 136905775456441) (lf 738671706910261268) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3825475609) (lf 16912523388) (lf 3825475609) (lf 3825475609)) (node (lf 1630279) (lf 8855365009061525962828) (lf 1630279) (lf 1630279)) (node (lf 9003056068993060733092) (lf 2056414) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3326231) (lf 6936714444521079078934) (lf 3326231) (lf 3326231))) (node (node (lf 12013838499) (lf 8412643126002923978782) (lf 12013838499) (lf 12013838499)) (node (lf 121509793800333) (lf 1144052852273938516) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958091) (lf 990893082486964236) (lf 1958091) (lf 1958091)) (node (lf 3277145) (lf 101159230963744) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79791760605869320014184452) (lf 112155286667269) (lf 103365904662576) (lf 79791760605869320014184452)) (node (lf 131403519221903) (lf 15301640236) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308436063486623764) (lf 16845471756) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2023635) (lf 999902480899211278) (lf 2023635) (lf 2023635))) (node (node (lf 3288604689) (lf 963883579015348302) (lf 114362497499206) (lf 3288604689)) (node (lf 4094124077) (lf 9372080992216517935150) (lf 4094124077) (lf 4094124077)) (node (lf 138553499295948) (lf 936839988602601510) (lf 138553499295948) (lf 138553499295948)) (node (lf 2072827) (lf 828743699457835028) (lf 2072827) (lf 2072827))) (node (node (lf 102265185853586) (lf 1144039658738401380) (lf 102265185853586) (lf 102265185853586)) (node (lf 4899528773) (lf 9371981929517390020684) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 7231790286609372577804) (lf 1908841) (lf 1908841)) (node (lf 3522863) (lf 14765178902) (lf 3522863) (lf 3522863))) (node (node (lf 127004935774371) (lf 125354929586206) (lf 127004935774371) (lf 127004935774371)) (node (lf 12322920480632667160590) (lf 9298276023513268551766) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389501005) (lf 114358605185036) (lf 8389501005) (lf 8389501005)) (node (lf 3506535) (lf 13153894432) (lf 3506535) (lf 3506535)))) (node (node (node (lf 7379454317793767374980) (lf 139647037456428) (lf 122058139222072) (lf 7379454317793767374980)) (node (lf 11879702673) (lf 7600896323561772761134) (lf 11879702673) (lf 11879702673)) (node (lf 122610110881991) (lf 81370504740884) (lf 122610110881991) (lf 122610110881991)) (node (lf 1024117) (lf 14765113358) (lf 1024117) (lf 1024117))) (node (node (lf 10403111059) (lf 125351037140999) (lf 10403111059) (lf 10403111059)) (node (lf 69823216705583) (lf 12482936890) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144036915261587614) (lf 1044959920468590648) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 9335178535360133824700) (lf 7305793440084505690132) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1279055281669701644) (lf 927828389891768350) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 15638012101) (lf 136353267253326) (lf 15638012101) (lf 15638012101)) (node (lf 132506789404841) (lf 693631312589963276) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473723) (lf 747682204699901978) (lf 3473723) (lf 3473723))) (node (node (lf 7046832169) (lf 9371981904228622581790) (lf 7046832169) (lf 7046832169)) (node (lf 8781587041621250719886) (lf 138553901154406) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927759) (lf 5682272792713718054926) (lf 7449927759) (lf 7449927759)) (node (lf 3539313) (lf 792723698531827748) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597587) (lf 3473789) (lf 14765293604) (lf 1597587)) (node (lf 12550758539) (lf 1008908577555300396) (lf 12550758539) (lf 12550758539)) (node (lf 123709085573265) (lf 9298276031209849946212) (lf 123709085573265) (lf 123709085573265)) (node (lf 111225344864161882050265136) (lf 882783596853854222) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 918813498284261508) (lf 918836587491065914) (lf 14765490236) (lf 918813498284261508)) (node (lf 3825524759) (lf 1008901980485746734) (lf 3825524759) (lf 3825524759)) (node (lf 53332287348821) (lf 1022418280818081818) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130791) (lf 747678904554356756) (lf 16712130791) (lf 16712130791))) (node (node (lf 7895918115861830975622) (lf 15301640197) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1613893) (lf 9371954898024021098554) (lf 1613893) (lf 1613893)) (node (lf 1859779) (lf 120960775381080) (lf 1859779) (lf 1859779)) (node (lf 3211529) (lf 999883789738131478) (lf 3211529) (lf 3211529))) (node (node (lf 122056462254230) (lf 837756397747126302) (lf 122056462254230) (lf 122056462254230)) (node (lf 12249124496039062568972) (lf 1080987063388209236) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909387) (lf 90169349013516) (lf 909387) (lf 909387)) (node (lf 3375445) (lf 127553684439066) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1237127) (lf 10603446277) (lf 120957419634726) (lf 1237127)) (node (lf 34637904994343) (lf 123151745450028) (lf 34637904994343) (lf 34637904994343)) (node (lf 5839167571) (lf 1022408384273760268) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 990883187016384526) (lf 958547) (lf 958547))) (node (node (lf 7600770206283894702214) (lf 112159112200268) (lf 127558247841854) (lf 7600770206283894702214)) (node (lf 11585104751533025091610) (lf 138550143057966) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1117015867454570696) (lf 16846143520) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641107641) (lf 6494001592850987663380) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12416393367) (lf 17046683655) (lf 12416393367) (lf 12416393367)) (node (lf 118211393167559) (lf 1144026463994544204) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798918) (lf 6493893502061884063756) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408159) (lf 96767089967126) (lf 3408159) (lf 3408159))) (node (node (lf 8338730055520019054755) (lf 9298086841542593069086) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8117504253868195217548) (lf 131955757547606) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056395) (lf 999902480764993548) (lf 2056395) (lf 2056395)) (node (lf 3473761) (lf 103358254252064) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1384583) (lf 360453) (lf 108863462883376) (lf 1384583)) (node (lf 1071953480082866342) (lf 16912449580) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1761367) (lf 15234875406) (lf 1761367) (lf 1761367)) (node (lf 2056371) (lf 122055320649742) (lf 2056371) (lf 2056371))) (node (node (lf 11879456911) (lf 1026933971449659397) (lf 8560262142076933308496) (lf 11879456911)) (node (lf 68723570860077) (lf 8265060181606887161914) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202833862863) (lf 11140882470) (lf 140202833862863) (lf 140202833862863)) (node (lf 1711436586065756268) (lf 846758097967349780) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 2214813709) (lf 1135033558995271782) (lf 2214813709) (lf 2214813709)) (node (lf 5436416069) (lf 1080977167783460942) (lf 5436416069) (lf 5436416069)) (node (lf 62129454243913) (lf 999880490532110348) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391797) (lf 747682203089240090) (lf 3391797) (lf 3391797))) (node (node (lf 1035920284480454790) (lf 138549069316126) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131405666967751) (lf 126458870415456) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980517101) (lf 14765096972) (lf 16980517101) (lf 16980517101)) (node (lf 3309929) (lf 13959299104) (lf 3309929) (lf 3309929)))) (node (node (node (lf 10403029131) (lf 963865986829303854) (lf 118759604551736) (lf 10403029131)) (node (lf 1080961229026295952) (lf 8264979110216524578862) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 119311441649815) (lf 120956211978260) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980582645) (lf 675621310113693716) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161240211) (lf 136348368306260) (lf 14161240211) (lf 14161240211)) (node (lf 8523341855) (lf 1116994970223018042) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401054597152) (lf 12617277500) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1720444884832141374) (lf 107762072190996) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 34636831121435) (lf 1080950779504066590) (lf 34636831121435) (lf 34636831121435)) (node (lf 8560262142083443769540) (lf 8855446074954330406990) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789388489) (lf 84671790792716) (lf 132506789388489) (lf 132506789388489)) (node (lf 3547567) (lf 846761396502233114) (lf 3547567) (lf 3547567))) (node (node (lf 12416524455) (lf 9372062969021915398174) (lf 12416524455) (lf 12416524455)) (node (lf 1712209) (lf 139654083887216) (lf 1712209) (lf 1712209)) (node (lf 7449731119) (lf 7305586271203111387150) (lf 7449731119) (lf 7449731119)) (node (lf 3473779) (lf 828752495550857252) (lf 3473779) (lf 3473779)))))) (node (node (node (node (node (lf 1204357) (lf 3408249) (lf 999902482375606308) (lf 1204357)) (node (lf 12416589993) (lf 963865983540641836) (lf 12416589993) (lf 12416589993)) (node (lf 62128917192777) (lf 8855464099248444571744) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718439) (lf 6125012664882062114830) (lf 17114718439) (lf 17114718439))) (node (node (lf 13624270987) (lf 1026916381478387758) (lf 120958896029756) (lf 13624270987)) (node (lf 4094107669) (lf 7600977388355065577518) (lf 4094107669) (lf 4094107669)) (node (lf 135804653068487) (lf 9932922900) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523817079) (lf 82473304375316) (lf 8523817079) (lf 8523817079))) (node (node (lf 83572884127876) (lf 139647037456468) (lf 83572884127876) (lf 83572884127876)) (node (lf 1540280) (lf 9150548933142830039098) (lf 1540280) (lf 1540280)) (node (lf 123710025179345) (lf 16846143550) (lf 123710025179345) (lf 123710025179345)) (node (lf 140204511772894) (lf 8560262109091584475156) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 34636696870935) (lf 7600842271570151194654) (lf 34636696870935) (lf 34636696870935)) (node (lf 13758980291) (lf 1117010363385823316) (lf 13758980291) (lf 13758980291)) (node (lf 9150666052579048063176) (lf 76969974956044) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3375437) (lf 972862187813453850) (lf 3375437) (lf 3375437)))) (node (node (node (lf 303109) (lf 3408255) (lf 96768163708966) (lf 303109)) (node (lf 33538393350157) (lf 963882476215304236) (lf 33538393350157) (lf 33538393350157)) (node (lf 123709085556881) (lf 9298276032309361573990) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856721) (lf 1044913185855111182) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 81604190059559036492267526) (lf 12483338298) (lf 122058944577598) (lf 81604190059559036492267526)) (node (lf 1396180759831953430) (lf 1144009971320127534) (lf 1396180759831953430) (lf 1396180759831953430)) (node (lf 66526963769429) (lf 936833391532834842) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 936830091722489876) (lf 2039929) (lf 2039929))) (node (node (lf 1677910037) (lf 16107044869) (lf 1677910037) (lf 1677910037)) (node (lf 125907840311491) (lf 9298276008120105762874) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076773038304280612) (lf 14496325720) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162383) (lf 846759197344530454) (lf 3162383) (lf 3162383))) (node (node (lf 2214846481) (lf 9150422816960100646942) (lf 2214846481) (lf 2214846481)) (node (lf 121509793849485) (lf 1144039658134208596) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958125) (lf 7231916387398939181068) (lf 1958125) (lf 1958125)) (node (lf 3539285) (lf 91263626166304) (lf 3539285) (lf 3539285)))) (node (node (node (lf 335879) (lf 1080950781048127518) (lf 114360350015526) (lf 335879)) (node (lf 91277957943850287122169894) (lf 14362001452) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 117661905731730) (lf 1022431474018287628) (lf 117661905731730) (lf 117661905731730)) (node (lf 2023669) (lf 8560081961807954444302) (lf 2023669) (lf 2023669))) (node (node (lf 1140973581) (lf 1035940073407561804) (lf 7969930296323065118788) (lf 1140973581)) (node (lf 103916399583387) (lf 9371954891426951331886) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117015867454455960) (lf 1022420480512458788) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 9187586568371679461560) (lf 990883187419037716) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 972878684850667668) (lf 1035953267547095140) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 127008023109831) (lf 131955086458956) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608413863) (lf 5682263784414951669772) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391789) (lf 103364159832086) (lf 3391789) (lf 3391789))) (node (node (lf 92370051022980) (lf 1116979577060229150) (lf 92370051022980) (lf 92370051022980)) (node (lf 1695823) (lf 8855446079352376918102) (lf 1695823) (lf 1695823)) (node (lf 7584194661) (lf 1044912086343729164) (lf 7584194661) (lf 7584194661)) (node (lf 3424613) (lf 118753161887776) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1646725) (lf 126452897726508) (lf 14899609648) (lf 1646725)) (node (lf 1450033) (lf 1135030259721961516) (lf 1450033) (lf 1450033)) (node (lf 12618104419557713788998) (lf 124804502126612) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2007157) (lf 107761669537806) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 117656670355540) (lf 14899937368) (lf 1204243)) (node (lf 8389107757) (lf 927843783457488954) (lf 8389107757) (lf 8389107757)) (node (lf 140202699579551) (lf 15235153968) (lf 140202699579551) (lf 140202699579551)) (node (lf 1711436585663037500) (lf 882786895388983316) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 2214764557) (lf 1144046255673950320) (lf 2214764557) (lf 2214764557)) (node (lf 7047159881) (lf 8855401038958056620110) (lf 7047159881) (lf 7047159881)) (node (lf 66528037642313) (lf 990874390789013516) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408183) (lf 936833390257373210) (lf 3408183) (lf 3408183))) (node (node (lf 3288670247) (lf 9371954882630858309662) (lf 3288670247) (lf 3288670247)) (node (lf 122609439695047) (lf 126459138850916) (lf 122609439695047) (lf 122609439695047)) (node (lf 1135039063399366860) (lf 666610814337318926) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3285391) (lf 15570108448) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 122056797044772) (lf 1204359)) (node (lf 3154485291) (lf 1080959575597105196) (lf 3154485291) (lf 3154485291)) (node (lf 101553901350691461164236816) (lf 9372026976508780085344) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 17114718383) (lf 990876589946519566) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 1080959577006932014) (lf 107764756545596) (lf 1155085)) (node (lf 1387172460931514404) (lf 113261375242286) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 9076798002144061571270) (lf 82470016368662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 6936669407425293664276) (lf 8523800679) (lf 8523800679))) (node (node (lf 1237015) (lf 1026938369496236039) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 131953878499386) (lf 4765294659) (lf 4765294659)) (node (lf 123709958095056) (lf 124809469542470) (lf 123709958095056) (lf 123709958095056)) (node (lf 3416479) (lf 14765162516) (lf 3416479) (lf 3416479))) (node (node (lf 10551816850382935736334) (lf 8264925058224903012382) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1679437) (lf 15435874388) (lf 1679437) (lf 1679437)) (node (lf 9150666052579047833768) (lf 122055186186252) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408207) (lf 10335272986) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1351813) (lf 9060384773) (lf 846767993571999782) (lf 1351813)) (node (lf 90673421184014633310388236) (lf 1080976068271767596) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8855446076609906966728) (lf 9372081028500401651824) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367919587536) (lf 7674584203072756809742) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 96217938927759) (lf 1035930177937129530) (lf 13959299134) (lf 96217938927759)) (node (lf 991289) (lf 9150548926545760272430) (lf 991289) (lf 991289)) (node (lf 123709622509769) (lf 124809334964250) (lf 123709622509769) (lf 123709622509769)) (node (lf 13872496543863466033208) (lf 9932374036) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214797333) (lf 16644087928) (lf 2214797333) (lf 2214797333)) (node (lf 1026930679425286276) (lf 113263388508236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9003074085041039229124) (lf 1859804) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162391) (lf 122055857274902) (lf 3162391) (lf 3162391))) (node (node (lf 10625756950164884619280) (lf 9150503881753393463326) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 121510062301325) (lf 1135039055815114836) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941675) (lf 828739301411323916) (lf 1941675) (lf 1941675)) (node (lf 3490135) (lf 936845484885409824) (lf 3490135) (lf 3490135)))) (node (node (node (lf 335877) (lf 1144001175831429150) (lf 6936804530807277813808) (lf 335877)) (node (lf 97318524510351) (lf 1135024762163740716) (lf 97318524510351) (lf 97318524510351)) (node (lf 48933972254741) (lf 1044959917515800588) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007219) (lf 101164599672846) (lf 2007219) (lf 2007219))) (node (node (lf 2214731789) (lf 1144026464464650316) (lf 14899773508) (lf 2214731789)) (node (lf 9224218816401005428890) (lf 9371981913024715604014) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16913268957) (lf 15235055652) (lf 16913268957) (lf 16913268957)) (node (lf 1024123) (lf 990888684977258516) (lf 1024123) (lf 1024123))) (node (node (lf 102815008776331) (lf 1135032459349426276) (lf 102815008776331) (lf 102815008776331)) (node (lf 8486466157489772093574) (lf 8412724216084984234060) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870068535266394278) (lf 6789068428839538032652) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522861) (lf 114359276273686) (lf 3522861) (lf 3522861))) (node (node (lf 125355601207428) (lf 8855401012569777553438) (lf 125355601207428) (lf 125355601207428)) (node (lf 100949364581849158054887438) (lf 8855473100950141190230) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 8389501029) (lf 108861046964236) (lf 8389501029) (lf 8389501029)) (node (lf 3408231) (lf 507936) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1384601) (lf 139646432804869) (lf 103366441533496) (lf 1384601)) (node (lf 11216124826914795094032) (lf 1135039055815114796) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122610110882003) (lf 1022413882368851988) (lf 122610110882003) (lf 122610110882003)) (node (lf 991349) (lf 114358739402766) (lf 991349) (lf 991349))) (node (node (lf 10403094675) (lf 123154228576340) (lf 10403094675) (lf 10403094675)) (node (lf 4228341791) (lf 9150512904345811009594) (lf 4228341791) (lf 4228341791)) (node (lf 1144037465621446814) (lf 882806688678707256) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1139548161054703804) (lf 122055723302932) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1279055281669750804) (lf 1144052852877934716) (lf 1279055281669750804) (lf 1279055281669750804)) (node (lf 15638012103) (lf 125358150811726) (lf 15638012103) (lf 15638012103)) (node (lf 136904835916005) (lf 6125012663782550487052) (lf 136904835916005) (lf 136904835916005)) (node (lf 3359035) (lf 10335027226) (lf 3359035) (lf 3359035))) (node (node (lf 3825541157) (lf 9371972897029367824414) (lf 3825541157) (lf 3825541157)) (node (lf 131406606491791) (lf 139653278580836) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584211023) (lf 999880490666328078) (lf 7584211023) (lf 7584211023)) (node (lf 3457393) (lf 8560036937906308562980) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 107763145932836) (lf 1335435)) (node (lf 12550791339) (lf 102260219002924) (lf 12550791339) (lf 12550791339)) (node (lf 123709085573321) (lf 9371981942711529554020) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129454063665) (lf 792711602964267022) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5167751181) (lf 1144009971319816197) (lf 990910677894496316) (lf 5167751181)) (node (lf 11363716799950965997588) (lf 9371873826633658515502) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 9076798002144061472918) (lf 10067140630) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 974951) (lf 7969687075554907602964) (lf 974951) (lf 974951))) (node (node (lf 118208171548823) (lf 1117010363385823239) (lf 118208171548823) (lf 118208171548823)) (node (lf 14161584323) (lf 8412724206189379584058) (lf 14161584323) (lf 14161584323)) (node (lf 843875) (lf 1044959922079203408) (lf 843875) (lf 843875)) (node (lf 3547567) (lf 693636810148102166) (lf 3547567) (lf 3547567))) (node (node (lf 122606218043535) (lf 9297942726354516951070) (lf 122606218043535) (lf 122606218043535)) (node (lf 12249124497688531386436) (lf 17046683732) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893003) (lf 6936714439023520940044) (lf 893003) (lf 893003)) (node (lf 3260753) (lf 122060555894810) (lf 3260753) (lf 3260753)))) (node (node (node (lf 319495) (lf 837756401035460638) (lf 891803990382592038) (lf 319495)) (node (lf 1433647) (lf 1080977167783411756) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906933904) (lf 1022401787203895308) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1085498367650955440) (lf 747675607630135310) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 113811198697611) (lf 1144016568994218042) (lf 14496235582) (lf 113811198697611)) (node (lf 1531963) (lf 126455514972206) (lf 1531963) (lf 1531963)) (node (lf 136903762043033) (lf 124807186710560) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775325369) (lf 7231862348601457147924) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5972959257) (lf 16912449543) (lf 5972959257) (lf 5972959257)) (node (lf 56630687948871) (lf 9150512914241415659596) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074083391570215076) (lf 15571116136) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375389) (lf 7305658333195195957270) (lf 3375389) (lf 3375389))) (node (node (lf 11476983971) (lf 8486430102297896402974) (lf 11476983971) (lf 11476983971)) (node (lf 130305886822541) (lf 123159664394326) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958059) (lf 101164465455116) (lf 1958059) (lf 1958059)) (node (lf 3318163) (lf 972878680487821344) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1106053) (lf 112159112134700) (lf 120958090723376) (lf 1106053)) (node (lf 96218744414351) (lf 15435874348) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974708232082422267924) (lf 1022398488803180558) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023603) (lf 8560136005003482988558) (lf 2023603) (lf 2023603))) (node (node (lf 5436088337) (lf 13825064965) (lf 990910678565584966) (lf 5436088337)) (node (lf 499771) (lf 7600977394952135344186) (lf 499771) (lf 499771)) (node (lf 123710025162959) (lf 1022435873809694758) (lf 123710025162959) (lf 123710025162959)) (node (lf 2089211) (lf 7231952420594004721684) (lf 2089211) (lf 2089211))) (node (node (lf 102265185853578) (lf 1080990363332509798) (lf 102265185853578) (lf 102265185853578)) (node (lf 5436416071) (lf 9372062994310682837068) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243941) (lf 7674512144379207122956) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260721) (lf 1044957169407819798) (lf 3260721) (lf 3260721))) (node (node (lf 127005338427555) (lf 126454441230366) (lf 127005338427555) (lf 127005338427555)) (node (lf 122609573945547) (lf 9372062999808240975958) (lf 122609573945547) (lf 122609573945547)) (node (lf 8389500973) (lf 118756651761676) (lf 8389500973) (lf 8389500973)) (node (lf 3539303) (lf 13288128544) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1006739467) (lf 918829990421299246) (lf 1044936275599540280) (lf 1006739467)) (node (lf 16174686383) (lf 837765193840148526) (lf 16174686383) (lf 16174686383)) (node (lf 135804653084887) (lf 1022425976996937748) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564565) (lf 1044957168870948878) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013723795) (lf 126452763508820) (lf 12013723795) (lf 12013723795)) (node (lf 69823216705567) (lf 1008908577555513402) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 12348842040) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 7969876226739257507860) (lf 2089087) (lf 2089087))) (node (node (lf 1302559) (lf 963857187447603230) (lf 1302559) (lf 1302559)) (node (lf 14564335817) (lf 138552290541646) (lf 14564335817) (lf 14564335817)) (node (lf 136904835915977) (lf 7674539165976971395084) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506491) (lf 990883187821690906) (lf 3506491) (lf 3506491))) (node (node (lf 7046897705) (lf 9298239963929923944478) (lf 7046897705) (lf 7046897705)) (node (lf 8781650092566125297806) (lf 139653412798566) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927727) (lf 675618011578810382) (lf 7449927727) (lf 7449927727)) (node (lf 3359091) (lf 7674638258362913259556) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 1597603) (lf 3506557) (lf 14899511332) (lf 1597603)) (node (lf 837765199679471754) (lf 1026922976333217836) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 132505178595473) (lf 9372063007504822370404) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577312605488510795824) (lf 936826793187606542) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 112159649513604) (lf 102263507550266) (lf 14899707964) (lf 112159649513604)) (node (lf 4228177943) (lf 1026916379263664174) (lf 4228177943) (lf 4228177943)) (node (lf 66526426882133) (lf 1022420479841370138) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130775) (lf 828743699054985236) (lf 16712130775) (lf 16712130775))) (node (node (lf 963853893275631750) (lf 15301910628) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 55531042086981) (lf 8855464078357723643962) (lf 55531042086981) (lf 55531042086981)) (node (lf 1859747) (lf 122060287008856) (lf 1859747) (lf 1859747)) (node (lf 3227913) (lf 84672461881366) (lf 3227913) (lf 3227913))) (node (node (lf 122056462254222) (lf 7896044219945569435678) (lf 122056462254222) (lf 122056462254222)) (node (lf 121510062301387) (lf 1144037459110920276) (lf 121510062301387) (lf 121510062301387)) (node (lf 909355) (lf 747674508118507532) (lf 909355) (lf 909355)) (node (lf 3391829) (lf 747687700647411744) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1368199) (lf 10604290078) (lf 1044926379994890278) (lf 1368199)) (node (lf 26941189316623) (lf 125351037141036) (lf 26941189316623) (lf 26941189316623)) (node (lf 5704933443) (lf 1022418279878557708) (lf 5704933443) (lf 5704933443)) (node (lf 974947) (lf 8560036925811680657422) (lf 974947) (lf 974947))) (node (node (lf 7600842263877932630150) (lf 963882479369502796) (lf 1818686) (lf 7600842263877932630150)) (node (lf 94905178124558541550600218) (lf 139649654702126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1008925627905540248) (lf 1859616) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136904835801273) (lf 6936723450620822208532) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14563877015) (lf 17046757502) (lf 14563877015) (lf 14563877015)) (node (lf 127008023060679) (lf 117661435084876) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563847118798886) (lf 7674485122781442850828) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178785) (lf 7674674279463350894614) (lf 3178785) (lf 3178785))) (node (node (lf 1351717) (lf 963857187447930910) (lf 1351717) (lf 1351717)) (node (lf 8707800064226900869260) (lf 136353804124246) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056363) (lf 103363488743436) (lf 2056363) (lf 2056363)) (node (lf 3490145) (lf 120958896013344) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1646727) (lf 1089580) (lf 990906279042613296) (lf 1646727)) (node (lf 8781442908838841073806) (lf 17046683692) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106587207) (lf 16845488142) (lf 48934106587207) (lf 48934106587207)) (node (lf 1859795) (lf 1044913185855356942) (lf 1859795) (lf 1859795))) (node (node (lf 14026940559) (lf 1080977167783411717) (lf 118761215164496) (lf 14026940559)) (node (lf 8389107771) (lf 8412634134196832010298) (lf 8389107771) (lf 8389107771)) (node (lf 123710025097375) (lf 15235072038) (lf 123710025097375) (lf 123710025097375)) (node (lf 14020088513050675347516) (lf 7231970434992514236436) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 4093911067) (lf 1144040758115811430) (lf 4093911067) (lf 4093911067)) (node (lf 5973286981) (lf 1117005965339295822) (lf 5973286981) (lf 5973286981)) (node (lf 66527500755017) (lf 81373255860236) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424565) (lf 828746997589868570) (lf 3424565) (lf 3424565))) (node (node (lf 1035923583082487942) (lf 139648580960286) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 114912858267791) (lf 131956428636256) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177933) (lf 14899314700) (lf 16175177933) (lf 16175177933)) (node (lf 3359083) (lf 14496235552) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11476770955) (lf 11677319173) (lf 14765457464) (lf 11476770955)) (node (lf 12550824099) (lf 8412553062806469427246) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415255) (lf 124809334915092) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712114405) (lf 6789077440436839301140) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220629) (lf 136347495596039) (lf 1220629) (lf 1220629)) (node (lf 69823216607263) (lf 1135009369000935482) (lf 69823216607263) (lf 69823216607263)) (node (lf 193520556769312) (lf 15235252284) (lf 193520556769312) (lf 193520556769312)) (node (lf 1720444884832075838) (lf 108861583835156) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 18144022421519) (lf 1116979577059901470) (lf 18144022421519) (lf 18144022421519)) (node (lf 1663051) (lf 9371954909019137376334) (lf 1663051) (lf 1663051)) (node (lf 136904835899593) (lf 747674506507845644) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195205) (lf 999902481704517658) (lf 3195205) (lf 3195205))) (node (node (lf 15637749927) (lf 9372080983420424912926) (lf 15637749927) (lf 15637749927)) (node (lf 53331750412365) (lf 138555109113976) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194343) (lf 7969669057857863204878) (lf 16175194343) (lf 16175194343)) (node (lf 3506547) (lf 7231952429390097743908) (lf 3506547) (lf 3506547)))))))
set_option maxRecDepth 524288 in
private def p31077 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x118c43e522185b22872679c2d91449325664a8cd9885a10a49104c958d7e16149178507245600f464a8cd9053a33ca66cc03f19b148be9108413245e48ce01f803d19f63264918c29d19c103a60748112a45f1b5c03a84b7243d48b609f811aa45712ec914c42d00e9489e4058768a44b19e43fdc80b0ff619123aec8190eb9488e40187b2a43320443934d398f6625764018740915f1a54233916f0a79219e50f8d010cb219442d986490c6218bc3619223040e039443388af00ea4544020854f244a2572433c867115f00bc0188d3919a2148c686486781ca192432886c3040e488c36b86590b661b6403a9151002201042a7830124324894457896110ce071416c82f12005489669c8ce10a76344a50fcd010cb219442d98649244a287c2bd86310c5e14bc3618531040e039401880750022486610381c69a0319442d986490b0618bc1bb86c0943f486436c8bed1a020b6450f5225a43219443248d0105661b1467d8143050e322a911c6510c921b040a286c2943f0b8c50f5221899634c290fc4eb1a692486490891f00e948763ce8454a43744043b352198db20baa390c0550e421ed290ad2150e3d485e20787b3242b200c3ca5213860218c2908c03b04c925564a9895500e9483e06f8074a41b051403a415784ee0c2a0aac157002a0552905c27b04f201d2904c60504c1481e140827f233d44de36b9136a40b1b5c35086070e09480e36982f10f7d477e34c91dea3a3474438247ab90161eaa900c523203d47fe0a2820723fb039403a51fb8efa1de28fcc76b23ef1fc43e951f589c243d28f9c6d305e20aea8f8c6d305de0aea8f7c3470a9947b63b791eb8da20aea8f4d11f1029446636c91188de30ba437851e790321eea8f2c3371a2145c628b9170a3c71a3c2f986f8a3c3037405e51df82220a9a8eec3370a79476e0ca808302a5446688c82c88ddf177437751d988260fd288bc37500e91bc636c86f10de6193c88b51d78e420152384c6d90e1147562a3858c8e331c643a251d38bbe18ba8e8c6570591473e2f686f8a39b181431a47e38fc616928e5c60504b9472604b8dde8e071a8c381470f8e1e205a8e3c6d9042e0b328e2c2170b85470e05c83f6a36346c43d546ff8da21bfa889c6d92225470630087088f7f1a4c37e47158e2a1efa8dfc0f502a546f607a8122a37717b48c751b989a243a28c0c49d08d113062eb9180897b12f403884c0a36f1b6438551b585d2133a168c6d905a1125e36c86a30e0d124624b865509211bee2fd86d10d260bec37d51b383a640f28d8c80b105146be1c6838b004146b638991ab8da21a3c2f986faa353145c2a051a78a3618241a386a50aa51b9e33986e6a34b07fc0fc8530a347146c28f81da8fbf1c643ef85a4a343136c288474d8f1a1f043a6519f87120e1c010519d803a054a8cdc7d11051466628e851f0041465e34886f88f171fc43c551958992179437951938b9a10048c8c381012e0e6a8c7c6930df1463630d918b902e20643f55189a1e21fa28c3c5ed230b1b4437d51838a321a042f08530a3031b8c8bfc81522fb1c6441186f8a2f73f3c779917982ce37228bbc0b90ee3085c130475584d6187a389d16510450f2e28b87710eea1c3c38987510f9e1f8c12585410796169238bc7170ea91f4640587d0a2eb084c1235173841e09ac12347e18fc216928b8c3370a8145be3e987f10f5945b610982c2a2d710f423351698b62169c8b446f98da21be28b4c6810a61459e41188250f0d459641288148ea71fc43a951638ea61fc441551618186030400a80690239457e0ec860b03b91c863f38720a2bb0c4c1a541c9805e07e40e440f381e603c4332410d805a04328adc46f08ee19928acc02d028201d28a5c54706de452a0e4c1b103910c660208319070a0d228abc5e30bbe162a1f3c3e706320d222c4c58922ae0d3c1a683db06260eea8abc36906d60eea2c4c3e70b1145563049153870a170a8a5c03f2295454601f81fd00e9041e0778106a29f03bc8a6c141020d452e0ee801f0699452624384810cc9451e1b583db086d4516020836f00e9450e7f386171fb9026e015809aa27f00fc89f514183f200fc0d881dca27f07740048074a27b00fc0fd81dea2771b5c34d9136831f0b0c0c7873d8ee2206439e51398e32205437251378c1e1c120c6c2f3014a0632388c1c505c21c4289ac6d50bc21a04377513385620acc03a47018da21a4c17e8700a2630de403a512fa25e1b9440a87190ede1fdc15d85a10c8944be2ca85990c8a0aec896c7fb10161dca895c0ed0215447636882f7223a443a388c31f0cee025c28a85290f8e1c44894c7490f1243fc2d1839ca24f01a425f51258f1a169438a87e4a24710f424e8466a24318441fd511f904a1dba88ed1030df510d688484fa885f10bc0368434a2370e041cd51198c9e1bba87fc5d921fd43ee28a86790ba643ea88bc5af0591445628c852ea2270b2c166864f0b5e1bd2888c73110061ca2887c6d105ee052c16d8211057d443617081c5020a3aca885c3730d81442687887b8a20f1b5437851058cea175c17186dea207209c880c8190ee143fe04b8232a1fb1b5437750fb838a14a287cc3750b1d43de39388110f251f8640c87e0a1eb1b5c38450f386260da433f832ea1e3209441150ef812e05c22c4c31906a1161e2c380730b11) (ReplayFast.packedGroup 6 0x452e0ff914a820f00b4083524780fa026a0ecc03f03b1076e01f81da83bb00fc0ee41e1807e07821a6c04106990d460208350869701041a5434980820d221a7c041069d1c1e36b87068e0b1b5c382470b8dae1c2a0efc03f03bd027e015809e837b147c0de431b8a3a0c6a085c02d021502fe01d80be818700ec06145538a36154a895c02d2255047601e811c823f00f408f4123807a048a090c03d0241030601d80c0817700ec05d40bd807602f204ec02b0139028601580a0821300b4084411b807a046a298c5190a6114d628c85348aa3146c2a8454f8a36153a2a6c51b0a99071e01781c6839f00bc0e741cb805e072a0e6c02f03990cb6018832c865700c4195433180620cc2197c031065d0cce018833285931b6416442cb8db20b2a166c6d905990b3e36c82cea20b1b3c88245338a3214ca29bc5190a6d1bd636a86f48de71b5437946ed8daa1bb2921c03b248d48e63679242a3471b3c91c47958bb61e52879c03f23451c3601890f28447089c1118d9c80071c34001525181760214927c0870b85493622184450041492e7e1909509f242621ebc3d70a0a10c2924c5f30a7d491e06f83d9248b021c05e52438da62c4a920c5fb014a1c048b1824aa47f19fc2bd86c0a47b174c0e2822ca4731b4460151ef8d3e180c28d857123dd479e0208490a35b0e041ff83d0a27f398411f90408a5f19fc885852ea0533de40ae8dac9f3f3b6c0ad8f7a8d971a7c249864d0d891b2636486470d953e4666c85129e6f370c77681671f91336625c8cd89af7056c0b38d7a9deb04fc09e86c49d8712ec2884eb18c060e141fb4dcb896e12426c9cf0b02ce3762456c31f1159344e7b58f2d030a388a50fc00d001e054a456cef91f2205846e548658c06104c31a476f8c06107c31a44198c06160c20c862e80af019c032806100c624d402b87b30ae2287c3b7806700ca018403180570f6615c450f913b126a00c43ca8865115a22ac4a3895304220bc48f987798ef21df468948ad8bae44ec4568211127647cc33888b58d9e3b0a456c06700ca01840318a1f22761b3c45688b50d1e17cc260486580621e54432885310c621c43388d929b3f43c43e14d9385e246b401887952472218a50fc2770c0a085c89f825c910f214417688529047145c2fb86971045015e32480571269205e8f388169047074c29f47d383a63cda3b7c2d905c6214a3b4c6cf1de91c6638c876e8dcb193423986c48a83209441191aa80af015c032800903b221f40188795246a1504171802d005e2144438886505f6074c7f5828b1d81150602b8065001207642a087d300ae019400481d9005a00ac01786e5110e251c17d81d31fd640bc6cf8ec1044a0a24811830120511b962eb81c50cea015c032800903b200bc3b486e5051e0a647f846e58d9e1d943be88210dc91f4e016802b005e22644a9895f038a074c7588d9302ce3e7a2a0c6cf005e2144438886310ca17ec17d86930cea173c0e985411fd51da601790128dbf14543e1875b0a4e0a3c2aa82a90d85150636f8515103a206c3f8880b0fa61da42a0853f05420cd42aa85230512287a91dc6712473173c91bc6cf0dbd21f628d887ca46b1a6c62a52318ee6202c3b482a29fd3099c3184f359ff63cd414e8fe8a43f1d843a5c7f10e9548560158031084a0f128f6c16119353d76301841b07f11b8636786e09d3b084c15d4d7f9eba35fc0b08e9c9e6f044419b8f3690fb15c434e887ca2cb3abc8a6cd9102c23dba89cc1c5201144b6301841b0c6943462b890a98bfe18c2838c1c51ff13bd636f916523d91e463f887909b0b35cc6c281611ec135ce0ad81671ae53b0e89c876e9a6b0a0c3324d1b8da6084c17682ba9a2720b48d54d0d851e1f263e487f10ec134063e3880b0e9133ee3a9877499d33b9c144907099a344b43224cc189ae144264cc1e519b5325601890d09917180c20d862e98ab18043824a1f805a00c47618ef50a763bea43ec5ff0a9d219e34f84b10d811ece30282770c611e5628c867f0af614ba366d0a90a46404a324c64910ce1b34316885f005600bc3ca47978fe21f223cacce919a2089462a46cd8c9200ac01888670ae21b5c36685bd0db20efc49a8795119e231c44e88570d1e17cc16c84c08f2b00ac0188d1b1a1a0e4c62a4727835e1e5c3f387428e3f200c38f8054881b103432cd21500a9192690f8d0110ce16142d9887d0c6a287c64a85710a42197432c85bf0c2a192435f827b00ea04fc13b81cf0e4e44f40de47938f8e202c40d4727993233ec0ed92308c93346c32486511982035c35386c51a560d8c09b84f9081a1e543c9880310221ecc39384ad09561174689834d003a0c4c686844f229a322a689c45d0dae16f42d98d130072118c64c8d35027a01d407080dd18aa317c1fa807709ea05dc0545233827a01d290fc3c710ce21f464a85b30c6a340436b86510c9209ec90591330d8a12dc25d921ea45f11d423e81a09a7306bc69c84aa99c31ec4397c8110e5d336625d8074992b16cc2de803b00820fd491986bf192a338466c47f990321fe43224ce19a36344c1e48c5e99b3196c01e80410ca2125446a8d2b08c6344a64ac03d193121f64338d0119b219443248c950d8a18b443e913292bb2574398487d9a5633a432d86510b7e16cc01e803b007e010464c8c5f19c2097c6898495047e)) (q (ReplayFast.packedGroup 6 0x4d2e34d8706a5f3183c385446997f64d4c3ea91a3099e140c4ec8bfd177a0bf4349811125f22fe437e88290f562e4421e8468a5f319d49ad934b0d264d6497c869d17e14d6e40d8829269e164c38053598be64ccc4148700a5bf19fc96f53578bf62b329aad28104c14d4e3ea84cf09ae27645fe8bfb16e64cf498d52f9a6661fec5f8851525f22fa29a8c6690db94d3e33a86dca69b1b841738a58a63717e438052f98cfe4be23eac4cf09b213745de87d5161e2764177815526351f5634c89d902222dcc9028bf10bea0cdc94391a90faa1ebc236934b887a2e42943d20517e207440e98ab90c1e44dc10b865704ca097494382d0a6930444234c49f08d14d1e24f8450a68b175c173822ca687044419b846ca6831a5c34c8bcea67f04ec08d533d904e1c3c995533b8bae296299cc5d7145d4cde8cd8822a66b1a5c0e9882323f347e415053338a2e1a5c3fd5331843a0b32997c5550a9d4cb61d985c2a6570b94994c6750dc14c9e3e386aea64b02942fe8248a6471c9440a532180e64c7e03784c6a63b074c82051ad814a17f48d6518182221a6421e9180a637052c7c75319827e048298bc7650c894c560fe81de8fff169c2d787fea627191c3278705262316dc1644a6f85ca0b84537530f8b361be2986c06908714c2e0a582bca58b10f4962530980d2131a983c6110b854c1621e84508cb30d940fb840b8cb2102a981c8270e1e1b72980c5cf0ce21b7297fc08501854bf603f809aa5db1a749764171903e1cec0b852fb868e0fc297cc56f0d814bde332831706554bd635092f38c0e1c2a8d8d1b108d14bc600b8282a5df155419a854ca5db15bc96ec54d0aa2169c30591a525ba0762975c713246d4ba6305854ca5cf19f434e856f0bc2496c29882b125cb06d40e352e3820a0b9422c923725c31e9440f52df8d3a15bc36086c309360ac423383350a9a15442d3915f25bb06c429852db86260d221ffd27907fe4b66932881ea5af48dc8f482bc8f471e2c3d1526f829649ba96ac7af0fed4a262649288a5a712e42bb86c0a5a305e47a540ad843202b413052cf9fba3f5c1e48e28a59b07fc0ec52cb83720762964c44f1e214b1e0828ee28ef719cc93c432186421dec02a52c5893e119a961c5e10d021bb2960c81107e94afe40086ab257b1f3440252bb8f8e1554355452f8afe14ba194c5e306524452945c5e125154ae604180baa56f19f492d837b0d894ad63878806a56703d4958c13d02354abe20e8510a55b00741a552ab8416162a954c66b0ab21ab2953c20b0b1d4a961308263042a0772951c14102114a8610b82c8a53f071436f529d8106030a94dcfe71fbe1aa47dd52998e461d6413752978ab247462e891d0a52b1044949c4c90a1d4a462eb9236a51f07dc0f487fca51b0c7c866472f8e5e1c6a945c6812229477634f806f096e1b248ee86c4a5131794376528781064782942c08301794a0e208838507e14a0613a827300e949fe3078702a4fb183c87a50ef835243ba93dc4cd0dd949e62ea86dca4ef1a8c89b526f842649ba93ac2e9226949ce2c3855921d949c624f90e6a4df0b7c91b91e9057d49b606f80c0a4d7179487e52698c1a1c0a933c4a321cd499638a84faa4c7183426e870aa4c33e6c0bc8f58a4bf38a40c08e04a4bb08040e7525b8cfa1b0a92cc2090b1549461a5801d0235492607a811aa4831c8c3ac8270a457124424784450235477633f858aa3a30c7c292517389461aaa161c213058545b610081c6a2c308242c7512f82fe3f9274ec69b1ae7183438548af81ba03021f9c5b507e52096189834c8007000c38d4819893e1aaa36fc6790dbd0f2e2fe83ca831f1b4c0c748138d9e44ba408c03b24a1202e28b88ae89831b3c2604809885648aa401c2f9248114be28c852e90031a548ee47ff8dae47422c4c0410b110f5e1cf83d68ffb145c92446e58caa1b923f8c1691ae51fbe3698e9c81d300d407447e78be245ca3edc03d22c11f66176916c8f7f1b443df42bf8da60afa292c5150a4914f628b853c864700a4191432180520c82089c0350225029e01980a6815300cc05440ab806602aa19dc03906750ce601c83388dfb1b4437e453f8a2e14fa3a3c8190e8d1e7e40c879e8f8b20643e24725904a1c923e6c8250f991f063f387da8eaf1f9c3ab472b8fce1caa3c1c7e70f051df640187d88e63200c398476d8efa1db23b2c77d0ec91d3e3be874e8f5f1f043d747a58f821e923c6c7c10f191cee3e0873a8fc71fc43f147dd8fe21fba3e3c80b10111d7e405875e8f43202c3d0478190161f1a3bdc77b0f011e6e3bd879a8f0b1dec3c247b78f6e1f723acc7b70eb11dfe409877e800720440014645900219123fbc7ff0c891f963fe86448e4b1fdc32245a58fca169202ac72500a91c8e39180548e3b1c7402a471b8e36015292bc82d23090aee36982ba85871b4c16142bd8da60af2160c6d305811b7636786dc8dc71b3c37145278a2a149a294c5150a511c462ec8710a48b00ec922522d807a48b291ac6d72469315636b8c54a3c300ec8f04eb188263ac2432c5df10c948562ef92148c931b5432451c18dae4702377c6d50ddd1c2630787088e071b5c381515f807e457a92ac0e10135469628c91a4a2bb01048ae51778c2245da8dec03d2379465636a9194a4a717e48cb43e780820f9a8a7c02d229d) (ReplayFast.packedGroup 6 0xdc720914b1cf6123408f8123027604f46f98e4f0d921aa447f8917089e12747338e7512860c4c96d832b09be0ea4288448d808600e4736801d003603b41a68df307ce010c01b8e412826393c35488ff089e0a247338e330a5a0cba1f3c0391cda00dc72085490c8e1c3433f94771cce38cc227852311e9072601c8e6d006e3904021813f06da047c26180ed0d7a19fc6f98e4f03920a247194043806e390401c8e6d18be3174021813f08fa0db408f801d283a152c1a64043808638a2024c485091a1992021c043007239b4023c4891cf1010e73880371c8200e4736890f0a72151c2a58e6f008639ea022c741035d010e62e8c5f283a0f9c01b8e41007239b402180450092011ca098e4f0d5223fc08f812300e204ec0bb8df3035e113c3a08e670efa0c4c2b48521065d243e73880371c8200e473688251cce51ec8a0914b1c6614d473d852311ea243c24f894ca8f7452ca3d813d0d9151ee08f914b00361b249f5c1fd03b9451e076813b023d39be2a3854b0d810f9e01b8e41007239b462f8c5d09ee13e47378e7906d60f6c9f5848907ce0d3c00e801f0a8e152408f806f00d207648a384310bbe18c4126946ca8f306c40e3547783960724102854ea8eb09fc10d82c8a8e7154c966854ca8e314dc1029114a8df050c08354338cd650ca54fc69b0e090c962ef8423064a0efa502ca05038a2a7a884c4a70d0e442427f546d8c5618942e141a3807a00ec0d15327a64e20a297dc38508264bea8bed17d100951ae2ff85710c5d51a697586f88c73482c31bc6390b4e18daa33c5df084a18ba400c5171001519633e86ee9c33062c70c546389460abc83e51b78c1a13a48db54618dba4ad4355545f8d461c1aa2ac34726ee515424c8553245a07fc00d81d8a57f17bc28b855b257d517609e8120a8b71f3440a5459903a1f7430c545780d2046aa2ac3470d4a123aa29c5630d554b2603e82cca2ab146c8aa50cfa19e4b248735451902a43c48f1544fa8621aaa3aec75d100d51368c2859f0575112e3af87c70ff60a4422586aea8971a942a654498ada17fc317544789661442381c6010e053a7626e8e9ca2170ccc1ba910aa88b08140e754438ade1b1aa20c2a909361b12a1fc5ed0b96101430c543d84220aeaa1dc4df0a1d50e62e486e2a85f50bc415543785a61b8aa1ac7c50fd54f669ec8828a867158c29254318f8a201a3fac74f0fe950be3ee861aa85b172436e542b8cea0b6491b5109a2121be2a14c5c9269d46268c48618a59715e49658552a84f161402b8074a84b10bc21c80df07f503e607b80f928471ae43598664a843006c00a81152781507e08f941d81f203dc332541b80f6036c04d472d8f0a1cb2a0cc1d70c1609721e2c5a70b6a0efa1dec3c50b5a0ef2a0bc3b9074e170aa0ac27f04360b3aa09c13d03fa0ad28a9c32f0656178c8a954118036005c0ac540f8c4e18842e147358bb616321fcc7850e690fce1f983f8a81b13e4873540b8366170aa04c0e50871501e03484c4a80b0ebc21c540381c610daa00c5a70b6a0f0251cd401094e128c51c54019486127452653ff8c2e43b2191c55706454ff607a922ca31b17248c643a187420ec42e153fb84160dec35f8590a7f30f7c05f53f7802601d29fac0fb00fa0b140ac47e5a3ee1f929f9c0fb0cc94fc60fc81d8a7df11f408f53ed8d7e0ad29f5c3db09120d229f4c07d01394f9e03d80db017947ae88f91eaa7cb1b4c9f093e38fc61dd48f553e18c7e4f7e8c293dda2060aea9edc0e301394e8e10081caa31b463436e4731a35e4e8a394c17f02524f2407587290e62044a88bc031222d4f663e386aca7af1ebc40653d58bf62aca9e9c43d17294f462c99184a79f1b4460053cd8d5e1c9440253cb819603247d753c980f202a268bc0d7019a385a3dbc3631a2d1c8e39187b70ad54f1e21e8b96a78b19bc33d8bb2a7874ad437053c1a49a124a971c67525c509261098248904b0da441253bf8f8e20a29dec32f07754eee88a832910494ee6018802b077d4ede1798213031a1cf415f53b58d264a1a9d9c1d310054ec62eb86e2a75f050c08653ad8e261b8a0bac09702e94eae14082cea75312749d3c105274b10f422a53a38c12170a9d0c07d02a51f5606d80a088d311a43ea8bfd05d20bf484682e114b111a65fd817708d14e7e2fd91848fab1ffc3ea4e1b830a386a9cec6eb0b854e6e3af8290a7330414148539785a20a0409153958a2e4b523eac1770fa94e4e10b91370cae0b429c8c6690dc14a461739290a71f10f49a452918ce64a429c6c2cb059a195c2db8704a6cb17449b2538b842e0b429c4c10508b1301e60381c514c9111e07e84470032054a9c3c67d0d814e162ea86e2a70703d408e5381841e4c929bfc5b705a14df60df831d0a6d4dee3439286a6f301a408453778c121a941a3854ca6eb0dec2c85373838a19e4293537185fa1efa37ec2ff0df94dbe16c87eea6db19cc37047ff85d24c4c3ff90fca6d719f436253698d121fea9b3c1c5051d4ce62ea9338a6cb0c7c29453638e1e48da9b0c2c50cc94d7e8d785c2a50f1b7438986fc88d311a44ec928717fa0bf485f535d8f3e209a943c9d9250e0be43848ab8a50f4d2c5fc868d14b20abc882881b244e43d4150860d250d4c4638390f50cae4c429adc38525f7182497d52ed8cfe4bb29a9c79f0f51))) (q (q (ReplayFast.packedGroup 6 0x1a6428b8337294a1fdc14f87af08d955e626f80b9033d55de29b9471038d55d68fb91a8aae7177c30183851d620fc4a0d8047077d470e30891c2aae301f404f556f842655b60e982a1048e55ae3a9876aaad30bbc4e4556781620fca076c0ed023949fe26c927eaacb099c31b5563821e066aab0d23723d247c2aafd55328294f662b193d90ad155762ee8c550c8e43f2a17c5ed0b8e15a42b1942eaab717745205559841e48f28fcc1d323f2555e2ac8822aaab19e42b1953aaaa7005c00d8152aaa31bcc883954f8b4e55363238704aa97174c33c85632a7650c49b94d97812e0b846cb52c9813e01fc96455498ac60beca9d9547a77e15a2aa2c2e3041e09ac8829543a47a1d3c41052eba5d64612914c42b245155062ab8822aa7f0b5c985543d85aa50f2a9ec2a906092e862b18ba0aa770abc34686aca94b145ca5254278b06509a398c51b0e6154e62e49302aa6f1724a9253f780624fda965c65725954afe34a92bea6931a649a453598da24d62a94c6932a51547e2f1951ea60b19cc98254c5819a5312a6ac68729a950860319420a67f03b499f53bb8bc64eea9f0c59b27c14e3e34c938ea3bb01c48ee55358bda1bfaa87c13d2a1d526e066949a8a8b07fc2a2553389b6511aa98c4df255d4b4e34e92d2a5531a24954552f86e6130a979c6a125e54fb610593ec864b0e1c19254338b8e50ca400c5f5100151262ed9448a79703349e54d1781b2345a947c68f251d4ce62e493388ffb1a3c3fe40e9824e03a23ecc6d30fb1010e0198042808f0da4023548781b6521aa96c3731c9d4b6e1b492da8c9316ac324515d86d24572a95c61101720992a94c2f127bd549e10891f2a6074c0c37f5525a5d61bfa8b1d1632649548e2be8328aa4352d42a6551f8ada51241d49114aa3b164c2cc93deaa370ebc31a52f389ce4bcaa8cc37b098d4836103920caa2f08242c847678ff21d9c150551581c60282a89c377098554461b583db069d543e15a869f023d15463528550aa1b19fc298425984320964927550b81be0f8ca84c1952509541e2588490aa0b18441fa53f7884a10b49fb832aaa0752fc084550181c2491aa7fc0dd257143de87b8408a9fb038c1d793e8a9f71d5c3a154f981be02fa6a3c2091a8d53de04580890b8553d607282090c5a09f29f8c1b127e153ce1f180df086153c630183852437177c2e142a7854e486c15d54ef8d463152a76c5df070a3ac4a75c23529d3037440854e787020e5aa72d18b0c3d538e33e9288a9c34c8c9a754df8c9a195436246e589221a7c372848ea80f0dac1a5426380da501a12dc2630b6e096a37ac5e10de9537633a9468a9b715c436454d9903a1e5c294520984ee4822a6bc695093e4afaa6ac66928d1534e32a864d0d81534619b85591015533e244811ca3af475c3da84aaa99b0caca5a831507e1532e2ed8530a9930d24a4f834ca7e703f49f954c786da01d2a4dc079293553160c4949a993f038c64f54c387c6037c05e54c187f20cea2a2c54503b618142c754bf802a026a9f6c14527d925764ae81aea97b0dd419754bb86de0d32a5cc3b5013952de0a286bf06f6130aa5ac31306d20caaa59c20b00e952c62d683faa95f01dc06380a8a95b15ec2ed8630a92f03d408f484fa222525a426c84f109a01d2a55c60d21e952a6003800f00e9529e002800d00e951e60c99478a94b1fe43e791a8a947082c2c654a1883a3362a4fc6090a9d527603f80810b8551e623c949483f307e4a3c549b879202a2a4cc23f014d525e0c293c8a92b04fc9c152698cd248da271c4e324d1095618b8330849f176c6454235849e09542e1422b8456166411a549382860422893c06d224d44c610582030a61011606a80449a8f039489847f18fe2351c0af8d508f8b1f143e74ccd81064662394c0c90e51326665684f91951316e0648c5a9743156c5d041eb83d63264666549181b601ec05d53a38a32147c9d1548f86e60cba64fc3af013907ae0f881eb198531ce639816902be318a639cc7302b6327aa46c0cf01ae311aa42c3b506613106a428c4102ce31caa42c1692909522e0068059013952269f78108a90f01ec05f548582d630ca719c36d1c65520e63d84f918f1520631692aaa8ff0af4a3ec16f28f71cec3bb4bab974a155c5d5547782263384254541381de042a487c5190a3e243aa02d11f0eb54fbe00a809ca3ab04a40894c91807200d4648514b8ca6197c28d851d092a124c1ed834a9a5334dc69486a919f139be05883f69cdb146428f82050395399e685844f1a51393e28c851d065d38ce28d851d08ea0d32702cd291a3213e465f432d87520dc41964d2182820432687c37101c60eac21c4c93904e440415e4c5f8a32146c02f805d0b152536625816718fd250e0ee825c8e3f038ca0240458e3e011248bc5830c5d243e10181ca91ff19e4291828e91eb343c69084631925040608082908e43146428d807100de162a386c0e5086d1bd634086f48ad317b4343918487cf0dbc1f34043806a010c702454b8e4212a22a4c5a70b5e098229cc1b9050514b609f93ee891b04fc23e836d09850f9e0ff91d483931aa4291894c808f0c4c1974043807239b40238043006e390401c8e6d229639ec0e48e71091a01c40398369023e399c00d80ed03ba37cc1f3844f11fe1aa4a098e4e891b072473880391cda) (ReplayFast.packedGroup 6 0x14fc14c86aca5e7177413b86050c6218d4977969106f202e421852ef80d602bc9524d1d8bba1a04a904bc597c65884584969d05de59044e992ef25e657c435384bd0d1a1b4c336969b10362f1421e849f0ff6133c68e52f38cda5a5a977c66d25e6181c3508bdf0b921b7440d92ef176d5a76b2086d30c2a119ab20c2f117c92f1640d87c7103a47dc5e28bc70a7e0a64b20569b8cda591aabdc5f52af55a5e1768ac51586172436e881d103647dc3e39696aaeb104c8e947adaaea1eb2b4cd2790e26494ab4bd5c5053214fab4ac2df10255a4e3d9969184b607fc952568f85c64baa9d9c20f2765598609e811eab9f176cb304d05887a56ac4144467a40a1a3433686a717be2f74a7791c10a2e12f45db843d093e34143fb89d30f5e13a4233833716d9513e33685632b9d50ce2b1944f28655a36a09810b05020b2a9a4c75b05214af61c092bca52f19b494b52d583a614fa682c49f087a1a3433682ef2692341496a568b8d0e473ab44c7a508a959d61659475282659d2b43c5ed232d5a1613b8864ad0753dc0ac5573882655cab40c51b0b0e34dab3fc5c704d64dcc680cd012479576e21e95daacfb099c154830aacf7073488656799a420c1a56ec1c526e61f2414a4a1d943a1c4456e4c938bf2324ab3bc211038a0b04a028294aacb0ff4ab25675839a594e0e282e11d65149e10885d3038a0a543b087970e96149cb29923d0aaa2f7413390a8a39b09dc8e656738296443cb38d47b02e5502e13b86050c6a0ea41cf8537281655dab37c68b243959b60ad8f08a7bf0bd42fd821327bd59aea7b81509927052c17b8c9323094876336843d093e1c9490e566984d650bab33c5630a2a1a1c368866d105620a43cb87c72b9e1fea379c5dd0de5599688f87c2acc7209c880943cacc315b4318565f8bfa0e043ef55bfab7e0a42b2ec7050e0e1834276565b81720682a6ac5d70bf65352b2cc5d729a9595e40d87a108a94f469e886dc864f0c9c18d56558bf21be2b29c55926e559462f991a8ac9f0bd49cf564d8bae4a1ab25c213058159262b18c04ac8f0b7c37052ef8d16127c21e87ab0f8e119c9778818ac8b029472c5643a64650aab20c66d2b2257145e25581838e55fcac0563f83f609f2b1ecbdf0a7e2f723dfc8290f7d14c63408530ac77025c6d65639aa2a567431a56378bba1bb2ab0c2112ac14f962fc838127c904eeae5877281db04ec0765635868e1a943049472ac6717ec97556318e222f6aa90c5ff2a41367e2b48d9f2b6954862b69521222958be05c825aac5b3c3c872844f219918ce30184130c6558a63689628abc71b4c88095e2ac5702e475855e9882657a4ad256278ee6589ab14d3e10c8a1fec8fd9627905251329f0c5a127c158962f694d4ac4706840ce8083017d588626790baac3f18148e2561d86e6131ab0dc64d09315866249849108860d2ab0bd487033553b6a768864ac2b1b5c30791c4ac271a0429b5611820a3b92b07c10520fe58366908f0eac173f8c78781671bb958262738706ac0f052c9db5605858e170aaf1d5e30ff1580e2b68632ab4b177c20995a4ac03104c1c283be8e5f1cbc08955ff89d235caafed4f72b6535b60b68d6cabf70d14a3955f98c0e1532afbc373066557c6351860f2be11ef63ee87bcabeb1a04af9c5e10a6d57c6273870aabdf00c40178536abdb016401055a9887a56a29b4c51726d1576e24f88192bb61142af5c765104157a6a0d83f4902719cc40955e786ce475a8e1c4df2385579633986cf087a56aaaf1c5a10575204e21e8812abc301c421955df8cfe55daa73c31f29cd577630883f6abb7155418e9114abb30d7c8eb51c38822470aaebc69d0a99575632786570d8d574e2f1950caba30e043f148138d32204aae7c6ab089250caae6c03f0082154aae5c68d089514fe2f5855b0d1214faae4d28504c1571e2f19114ab8b156c34486acab87178c29955ab8a2e56aa9f7c06927dd5706079810a9a6b007400f8d34ab7f1e943b155bda3ee2002addc7a50fed56e628b85f50fc556de00f83272aed20663368818ab2319b4ac85347887a4d1a3c6c78d0ec556d618f943290331a2c40c47f58fea187aad9d3f302b156c6038806f0b2156be2e681c50ac634342934ecb9d9656746a854358bde158c2e3831f080250cca1a8618ab5b0c7422c55ab8d2a1fea997c7530fba091c30d81d1265d56a624f845498471834611444b8cda112aad3c13323ad308e1c28c22ab4b0e141e055a3812e17641184ee19dc236ec0b38fbea57b17643f14c2d82da3efa613c1d32579308e20883f6983330b460c855918450ede2b18c26874b0e941db85c2ab43527404e559f8e4a1f0a8e1c3852385567607080a0ab37169c2da83baab3317c430d5597aaee55fc195519d80324672acad49d24a9564e02a879b08110c4e33f856f25da14c429a83690626178c19555918d16127c357434580820d14010558f81c6491a615c55718551f363e687e8ab1b097412d861125094b062db85bb0b824b02ac5c55b182d56269f98152ab0f00f401d81a0a3c309748f08264a2d31a042f0957f22c245b48b4558584fe554c16855838106096aac0c58f0a6151c6a38858f222915160fc854522d155feabb807306ea071c29852bd8d1217ac2ad853f257a1ab2abec5cd046143e629890f90a6d535e33694d6aaf7)) (q (ReplayFast.packedGroup 6 0x175cabf4cdd82223d2a58bc0712d6d190e3219620901f06dc0f0475d82963e52321c75d087a190cb6e94310da60abc16b95cf2b961d943b9880f1a364c2c5548b17192f183c8fa475d8eba19b4369964710364ccc64b849f2785325eb7296dc8ebb50c435396df2dc650c464b875d1781325eb6f96dd1a5a145c28a94310d4e5b9c24f8d270a0649f497a8be72a5e01bc0a2813f03be33dc64b829d19b954bea9784c306f64a2ab73d6df2dba145cb72d431240a2eeab71c13b097a129c69356e1899e4392b6fc6d30cda1a34392875b2b9d5b76a188a0517861d7624f875cadb710f45e155ef8bc257bab6cd1e905815b5e2b68532a8f7052c985947b21dd5b5638c90fea61301b498456b780d210caa18d621286254ee35184d90e0d50c6a188a050cda54ecb5b8c02aa77281433682d72b9e1d6c3b2911f101e346ca9d8abf0aaa5af2985c2ef261550c65029431180619b4b5bd6472d6e206aa18d4312c4304ec253875d8cda1a3415795cf0eba1abaad7c5ef08061862a18ca0517fa19b4ad78b4d2c421784a188beeac43281433695af169a573ca18876517de203c34096212a7556be264919525860b4c5f78a5f055e56bab69c31d0aaa4a2ab04c6a32c114f0e34682af05b24f0c35756218aaa156cb108bf68e07136438156d186d65862b5fc6a52d7d5b3e5c584a317095b36201861ead9710142e5861ead9317b430c56c78bf24af2b01c5ff2c054f4640388050e1e43c49e8535f8c064d7aa3bc12d28ed57462ea95d0980b19bca9d4a05980a281451d4c0585ae3012a29c66b28a55b1620184051661281650282f105aa4232b61d3df15415b062fc9108a877106ca1d56ab807a045c914551f93ba04445e0520388364732502c2d32a3e2814b559202ad77128c27d56ab904e440416996baaaab1094b55511b812e176488d551f8d1a19a4b1e52f38ab6200251fc5dd2259281633782d305e21a34b1387c70ebe4f7ca8f82af2a760a3c2aa81bf140a460c17892f3147e555452052f3a5e607145d14a05837e1774b5e853114095afe1a38498aaeb180caba56bd8bba1ecab58c2112d615aeea938a5cad734fb418556b78ebe573ab33c5f92309573e33695ceac7b0bc4a8e92372c7a599ab5acee51d5e057c0b58e9b27d2357ab59d6ad06195ac62f69528ad5f1a94305854ead5b01ac03482b4ad57177c8e656a98a1a544c28756a782ca3642b52c4250c6d1f9628b87e5104554ce26d95330a2212bc905433f8ae61a942ff833f0a995a8e16d8a5cad4309dc1844b17962e272a3dfc2fd0f7d4e061359380808b09b40225431ab6a50c4aaa569780d25a5ab4fd35d0a89576e33695daad3b0b84107826b2b455a6e15782a2a89f1f1c3368515289d59d610982db012e09ac15d87192af9599ea8e92eaac7b20542cf911f23e5502e336940aa89f513c3fd544b8c16512ab10c6a51f192c5e1579590943b287458b560f8e264c02ae7c2af2b53041416b8290aaaf555c3e292969417180ca76400f801e282aac1c0f7024522d645a82baaaff0b74ab055378bfe573aa19c66d063e50ca3dfd38f0f561efa9f0c5ed2a6d4e6e3af828e8a8b19b4ad4413b827615143ff93e08ecf145c0e982f90ecd45a62d3940107860dc421b4a0b80b604222a2c54517c91bd6034827c8a8b4f8409d82e92d1a1a9c505960f0a8a294c55982e1020a0bec76e454585d251d437a86d9042e471c9508281099a178434095772afe14641d185c30c1645a42a295832735583e09d960f14170ba4a3a85dd0dde44d488c864f039a085c165941314160bec846901305163bca505ca0b15820414b3a560f97b62f7caa58a52a96b14549919300a8170abc172939886830d0418d53e1899e0abcb07539b8bc657bcac095b700ba008296ec1051de5487601e803b033142d6018802b07852f169cd881a82772f1409d86810a322c2434686d3216a481496e8bdd243a2eda96ec6d50d465824ae089d302aa0414177814b1d2142d6a058be49f1b4454a5a92dc82772c24346940b02761b4c33686a727c23e3425e8be517b65a6c5db92050a2a158c3fc849f0b0e1f3c40390b52c7a0a64358521d820a145c90e4f8da7c2502c09d8b090d4e2f945ed92050d46158c2c3960902aa274c177814b1f19502e584940b2a3f0b4c602540b978a44d458493e105e215a4b338bdaa7c304ec5ef52f3acc615a27fec10515b9301615782f10d0e1b4cb1393e12b95119e16d952682772c2430a86d308ce04ec5f245278c8e315209dcbc50bba2c2436a866d05e204ec340913525860b4c26682af180a1464a05413b96120bc43438bc50a4e3ff409d92f32c413ff658482f10d0e1a9c5e285270bba0abc09d82770c0a1ecc31a94450846528c5ed8a53038a3ff29a4c5590ba62b72602cc050ee650f43f78a0a980b1d7c9cc4a61842254a209dc2af027630145308ac1287a47e60e98773244e0a8209dc2af0da614548fc943d05aa04ea8fcca6323f2282a293d20517ca2f1429386812586547c26645278a4e4d24b4dc43d176d347641491848a4f1a945e285271a3a2f6c52987111681149e5e285270d02547c96145278cda2f1458485dd0a4d5a5e08b96228a4f2f6c16b81050a4e294a9a4cb090d0e1b4c3368bdb055e145416b81050e4a4d22b10c9d302aa13340a58f88aa43156c34687d10f8e) (q (ReplayFast.packedGroup 6 0xb6c1738b2aaf534dccb32943c916f5e0c45b57a781c2529c04d51eda3da5e960b3815d18c55e8e1048768af4316c42d483010c695e7e2d885a924255e3ebc7979b85c633ca733c5b10b5218d2644c5b90b520efc68c8c531a165e6c7338c88af3b516c400579b87262cf2af6c51f0a3a0184af65269a4d21ab28f6d1ed18cd5e660fd90f2af2f194c32586c4af2b07cc06a8270af274414a158a2498572eb42ac8bb2984330ac6105791af1e29cc16a8cc6af1f30840e28a72970717ac2f78b82af1b0efc269578b999e33e41448c88ae8b146428d958b80da01ac2c54c298a361474ba24c1f8a36307c2b185571851307e28c851b2b16307abc4c61719cd5e1e0e28a70af0b071466757838cf208440e2923d243e0a3abc0c6c506f64962666c0f519995dfe1bb8436aef35de45f0567f841e59fa9c3c4b1270d5df60828bb4aef72ec45d98563174d5de609d8b9ea41f0ddc9075777a03e419c1128ddeaeeb478c8cd9650aee73e946c882251f655dc609d8be08ea33bb4858844f21491d1e3a38750aedf3f8c87284f921c15db608281c51d755ca68309019044a3752aebd5d71bb95c6e016802b005e3aec6ce81671f4923be09d88eeae0f136cb1153b9899e134c21293b8a99b0dd4a664bc5978a48daaf5c5830b0a01d2aebcfe302ce057478781071f3152c62d394b0a6cb10441f952658cd25c6a86dd0e321b60f2473c51d98c06010401d838523b12036932880c9b6717e4b834da18aae2c32220c36d06ee0fc221fc4dd24f907062b895d6812b0b9499595eb052902466d08db303fa0762001c1052e9e207c39d8173012202540b7881b0f4220743cb86730baa0c7cb94936525c6116c0f88367038210fc220813700055dae2d18232902308d4408576989ca0672a63c041298d42d62e085af21695d9e0828f10aad7477cab5824a99f717dc67d463b85ba084417a85fb0c755d96103827cad1f175cb4757638bae0b9c91b553d85ca51a2409c2f1102536e60b38db8a66302ec95c93309cbb05ec72e517585da45d468d82a104ce0b4ca9e55dd870a57723fac5cb0be209ac3fa95a2ace30414b3882c08a6315b429848b58cea22d2bb0c691230945c634a9170aebf447c68d5629887a1a44b1451f98d2e47e29eed43d2206599a29cc51b0d4a0d1c30496bf0cca154ca0e85388ed3146c28c858c8c774f748c2863b0ed15d7616e9526aeb70bc4a9a57598b9248daa26c6932899169628a85d10702169267dc2ed1a36074c67d8246aeaf50f48fd882122095d5613f821b05a10a5e33a82e12522041440d875f052d05c60b89104a2e317d48b857538bda51a2ba8c67b020a0a529d5c10b28264eaaba7c5d5269d5d360ce808303415d2e20a8e6e933f190c4cf54d18bea53429e1c38527855d2632189a09647190c59151d38c02474a8b9c68b22e55d1e2ff9472ae8b0dbc1a55743899e43a2a8dc5b70bbe01fc92a951aa4df0bcc9375741822211aab9fc5c107755cf6a4e809aa58b190c59252b58d164b12934d2b524d1551e2b185f104d64632a29c68728a54c165028aeaa5c3127c18f877b25c24c12a29d54728a55cee87886faae730bec9755737940a2bdab9ac60307e11c9e393840eae67136c2475731812e3772b07c4a702754efeb0791e2a1731a1cb4593bf28a539ce85c81831ce54e9624e93a4ae5f0844160563d85ba58f2541c2f1150508862d182208f77025c52d479f8f3e1eea206c1a508194f8e36885f907024f8a3d6c7ad08d933463688cd123e54b5e16f814b25ad5cb62ab89f2831f04440c7572b8aae4322b94d1d10f2648dab93c27d06155c96349963ca8ab1824a2a5723807200dcb285721a56a1deab8fc647226d5c7623c84bcae371a242e4855b28c114fe2e4853f28b61b72b8cc4e10e0d5c5e4cb826b13012eae2f785f1152d2e865d08baa983b156c2ab8c1cae2b205487886fca3ff19fc8ff439d8af618da110c221073947fe300869b23fd5c4e0c18e74ae230db41a651ff8bb615eca56923f0a5e18bc8ff86c2a9670de4a59570f9cf205fc7ac570d8c1a47d2b85c4030b9213ec40b86dcae1318048fa57078d0e1be2b82d0f1239d5c0e33d87f8ae030de495556ff8e1e1b8ab7ec3f107ea02e427756fb83f606dc12681d8adf31e441ea407780ee029ab7bc12102361a7ca0e56f58cfa1bb2b79cfd51fbe113c75756f185020b42b77c019002e565a894c0970bb244a2b44d6890ec55bb604f9571043a0b3a9bcc01526f15bae04b8db6add30b8468656e789460ffa9cdd10505c607149cd881aa60f085c98356e5837e15548c1478d8f1a0a42a97c5df2a5d5a068c181f90a9d591e28c9680ac3f1b64b0f55b78ce6591a616c167185956162f195b6a98b086cac2407980f25312a10c05b2841580e2ed9602accf1a44b3353658cee4d92b28c68f2ca158062ef9600a3a319dc8e853738ba64dcab71d14500ea00ec1f947fb8cde1feaa70c67529c134362e99373038a3432b6fc5df0c615b762ac8c1aad6f588c06e81a09b27364c7f051f9a3f2346ab10c015017d57e61778998a9e70de4a7955cf86ee10c2ae5c70721ea191c2d390fcaa9b1804aa69288aaff1a84afc5467884a0f041de9401070e52f4a33473d90ca13b20c6c1a902961f6439e818caa5f109431a543185da204a1e5c1d307954f0e20983f099ef) (ReplayFast.packedGroup 6 0x342ca968d0b0a321474a5e81ca83d7194c3258cc283970cb40f181f70a32147c0e58c0903d50cb60fb8d0b1a5e32fc28c851d065a1e6ca428141195a31223cdc32d1a1634bc28c851d18f60cc41da8da1189110260bb92b0865b102468585190a3a1e6c1988d0b1a5e0cb465f84f9076a059c623479b997e102427c81f71a1634bc19685190a3a520ca4281411952057462344099a16146428e8d151a1634bc1968cbf18b634bc685832d0f6e07dc48a8cc7081231a465f8137055231c4642890f18a601543cd815d18ae31dc8a78ca498af0cb462b8141020e32d262bc3c718f2318c20783c90c2e315c6418c6f19230374a844c8599fe342a638cd2f1a16146428e8da1290a314a204cc69197e04dc1548d0b065a146428e8e4f066201c41da948d121e01543cd8409188e05740b38ca8921f009c011890e98d330246694c5b818a316ca46807b2971245648a8c69189d24566858cff1a5d07de6858d2f0a3214740fb8c71122a521462749159a1634bc0fb8c710ca6192c3638cbf19e20cb43db85190a3a0cc4023838f076a31146248c47187e00e435484f901ae24548958c33004a39b248acc4500723124329865f092a30d4231891523ad07de28c851f03c632140fb81f103963312642c1e30a36147c67a81e903ba336a638cc7118d332fc685816702ba32146348cb298e332fc6858c9102ce05746388c691939324664c8cbf0ca6192c3638cf11a1634bc19687b71b42324463d8e4f00e232b6083815d1959324665f80cf0046342c28c86a902ba011c19685190a3a393c1988071071e32a47368039192244ac63b4e6d8a32146c02a879b081e2fcc2ab8bea995331e40838ca89b43059c65f4c99997e342c697832d1932059ca414cc7998e342a64cccbf1a1634bc1968e4f00e2041c0ae8c989a6f10a4ba2490f9876243c61f4c7f995e056c63f4d298cf22b72669c039006e334a678c137026a33c262dc0d718b5349607594769a2b0e3c1984d098a32146c316925888b310f422c4cff8a321474a424cdf9a522fe466bcd372f123462663c519008d330e3628c8d8b6214642d4851b0b0e5e8c31a4c89a67e1252634c0ef1c9e317e0388108985f194c32f803d00821252612c3af09a9307e2d4864b0dd9306e07183af014112a6254960f0955305e0fd825121e52b3e03d925494d709945678260923317b42f98a6a913715642ab8bf88e431c8467c8d090532146c28f89191135258630d918b2eb1246639089611a6e16c42dd85190a36246412e82770b0e2b4632985190a36192cbc086c2959f146c28f81fb03b929a6534803f0b6216ec9088a698cc229a2538c14b13bd258639086530b52192c2aa87b30d86307a48cc51b0a3e22de0ff81dc9137078466f47218e4234dc60487210b6214642d4851b12c2226c45b8631184a074c4878c17198522de44d8961159e0aa42dd86610a36099c16488b7184a2c9434b85f705da55ba45bc20718be051415a8661159e16ec16482670c9616a487e8721055216c428c862f04f6015c1bb920b12aa25bc43a82e3116d226e4b08ad10cc22b3c2dd82c9040e099c32585a921fa317c0a282a90a324e8c48c82b51136306c59282d92f0629c244dc64b0b522b3c87e8c5f0e4216c431787b304f6015c1bb889b22652b464b0864b0b522b3c87e8c090e4216c428c851f0c62307c6178ad1056232340e58b2505b2305c66349618a32192c2d48acf21fa25842dd86610a360b2463482d91b422c82634ccff159f1c8469b8c0919120c04390979f159e337cbc28d08985f25846174acf8a32146c5678ad10aae2b2a62fc7210ca6192c3608c6918bd32262d885bb191132362d885bb0cc24a84644c30104b931a628f85190e4216a42d8863104f2072c330979f0b760b2432586ef2f65317e69b8c1f983e146428d8bf92dba30923dbc7b706ce0d9468a47b78f6e3492196c5190a3a0cb2610c5cf0ce253649804c098a36147c9f54a6991ca4e2a4b0c5190a363082472c14d029e4662390d7af0d7e146428d88e525560de453489610a26317cba2820b0e42445c2dc85bb0cc216a460482eb05a2491cbc64c09af5e146428d88e525560de462f974504161c8488b8a690d7e192c9448d21014232224b0ce6d0b52192c87e8961181233fa60bd7871835302628c978e92c316ec33082c892331464bc88b2a91cb5ebc35f85a90c963024a4088e5056609ecbd0942691cb194c2d885b90cbe146c01e803b008225841fa849511ca479448c4c1183a62eb2604d7af0b0629a435f851b0a3e082c0ee85b10b5218d48968c291812304428d803d12c2226c8a581d31232335c646846319a53046bd78c090b0629a42d885a90c6a10b428d851f041607748ac913312be226448281d3020a31a2604c5b10a36147c10581dd0b760972534c5b1182e16ec28d851f0416077412e97010a3230242aa82a90cc216a4325830121fa0b24534867918225e6c68654818a32146ca405701ae02305aa40c37929015c0628d851f041607742d885bb0a320974bda82772e015e1611e8ce6a84f43f4a134c179cda305c736851b0a3e082c0ee851919be333c0e997b11595305e28c851b182e5e1453657b5af5e1afc70257b399fe5e3ebc78cceaf63071450857af8a361464105858d2f5b01c415a57ab967a2d5c3218ae499e75eac6798a72af57))))) (q (q (q (ReplayFast.packedGroup 6 0xba410f86d50ba600ac0178031038a310c7fc8ccf06fe51b41df489d9b16083c44e923d05ea47ac3a24ce78cd600bc6738ff30a461ab2747c8531cdb084ca944e1b805e00c4ae14db188961bec4284da7820a15126d0c40521c1362e22588808fc70b8c2ea8515038a368487d9105103a1d2c6c587e29b431e0440d91049b170e4411948cb8d2251a20e0c5ff0381229e2ed802f00625b5a451c44b11021bec413870f220a217a225c85f11461a4c45382e308960e3c47588a31b16232c28a8d01038a441440d88150ebe34226c5c8a70bae0b8c47586732ea6228a225c8a711d619cc4518693089624a46aad1cf12431c4ca16444b914e00c4225879511d6018c030806500ce230c42f8cd11241342e2f682fd2a71334618f8d009197112c4658949119219fc6c548cb914e1b6c22580310f2a015c2ef88c4914f229c43688cb129e318e475802d005e5db2465c8a7089619fc6c588cb10da342c47548a7914e23ac2258c170cfa0ba487e85e518c6369c68588c498c7229c225867d05d243f42f288eb005a00ac0188c63063e041476f8d5502d63a92631c02d005e443442b48a798c6229a656c67b0ba63ff2631c44b1b62318c656886d28ca21a2656c8eb195a19dc28a88a30d2600b401782111c360b540e28cd11b4211347594e1b91d6112c01780310cfa43f437785e511920b540e2831f200932b62258cf1182e19f4377894898c736c445182f108960b4c42f952723f620b46318cf1182e252465691ab128d318e16988a305e223ac2258c6312c6015c2ef88cb063e3682631c92918c65af26d8c85f11465d6c45182f12cc5369e4368c1710c5368643695272cca43ea6cbc6932c79362e01780310bc614da6a8c5ed0c3534562ee96f49a1700b40158105012e357a684c67b0da21a4c392844d05293406882879321f533fe0e8887c99eb099c8bb4cf18062253c3ca896299df5bfc3f54cc382ba056c6af4cad8ae25af244fc2172a55112e44f892f0cd2330c6418cc31146227c49786690d0e1b44031803100ca33c440d87c7056a32b447982af05c6112c3574cad99e2205487888a3125e00bc0188cf50a66176c6568cfe88971d7c157844b0522113c6774cffad1623e267accf110361f1c44f892f0cd2228c3438555055e1ab2455c8f30c8622aa678c89f1986175c9a8892e9987216c656c89f125e313e99588e1903622ce3af940a913f217c44f89691986232c45188b310522382459c89f120225a43e388b305a61d7c3368c49273122ce44f890112d2330c4658c4f1166228c343866d005e00c4950864f1892301435785552c1e14d4aaa8cac989f0adc62748e1805600c4b458db312c658044704cdb8d26334244fcc17123e336c497802d005e594c082889e99b724bc16988eb0cd6174c0828add0aaa158cb5e89289987330c66d8cf519e21c444354cf199b60c7c031802d005e00c40328cf10c86214c17482b5055e3b5c7ff828b20d533c666d831f00c6019415a802f00620abc6784cf59986336c60b806300ca252c15a8863055e00b40158097020a353a678c1c51ffd339e015802f00623ffc6d8822520a1336e47e889f9146281444f8c1711e60ba442d92a12a96193c37788f8999b00b40188ccd063e041477c4ccd805a00ac4318cc7812e04146ad4cc5863e071480a4cc3920231240328063056a00b40828eda996709848af825a995b253c2b18962995309dc8bb48ff91fe43ea652d0f12d1532762fc94689933156c4a34c858cd20a2c144926899070abc9cd4c7b8bb614da63cc515244931de0e28d9698e33aa46c581611ed131be0c28f2e98d33d8c70d8f289147228c89d893a98c71554bd44c5d863e025c6d34c5b80c600b401880671a6243a4b16915b0985315e6a88ea102ba3a3a622c1351db1228e6228c5711d520de0318007023e00b401588a3106e127c0888e811aca058478c4c57925e190c4534c4f8c8622ca623c8ab182e22ca622cc450e12311c9c94c4d855e24ba623c0650c1e085c0048c4704ca48140ee4c49855e25a2623c00723b531164b58905055e019403182b50cda0414622802d0056353c6238ed2988b0b4c1748c4512d9311e0b58e9e988b21c42eb8bc4988714543ef8745247930fe9b982d51a0130f6200972a98775c8440c4c35863e43ea618c71110e1305e34095ee8ef31de4a1e4acf81ba58fa48ac14d05024e2a3cdc06b00de540a29dd5952a5d0fe6343867327a21ab20cbc6530cbe065c24a41f78b6216a4af58630832f0dac8a5405380a6072c06780c903ee1e6ca468c310a3e305c6278c3d121e3114187853b032e30d46218c3701d605e448a8acf06760fe48ea4acf921e311422e8463189a31242838377028612fa48ac79b019e065c61a8053291a032461881f7182e30f428f8c4f121e311429d8c43186e05e448a81cb061e00ec0628c33159e118c6248377241a4e8c61f82891875310ea858c4c959f53040744197819e1e6c0fb948d0a3e313c0648c31182e30f44878c450a76245401d8ccd032d24560e585190a3600bc4a385231875065e067879b186e07dc9d1879b019e07dc0648c31182e30f461d81cb291a147c6278523121e311429d85190a36310c0be89e9032e31323cdc0c90f363172487c3df0f6f146c28e94068f372b3c0fb451f86f23422196c30f067107de06a8ce68397) (ReplayFast.packedGroup 6 0x1f7430f861b080a155470d88ce889b088c225889904d621c2031c00b0446001c4b6844b1132018c030802b00620194033844d119e10441c283bf10e2178c171820f220a550c4aa444d80ae001c111844b00c200ac032827d2c7621c21c8c0571251001e003869b0d420e4402b8675089622044948c4d125e309c4924007abfe138c41f890b00c6001c08f844b11020be466e4391801624d2143d43d038a447c36f4057850e002c02b85df0b4e00c43ca82230896018c030800900ca019c0ec887d153e22644b6887112aa233c3f1895e850f0a1c169800b04460e444b6896b10e24f1448285d7055e04145e243918722019403182b500163154a7786470cae194c22688870fca133c62d47e580ce018c26188fd28c6239a226cc550cae191c300800b000e0014017803123ea054c16885af0b8214dc9dc90b5118633344754391850e002c1754287850e002c02b85a704460e442268a9f12d9113611182e308991f8e367820f0bee1f8a1c8c00b00ae169c1118391089b2a7c438439180ca002c02b85a700621e54111806300c2019c1c88a9f12a90e460179138850f00bc00582230896018c003800900ca0a1c4b5886b12d20b8c33a81d9056a0e444a581c51e6a047cb04811a8723002c4b486cf08962244016802f0062176c453853311fa25642aa869703a61f94818844d1d7d0a1e0328063056a0a1c0328063056a0abc8374287850e0e42443c8ef1281218e1098cfa906f20dc64c48398cf24d9a005c8390e161a6c33e87ff0016305c36a8063000e00240328067246a4d2c90287050b1616c4360828322b612fa41cc00b00c6019c263892f001623bc016883911d5215e2b1967e907304142538f088e17088c49d400b8446002c49d422783a645c2005c227246a20e411394e3182e088c030800b00ca019c3858905117a23e434d926310ae234c21988f70696162c2008557270e434c19b88e68e1720e411394e30446112c030806510c62264467896710e209f4135870a90c7089c34d926311b2019460b8067044e1a6c42b858b00c2538c9318433107200c44618929124a0c7c61e4857a4c6112c004800b00ce181c4434839982e247a113cc17044e252c111806500c601840338c1712aa1ffc45542279b16089c497470b805600c462e422791d6088c113870b10ae30c4467470b8446305c016803100ca019c2c889670ac61c2c43188388e1700b44804227982e089c18f88b1063e00b4018806500ce164438584d925ea20dc41cc1051df520de2b1855912ad1c2e03280670b220c7c031802d0062130c3858563020a228c489470b863e3252113c8f3106e01940338c170b22112c030802d000a1a8c27184d9017e1c2c45f88c9044e22e4b0485631be2029441c48bf8b6a169c015803109920f0a41bc06500ce305c4798591005a20dc48988bf0ac6240608284c91e1920de03380630986019460b88f30b22127c48092890c8e019c03184c3000e00143ff81592e32190c41b4901805a232411385631e0d23ce42b88c2916323ac031802d0062019c38184c312160414451c49f1ded22762ee86010c61221e97a84d9069251ca431c223119e0c7c482485f8ba6310a42dc2db038a5b54a1e485789924852113c1051179088e113885f0446362c2fd8863110e21ac44e885705d23a3a42bc67d006243f484785e510ae0c7c42d489d913a217c113888710d619f46c5822310c621a42e385fb005a00ac01882d3051643f46af8efd0bca148c42b8db10726462244ec02d005600bc75d8d9d113a05b4804489d913a217a443cd8b0446221c42f8863038a251a443c0610446112c032827d10be00b401788a31ff23b44145905505d2221c82c48a39b16088c42f886300c2112c032827d005e41c2431c0610896019413e8c17005a00ac4a4886304d6214e7688dad02ce3eca113c85f182e088c6c5844b00c60184015802f00ca1a9c15a827d10a60ba4113894910c609ac157904f1fe608a46d242278446362c33588a32a92019403186a7056a00ac0178869038a0abc7fd82271b29228e03082230896019413e8d8b0df620a43e380630d4e0ad417d8687285e21a41578ce690a7088c6c588a305f6281445888532cd2311a42fc8f310be088c2258061005e019413e8ff891e7228c111896311e6362a42fc8a30446258c6c5885f11e709ac436485f914600b4015885f1da236b4436822920aa0a2482988f31201217e03082230896019413e437f851236ba111c8a3005a00ac42f837f04465c6c1128901020a357a111c37f10be362c451802b0446253c1128dbf05d2071462382f51b91253e42f837f128f088c0179009113b0ba4015802f1b3a00b475d8007000a05840ac8f72844700ac0178222850f00b40178285050e3aea1c8c02d005e40041458eda86ff0dfc170885e86ff362c42f820f0c2a228c1bf839119e2253c453889d12b523ce016810506023b4244ec8a312d21a1c2fd8c4905f655b21c8cc6310bd0dfe42f802d005e00c460b837f28ca1bbc67e90091dca423c33381c50da2252c47982890d0e113c22693cc86ff362c2fd885f041e305c45182e906fe311c17a943d0eea4f7c3a986870d1e091c4a58cff128d0dfe3688d8b0bf6217c10782e9005600bc01885d306fe22740e28c431b3a0e4480b437f88960024002885f0da2362c2fd820f0bba)) (q (ReplayFast.packedGroup 6 0xe4e200839291a71b6498348cf842230fa464c66d268d231e1c2974a8a7f19a429f48c585da47e2435c67b2b5121a616a886a8cd719ac434432d86aa0cb2016c36d0059230e1288ace917f1a6cb8c434188860d0245ec5ed175501de0638076917305040a186c891631b3ca7048ab8bbe519a453c6cf2969228e3379348913316d48b4489385b659ca448c3852bd1223e2d792c09113393c8a948878d4a5152440c2db28f521f6b0796ce90ef1b44b6348718cf23432436c67b273121ae33c967690d31a1c9ec48518cde5522424c42b27ed20fe07791da90730b84846430584020c1241bcfe5217e060c73c47e78e1e4404a15859905751f9616f930a8fc7074444f47e18cf64ea23c7cf551cea05fc7f1476982f638023a7c1791ea91d1e323864d09291cae09b81350d5d1c660c181811c051c2e73c912f1eb11b7e41296008a3b55d420983850c06147428d81cb29760c741fa941b2c01162e002957510ca08242098603070a3ac41f894ed01ba0dbc8a2864b0cbe194c3b484b71dea124a2bac0f528ae4ae22b9c3ef07d6170a296c479263111f623e960f17c212744e8447d938626fc25189c688cb04f408d8121091650721e1c8af07de53a218cc3c307820dc406f84368017177c0e0887d0a361924868946b00165bec18c946c88b715d48544453800a44ca19cd243018202f421b8431010a181490d40a9800a52ca000c72b0f0602a40008338889b00140fe813d18125bdc01f819f089a07640ee915f0d3a507408f848909061994a2582830aee085c9aa444d981204f40fe801b0372543c08f84830cc9112e107826b0fce1d1cad143d180da01ac2c743cf8bca19f4364830121f90e56343868f17e50e4e1c085ef07990e46120823f20790a367228e3d047a396a121c5cd041e09ac11640f7974e071433c85d304220b5407b937315ba1f0c3e5911f0e9e0b040b0823281ef03dc5d385d3176a0adcbc982d50422071433c85d3103a206c40a874b0ebe447c119829502c20b0207bc55505aa08445d381c50cf21c8436a80f72ef630ac2ee85ff0c62099c13c923d039e1d243a2875f223e565414a82c102c2367207bc6d50aaa0b5410886d3174e07142e9867d01ee090c342869f0d3a2e245d6855717625af45538d1b05da30442fb87750ee60a9c8fb8c7908ca46a2121c6d30cf2145439086df0d82199488f843b1a361c9455386970d322eb45c4860b08e2153207bc2d5174e07142e9865701ee1b7cbaf8aa681ef00142aa82d504220adc5d381c50ba6195c32782432d7a2ec4bbd8557175a1b7c36186c10c16153c2a6911f05660db40eb943d058245441419569029202bc07b819884872e9c33c8bb50486320c5d942438aaa19e432b864f0d860aa49cd423b800a197490391c484730abc41c42219dca059c6df41db803200740ac411381be4fe205fc12d0225024633e85550aae1b0434e8b0c80cf172c3c5874b044255f2032c45b0c7a114a030c21704b9015e0028075241a082436140318bb615eca86402f800a00f4919402d88fa14b400e834c805742b46e183932149002e2ef85ff084615cc3174009ab3a0c22003c20f05b6568c38c8d1a800b0244385800b089600b40178391240a015c004802b000a224c43b88890b92001c44886891e2632148104009805e00c429a954f0a65001602b800900ca112c385920503b6018400240578e16481402b800900620194033858b0b1e2a7c2d395de80c34304122904c80571c2c90283910122015c41b8061000e25642ab894a800f1c2c00380570055018646385571189001600280610896001c05f8e5f00120194225870b240a076c0028061000e02fc016802f1c7e38c46f8823d05160a247238e5706023932015c061005600c4033934b153e169c2da83c50786141421b40918122001c46c409180c2019c02b8007071e10cc225802b005e0194048888f080209f4b948850812308e42ec820f04860e0438580570016024420089630d9e441440e95b925ea255a048c06100ae112c032827d00ce001c1c78433000a02fc015828d04d608ec11280911a7d0a362ec820f00c2015c225806504fa17f41c08067000e0e3c219800b005a00bc6728ecd1fee338c146828b0fc24af43f5881d0c3e48dc4b1424380c2015c225806504fa17f40338007071e10cc016802f00620f4412180a5012208e410783cf19ca416c7668ff719c60a2c95e881d072908e602b800b10d208e443643d180ae10044944395805e01840338057000e0e3c2198ff7005a3b34146870b00160e5482f92371092138426543cf805e0904112900c8123112c016802b001200bc6ab8d9b1b520a2411f80908487018402b844b00ca09f42fe838100ce001c1c78433000a02fc005802d005600bc0188e651a7e38bc6f48e4307a20e54112828b051a1e3c9b1886c8477015c00589630cea1b3c2fe806100ce001c1c78433000a112c05f802f199638bc93c881d2ba2090c80642398b961b3c33a86dd0802172c2fe838100c2019c02b8007071e10cc3858005089602fc0048065103a20543c887dd0c3e18642aa823b079e316419a965f2afe08e40ed8e3a847710042e5844b0012019411d823f2cbe076466a42238b820efa031c26b2ab1001e1118057000e259c2268063128a21c4005822312da172422588990be24414aa2881d12a6) (ReplayFast.packedGroup 6 0xbc445048c18b06181413b91cd2d2210a401d858a91432344a3282e905fa0bec45088e314352286a3282e9107a29dc45088c11339238e46882fb28ca0ba42ee88e30af61ecc53d48e3820a519417482d314f62c2cb5e88dd8aaa2242468d23528ca0ba458a923528ca0b4c2ee883d05da23442aa857b0b0623743028277239a5a4446fc03b01be162a46ecaa71422235e6568aca91a30bb491a85dd0f662afa466c2ed1421230630296bd04ee160c977858b88a60c2a28ec58b0a3a282a45dc2d727bd22e678793af21c922966dc8edc902f10b421584530d9218b418542bf84260bd415f45018a02205c37147d183a2469a29ec55726e5117e34587d10f8e4da429e845f0d55228e0b48d90912f0ba426686f2845b0ba489a822c911b3a8c0b58d528f970abc34686ae845b1ffc174822d0cfa49ac3e58a5f169a1c445cb4239847207623e5c7ff17dd08e60fe81ff0d8508b63ff82e9111a2fbc60081c50ba60b843e58bfd0bba1bbc32792a1172e2afc082820f055e08e443888a30ec215545fb874b0bfe3fa4116488d8ffe297a3e5c56326e61f2c3b28238910b19ecb14487fa3c2020c132487b80e24c3243cc1492e5d21be49096868fcf17cc2f69356862f0dd418b832e895304b41ac8463095102fe09684ab19c202fa395c2d90fcd196606b86af0d561cac32c48498a3219fc33248458d3a15bc33f86c2908728849b98b1e907b51942ee869d0ae24344180925a90771e743ad867b020a21aca20845490630ba48ca482f9d625244ad247d38c06177431747c18bba18d220fc41f1cdd1ef688894ae8f6b0de421c479389f61ef430c477d84d6566218dc38706351d9e04f9379014108ce01180270052009475c8d4b076a3ada04ac923009608cc04a89328aff090cb9d8744812b009c0128675012915ae3f0867b0afd0eae2e493ad2d0d0e6634784c084670b4c17483990046009c42e88a511d2249c2e682110cf608cc1d587488733246c28b856b114a23a41cc89090da619ec34287e10aff10f4add456b8d3e0e660138029004a2174474867b052a1d843b187970f4a43ec0328399123914a634f84b1247d11b634d86c488af35ac6eb84631b9d0eae01380250f250e6624d923e86530a0449d422f822246c4380404f81c209f2025c8c1009624ca026c4df2a620ca4288404b925a2b3c025804d117e24e2026c04f1272248c01481cb004a1b5c74e913b0d36013433f86c10d86126c25c84b1262a0d3c149822f107621ec17c839383a63b02117c025045e234443c833703a63b12117c6950d9e145c01480250ce610f4add8456809b44ec74e86cf108654ec46e888511e22434339843d0d2a0cdc02686c905521d9a027c04f123a24e42bf867f124617ac01481cb1d3a08bc46b869b227619fc2aa83930d8a20f4154887f05f24cd21c9c5550936242419b880b087a23a2149c0f3292508be34d8e9d0dae0a4a027c9230a2e013c117891d0af6249a149c4b109b2586477a96f6845f247445f869b22763a74491867f0d821b0c25d84b909624c641589315069e08bc3ca85db0c022124317422f91be223442287d31221013e3678023004e00a44a8883112ca15ec2ed804f0f660a4c43788e3112e23342eb820f0702597c3a28787045e55941cc4329882e114a028c67f09621a7c36086c50afe16041598051255e24a2028c69f0962541c9159531005d012e025805111ad0a4e33f857b2d4a548c4a084bb0a5101464968acf123a013c4938add1245013e2bd824e80972b3c025891c809b00a4012849b0962243421e916b26a6115a025c923125a2eac19b85f30d1e494c41591f70a7a155441487ab0f225dd4149867f159e008c012891300960e4caf288bb105e178c19493bb222a373c77f83ab1172435430b905d129221e2025c4f700960134028804f0ad61df43e087410f6a11b4088829f035e3f3a5d6c49b095b0aa4364446d809a0144236846b087a12b2489c2fb12252eae484829389621a7c91f867f0d8a0aa4360855505262b768f1867512410a4e2f9868f0d9e145c01380250cea0a4c3b0875b23ee43c4392853d263610ec19a9733108915f62ed84d70836322c896857d288e2502567c8c11266009c0148c20918324b40138029004a2b3c460885d123a44d416988e9225219ec3c94acf90ba230438888e89183538c4604a83852a487c11947938ebe0a520fbc5cf24761e4c0fb452985661b220fbc027005219c42944005800a07da534c005241d271e0028a6891cb0014472496d800a57aa4b5c005298d25a600291fe8c73001431c4967800a5b8a4b1c00526bd257e00296aa92b70014afd4959800a54ca1a2c0050689255e002922892ab0014a504953800a351a398c0050e61253e00293c0929700149264949800a4a024a3c0051f2125160028cd8901300144044941800a482a49dc005235d24d6002919e925f00148a84929800a4512010c005004101d60028074924b1b640aa491383a6244a48fc2fb1505244e8b8919b2ccd242e0ef931503fe1b22482c5150cf21fe2480c5990b3e4c0a47ec00506ee47f247cd25f0316060c799417185ca05c20c7c2ef031d216e108885a916b0b6445a48f78cd2551a479c5d129cd23be09d973691d719d49cd48e78cf25ba2453c671114d2366339926e9123174c694488f8c0622422dfc5bf111d))) (q (q (ReplayFast.packedGroup 6 0x2c023bcc22d2ad22c023aac22d16491bfe17d8a008c630bc44664407880e2c741768ac6880f0bc417d8a7c8643101c1768320880f101c2a0ca8505fa2612203c2f12bf10c8617d82f913550c4626692c285430b84804424b899a441a017c2f105da00ba092c125104e4404125943d1451092e092882b23ee20a400282a1145628bc509822d05d21b4489a8a550d2619e463c824b0cae1a749508a2d2a82280a125c22d0d2619f417490fd0b8a169c89a8005145e29542f68829244e20ac3ee87970a820aa4151824b03a20c442a78a2d0aae4302188ca5510aa28bc42c855527f6149430d86190622079c06c8407216e112409683208a8319f417490fd0b8a0014517822d0bda20ac3ee925b0aaa186c133830c85430a8456d45238d3a19f42f0856f1f190a86174883884971a4c1504125849604941bf8b4c895b5d449be806486ff183454f42bb8ba64a7a155c69d0575092e3498005230e2d1a092cb41000a28a433e812505aa0844a1e8775223e1d2c1258b350b9a0aac59c913b0d362a1c94f826b04862cc40df91830ade33ec59942ab800a5ac459a424b945204941258005168e0aac5a6435b855206fc362853709360c7403242ab880617bc89d82ab15110aee2b7968085571734a1e87750fba1d52092c125049608b456d424b8bf21bfa092c005166a2b5ca9a822c805f28c489d8a02800b0494017824b0a822284a3282d30bba00141348a3b10c20aac88f87ef1412205c8e642ab8f861d6c8e8886b0aaa12b2002c02f000a092c2a088a128ca0b4c5148269af5250f42aa87750ee61b243cb875f055223fa017c2bb0d66160c41e94650bba3454450824b000a0aac017867d061609dc13d826906b6561cb118ef512810d6e68a80050a061332134cd15246a00bc134850309e109a60029465107a177468a88a104960aac15d8521288a4ebc13442bb8bba345400282bb0496148413c81cf107a519445082ab2bee4ebc4849012857720f4a3285dd1a2a2284125800506160aae29095f7275e1a9c04a861505624fb418081cf0f6618dc98a95150a1218c406280df11e20aac1ad82bb1f9a148c7e2435b9de2148c77342bb8576148c0b38dc08577059c6e342ab806e40447d18eb51fea402c715836103ea04bc11f9298805f1774a328603005e4fb490941eb82ce0dfc6cc41e59f6a3e8c1448ea2805f17740178c8b024b00142668d14805f092c9d788a11de61484a229013051241e2002c24b0a4222843539465107a025417485dd0c2a1b541c78005078e10648ec8865082655d4ab9968506022504a228125005e072c6768cc919725e640f58d0300a638cc66981ef06ba102a017c60329e25654b0094bd0032007c10f40059a2a2284155835b27da34840028fcf216e13e477990af075e45e2002c6d50cfa20f4a3282e90556160c1ad86b50d4e22849f683010bba538c15d9235217e13ac3bc845d09e205dc002903b1f4e40dc8118359026e035469c400585560d6c9f69465060248d4a7186a7107a0254450824b0a42511436a90bf09d6001433e82e90b061ad43bc84f11a42161401788e2800b0acc6178e671a6e0012017c45d0cc6230424a801f005e0cbc06281e491c71b5433e883d28ca0ba4155858306b61ad435380951142092c290944527da538c91a90bf09d61de422e84f11a420acc2c28665062e07940628453294e56cc90e41e5806e42ac471900b1dce428c0f2813306b2475a471c355006e404c77990b703ca569a460c6630506046424a477989020d2c6148d34879f007400f828286b70aac2c1858529c65194174867d06b60f3c3bc482394ae23145044779a46a0c2c278827b12821c8e90e85f7a94e52a40ac43cfa46a13ac34f84b70d890d6e45090be8577161446081de8557538c12588a128ca0ba491a82ab06b6496c364869f09d60aec039806f097d0aee29081cf05750d6e29082b105660c040e78637084610a403a94a9294e056490e84f10577429c85e8523201d0aae91a8d1529c6092c29088a128ca0ea431b827906020f3c0e7925b275e1a7c27582699dde403c14490748497150445086a728ca20f404a85dd0ef215ec3d992350496084401881bf28ca0b4c30a86a705761dd43b991f70ebe5d4454d8b97171e23b4134424b8a822284a3282d30556092c3f742ab8ef217742bd87b31411092e2a087790af648d42ee87b3114247ec416824b0b3e084c37f8a1084971dd48fb87530ef215ec91a85dd0f66150445086a728ca20f404a82d30c2a1c8c536887314221a5c2fb81d3118a218c411824b23520aac156835a8e4747ec41685dd0ef215ec3d988a1107a1c8c8d58a0c8e471c8c2a0435b81960d6c92047238d2647ec416964e84d3074c46288631046594494782ad04d20d6c39147798ef248d45f74779907a2f9c45085410ef229522a0c5410af651941748b0b28ca0ba450d94650a82155447182d319591506a3282e9246a2c54471946505d220f458688a1121a5194169867b020a0a542a0875a921b519417481bf23062c2ca3282e9038a286a484c9090a4633a2484cef1051241da318c6370c62180cae748f19fd63e9c81f90351d8238dc0f8852306c204bc019872291d30ba458a48e3a8ca235e1748af491a3234417a82f7132232b44b848d191a22844179898291a3234417988d691a332b44f748a191a2) (ReplayFast.packedGroup 6 0x28ea46bc06511ae138c5cb48d7a9c601945c58065172e58243fe806500120b4c5ad89c1172e06a40a5913b276e2a6a3fec06511ae0022256c2110ec21d2c226c61d2b450a1e0e794450562496a032c28709ee019434f867d0daa041426686ed0b525704787435b9abe5454782428780ca0024174828706b60c4450e435b8d3e12b4032867d10ce155425886c50552002417482d3000a21c443687610f162b6c5878b0b23262bac028c4d700a10a1e03284ad0d3e002417482d3000a19f4143886709621b141808d212a760d6c37587fd0a220de4154821110d61d6c88f82c102921134468c19f01be068a226c46708991ff6a9d869f09621b1415484db10d611343ad8433a23e119a1add53b0aaa144c37692c30a1a54541bc84d709b610cc06f854911a23cda143c065095a133496196311681019600294e300ca2f7c032800929c60ba458484ad0b9a01942f2867d29c61a7c00482d3050e1ff44e982f705e62f9489d8ab2850f041433d943d050e1dcc5ed87a10ebe21ac1ad82948ffb5824b2047f382b63f92032c67d0d3e01949d787ed9a421b1227ed37d2ea10196082806509fa0bc4779461d84ce0c2a27ec00905a60ba433e80050cf612b434f8b0f09fa496c36293af1db615544488b0b0ade2c343478f11239e11e44158e8723ee0a743fe44fd85a60aa434982912e0a1d6a032c065020a19ec33e84ad0d3e002417482d3000a248c4d081a9161e2c542e6913b09c629ec57585f104d6100c4b285550c3a1fb43f9875f0e2a0a44a2084fc92cb002492d830105f23eb2491c00905d2582458a47c9820a19ec33e925b0d820aa424d968910d914be0d4814b28fa47c2226c21113be25948f840658cfa0024169869f0bca12b41088105000a1b5403287c91246582449f8abf12ca0b040a4899d0602113405784530a5e12d45f788dd0d81113612d844d03312676b04893f0d3e19f495b86c5096e25241854965820a1dcc88f87a10ebe0aec435975106b62fba491c9df227626323e4c1a9029651f498540658d3e08440828d1b05da1dd43b9911f0ea61e843af82bb10d65d4415481bf0d8a126c032831d0a6e2fbc5f484e32c1209ac5b7932513a912b634f84ad0f92294c4918a5f2276138cb048a09146a06344bc49238cfa0024169810505e21a4cb13875f10d60aa477993af0d891f2600482e9143512b62568a550d3e002417482d30cfa4a2443384b12216155436282a91a4254ec4918a1323a21f244364923820a145433d86d310d61d843ad879723a228c401786931dd63b9c2248724895b002417484ad1435208e98b9750895b19f434f80090daa1464ae085e1000a12b42b792e725da1b042388848895b0b4c08288230936296452b869712461d6c3ce84ac924743c488f8d1b141244ec52f82f1230d208e34f82d30d8a0aa4411913b14be246617892dc918306a4b0340918d3a496a004c91901222304004867d21fa16bc2d491350daa259434f95c112462e34170961092cb19f448c80911182002487e85af226a49ac002896517722e345f482e1012e10f433d8105133a2c2c369943d0ee6447cad5883b0d3a2f9a4ced1c727562ad41358eca92cb19f448c80911182002487e85af226a248e42d871115ea50549d581cd1245246604888c1001219f487e85a9226a49ac00286d514aa19e451d831f020a2594342869b0d3e1a7452f8a4714ae24643688d052309264621e95bb08b1259688595c11dbe3a4c0af8ea492a317b42fd8a0e92470b840e296531ee2056c7d04269839e511415886c88123024446080090cfa43f42d7913524d62d0c514826915b62ceca0a93ab2cf5024633e926b16764ebc08280911dc9247617092c6923708b407b4911836a0732486ca5516162fa416a96b0850f0b541434909a7e6199447fd2f102b123c693584cc91db29645f497a9161d239e2f885ef0bd62a42460c67d060e453c935957100122162452c46913b122860b6816b1d59223620e841700e9001e55f8bfd169a297c135800690b321646c38fbd02da3a8a42cc8a502d22232134c2d504d1210ea0690e28fdf287457b43059b7a3b8c0b38fc084970bc450b409185c228a2004c67d24d600240488dbf2cf23b940b38fc28123092c33e9107060a49ac89a87ef012212c42818307296e23c487640918cfa49ac89a90fd0b5e0014004830505ae02443f788a10592195c88593ab0d8a1b04154855511ce556c476831f145d024689a80910fdf0b8452a422982d2357a048c67d0496441c16b8305012208a42588503060e52dc87642298cfa49ac00483050496001487e913506120b5c04882670b8a16bc11487ef045a17b46a887e921e2463a3f7c3090cfa001489a90fd0b4e171418288c10d8a0acc1548267153e1fbc2f688431056478c58685772b9a252442c86fe91831ad41834229a042378436082290cae1a747f382c911822c32048c67d220e43f42d7913524d6155447886c10122195c16448f1abee4ebc281920111db3bf4145901691c70bc45a948cd83ba0992460ca551442155c0b590a09143288463b8ae090871e5c3ee861b1085218617d8a7e90b3071415048558fda354241cc06d00e609f23f7cb251642289404888e68f873de47c986171f39092e33e926b0495068e15982b108a652a4a53815903450c1689a81cf05620c1207bca4501ee)) (q (ReplayFast.packedGroup 6 0x14542d0851714aa47cc0928a6c808b08e407b80091a420c04154806505a61a9c155913b240a02540224321887a1a649a14045a40a0844369867b10d604143ad8763223e1e948f88d1b155210f434c87e108b21154392835f0942145c6368c6511160112155c0f70472002400386eb055201941558321024a19ec369886b0eb62f0c21e86990e4a14545f74321855603dc11c86d30552019433d886b0eca2fdcb6d8bc30a2e1a5432242ab81ee095600482d32d61092e19b87f90f5245aa11cc239172e03dc00482a905a644ec9028a9b118a2e3a11cc0f705e228ec34980f7287a47ec416918683473a447b181671ae9049633e812481ef002417480f715e904962b782ab25da445430492da81ef002469083010552019417482d3000a03dc89d869b153e481498a85e90c1a19ec5868105024a2c14540934115da074c21e8238824b04145868125143229e40e9826b1d790496082867b161a10f434a8125034609ac50a81d304730cdc63594a483472c340e98ebc824b10f453a886d0f921d842aa95bc81ef1cdc032800905d22c0c0048d2105520b4c348843d0da2041433d886d0eb600be6438724800f42ec004867d0dda169c54f82b12586073c2f28d2105d2001c3a88125005e03dc471412595be284c07bc105038a3ae2003d0bb258619f437685e5000e095432a843b0012169c54f82b1039e1714690830100ca0ba4169832101ee08e40d18125049508e69468a550472218207bc0f7144a33145904321a58619f437685e5000e095432a843b0012169c54f8d2100ca0ba419080f7251a19ec3698bcd020a20ec34c8c7d0e490c8617890ba8473331c3ea854883470024174891b05e22be2092c6d10a2a2bcc94f86790d221c92015cfc91dda056c7c44007801219f437685a7258617942d482b300ca0ba436a80072bee1adc35f86650506027c11c84bf06da0ddc2a681a30056049211cc0090cfa1bb42f282e90daa16a400386b70cca0a0c04f83cf1a421afc18082b300ca12e411c8f370347002433e86ed0bca0ba436a85a9000e1adc3328283013e068a141c017133908e62d3854f0a9a06e44978349047202cc2a441a38daa19f437685a9000e1adc33280090b4e2a7c2f285af25860c0415882a905d20b4c00280a904ba068c2bf82ed05e22a2a0d1c00905d219f437685a7153e5cc4057c6310dfd02a60dc81dc800f42ec002867d0dda4b0c00385e50152562c05083308153001400482e900ca0ac415983010cfa1bb42d38a9f000e1ad436a85a903464b0c33283cf015234842bb95cd08a602bc3668a0b064102be2d486650b5e169c2a4825d03ae02cc057828309e64fcc18840a98d6a169c289837925565734054888d01be0d242a492ca800f19f4360869d000e0ccc1b8457f961a2b8456f857f14251d4600482e912360bc456c437186e219f4360869d00121bb42d38a9f2586348415482e905a60014b16891b04960bc45868af915f615fe2ab88708a470c7c6638a5486e319f400486ed0bca348418082e9000a0dc43a88f370faa54542a4851311d22bda1b8c67d0dda179469081250a26545479b43338cfa1bb42f28d21066255c4a8a8fe30ffa4392198c2b32bad001e33e86ed0b5e169c004830105624b0c2f28331003e077412e833306e2144c03680a1153e34841748007080e3cda003c009258619f437685e506620ba42d785a706020ac400f81dd04ba0ccc1b88513153e001c291857f0dfd243634d88670e0d216e0878d1302f205fc70747f582b63c422bfc00905d20b4c0028b0d0afe002417480050eaa2c842ab8a2c8aff21840e2857e8a470bb450e400780120ba41698005000e297c4a88a1b1cda2822003c12500120ba41698005000e148c53d8b0f041e10143fa4523824a00241748005287a47ec41691ab2a6a2fc4291885b1219001e00482e9000a001c58a4a2d80120ba41698005144a2c84542967f0ea928ae27c8f928aff2c3c53d857f1629281e52488c5140d28761788abe8dff1bfc5124967aace259a50bc16102ba3a8a505c19d033202c427548ff85e63e6a46bc0dd00e9234676d8ec9053a3a1a433c4ef06fe13b23fec4f90fe73e4c3bcc15b1e091b369f988fe86233c443f98f9a85e7274c0a58b08857b3eec83e84f920f50a1e6ec8f9702c23c2a0d1c2b30d6a507a032c7fd05e6582446b838f00ca1a7c00482e905a6001433e86d5050e219c25884db0d8a143428882a90dd60de446881a30292076cba280df27e606840ac810f002e565c48d82f10d2648c415e42878ffa0bccb0488d7071e019434f800905a6001433e8311050e246c3668a3d14162e62366c38f2216285c50e82f10d9a1de250ed6b114a9285e5208ba314170bc442d48e9947a2e74b3a8a9c8ef350fc3f490f12eb51cde474800885e7019400482e915ea01944e08a0b0422235c00482d302960bcc8778737223e0b02179c14b11ae282c04b8065000a2874179953b0ef2285a179cb9d173e44ec54e82f32ce928760a58a0b11ae025c1c7806505ee443c8fd882d142e216c5cc852323562e6a50bc8d7071e1a7c00482e90cfa1b5425886c5056605546ba8f6319421f54b7b8e0902fe3c5a505c0651475235e46b80651675280e06e830a94030e1430483f4837706ec10f899d802a0a0a46bc00511ae01943fe800905a625965c88923ad62) (q (ReplayFast.packedGroup 6 0x24144f6855b13d115960c58fcc8abb15942b3855d1825246648c90731e920a7481c491992323cfc14c8f3892330a6c14f902a919f26ec4cd89b512ea158c467463ba92213a4a4341858c760612482c5632e5923b62d7973e91d3061c7b048e38b1e161c10295f2869b18341fb83f307160d32404c0d5101120ee30792a48197032c40441b1825e20ea065c0d90195007e0e3801f0362532201fc03f03f601d246ecfb302f23cf20bfc8f91cc23f3c0bf8f4a891f123c24a48d7824a3112069c0d301ae36423fec7fd17c1224689b87070e0a169c1e1488b826204bc0938f248c8b00ec46b463b8c7619140c181811be9033e44580cf01ae36a2445cd8101a63eba438c93b22411fe63fc8e17018e3602430c86110e2034c0668d3a90e336240638e1e90c3033c06b80c91a7d06167b78e29030a3cca41dc135025239fa40bc03b01b601d2404d3cb1a2e390a3fec55b2c911fe606780c91a791fc62e4866912c1179e7c98fdd02f23d3a295c52b0bcd1e26097878884bf0864927825e8197032c70f436980820da403a47ef806637f23e4c0cb01a234ea3d4c13d292d1e9e0bf8f568f3b05fc74247898266049c795476b825204dc740443981c610e23b2c48902451d8e9828b748ec316a42dc83be8e5b0f24a4d872d06591d6e07796828eab14141d6887a891f064c247475183f60762117c691045d1d26bb88b9c8e8b025c4bf47398cf205ac3f8473797f210142018b368dff1a9424a46f585f62b12194d2a111a651d419446ed85aa233cb3e88708d9b058c0b28d488cf3361462b46459e2e3d8c0bf8e088c7718ec0c4817d030e37da31dcc6902f605e46fd40658c7601940bc8e028c773db40328e248c6339241e4905c8b4735141e48dce8aff37cc1e48efe84ab074c19b82548a7f074c29f454f822e051a2a6c4d1213913f608f819889e712c48d044ad81c25d92250c4dd295511364828826885b0e5c415442b902e10ac216880908a609e4185443b89623302219c9c711a50e5e2e587dd0f160e5cb698618879f19ec9c4423b8cc208ea1b8d11f21e20bc4a2643498bae18ea199c21105ba54a2198d3370df50aee07793a084ab02942fe91df2ad61dac2d196f8837700ec53441758366071a09cc0eb06c63494b0780be824b04cc09b81391d3d02562dc85b107e90226041808904c10246367964280cf0abc5fc406582f631ba022c06f0de9002608296892ea1001e0dd85c2800b001c004869b256e19f4362913b00ca001454f87070b4e5bd42819127097e01bcb934009812a02440338125020a19ec022800905d209541b88175099a4b0c3f74175808a09542f680950122019c092810500120ba41698a1b15b6025c15d87390e921e24414817502e65a748c9814914f62bacabc89a102fa5d8215dc6d1024a024421e8067020a19ec003800905d219f43d0845509361b1434e95ab161909560338736812b019c00482e9162a538c0488067024a041433d804500120ba41b88b088123019c032800905d22c0a033c67d00120b4c09282552512024419882110cf6001c033843d012a1a7419982bb16890cce00482d3000e02441988211089a10cc3a240958d8a4ebc04a406780120b4c022812501220cc400383330e22025c2569751037e001c032800905a619f45dc85e10a6e549c185831d0eea099c03343338cfa019412a9289167d0cc60328a4701221b4c09281050cf6001c00482d30cfa10f4348833114aa17844228a570a2e1c944c8875b09f90cc6092867b020a1b4c0488691066219f412a928914510cc628a831f1321024652f867d04aa4a240928045000e0024169833301222fbc2f08845169a1b4c082867b095a2fdcba885170d2a0d22048c43d020a19ec3888891066215540488b54866701945e1425580ca09545e1825517ca0ccc092843d04aa1c8436981050cf6001c03293a50f3a1e9c88f8765287a21ac34c87250a2e0f3c34e8bf6879f19f436a86c5256e570425f813f05363182199ca5f04ab0494082867b008a0ccc1b8825514a50dc6b43935d27490d260df8537063a2642199c065148e095612a80448663145436986952b3e14f215dc51719b50aaea9f91032ec1049600482e9024a2bd211cc6112df904965cb800905a6248c02240f78d22447204ac1050cf61b4c21e8691005e20ea022c00700ca002417482d3000a19f4022875515f62c1451086d10d26041433d843d012a2c3428b87250eb61e74ba881bf038a2c7c2f095ad0a6d025634e884524b6237458f404580120014003806505a6011404a8a4b17a608e4178877323f61d7c4169751038a2f2442291ab179d02560028bfd0d32001400482d3000e0ba4022843d0cf60bc4af18827012a46ac5f8409585e21a74422925b0aaa23b2022c67d14822ec4a9391fb223e20b40228ba90d3a211415d8ba2808b0bc48d5400780ca002416980050552001c37580f7008a049404a8005008a2e4204ac67b10d61d6c88f8239087a1a6404a952717f908e6525952717a5049689d9205268204945d48acd10d6501468d41258da6145c4628aa1155a21ac21e867b262d011607b8009000e1bac69082a900ca0b4c33e8239008a049489d869b240a281c21e869905562834baf883a855719ec36985170e4a20ea092c12512322942092c67b087a1a6404a875b10d50256369911f0e4a) (ReplayFast.packedGroup 6 0x16bc12e4af3945209ac5444ac1a28e066a531cf971e16056c7f04a2d8b925892506d2fd05a126dea8081b08f871f0c7ed49818d224f7a3e1cf0302ce374a2e3c5c70b9a29521bfcac104d628b2166d2fd0599098e1bf94ab04c5185e9308fe48bcf3f8c6ee815d1f31098e1bf82630c2a298c604426394c60dfc97a898104c6050c24d8615097a2834a8987c30c2e041cb5484c92256179c57993e7136d2bce93e96168f87298c50982630286522430bca6304c6050ca89861506fe4bd45068af314da51bc0ae87c2898b0deca38858684c7298c30a837f0c2e098c93e80e1141609f21a6c37b22c1098e531861706fe4bd430a82631756506c1a683af09892eae1318a630c2e0dfc97a8615175628345098bdba48e1de24dbd0db136d098e1bf861714c6098c9238a1497a719f487e4bab875e2eaa131c26301c6143a30bc6172632185c09f8a6317a612f4a8984c306e60f148fa461797a6298c1bf92f5182249f425e8a1317b6030405d860d0c2e4a0a5edd60b17a6298c25e84c90a120dfc60892f50936308c4c08bda9823298c1bf927d2956284cb114bd386fe52ac5318bd30c2a0dfc604d27d1416284c13e4bdba5ea436c0bf89b697a70dfc97a8a630c2a12f45098a0d17a6131456e4bd3ad52578428749b7937a26ec93289b697932f24383422184423f0a262c3770a1213125e7c9052c46068403586cd14052b7656e8a6c9013459466188091d352f36b8c8bc9a1ea195c9bf47f99ad6059c74341e983de07a47f847c98f921fe2114c16b04512eae284842e96f700142694a2f825e04a4743406580ca3e6a4f4c9e902ba056c6a7497392e63a545178f6692e725cc517815d1aad25ce4b98ea694c70dfc9a54a2d94aa155c53144bf840e1b321bfc37f28de12fa1bfc4bf06fe28b4509924696ab37847f381671e252d16270815495bb2bcc0b38adc945b28b4281960a95873cf40c09058945b12f41bfc4bf06fe13840aa84bf158601f41bf85030a0e138434d86d716aa1af45a28a2d2b112d165aa86bf16892d5625f837f09c2141c2818ac316aa01f434d8a2d0dae2dec35c958896f712fc1bf84e10a0e140c5618b5516f61a6c98986c296f701f434d86d727ea46740a98a9f01fa566c424948e96ab2b0cab884be968b12fc1bf85070a062b0c9f480e115392b0e1bf85030976575a1bfcb450c2a449c1bf4ac19586155c5604b45968a2dec35f8b83097d2d1634d8705000a2d145aa4b9f82ce36b25cdc27f00412e0ea80830a84ab0be412a4b7b897e1a6c3828b7b168a0014a808a06968b00145a24b7b897e2dec89393e896f700145aac4cb2c152d3e7ee8dd502ce3c12548cfbb1e660a747d544bfa75e12fa41dd205107512fe54884be921b0ef42f292c307820e1c19744bf8c2a12f489384bf06ff0dfcbbf41b7836e076225fc4bd097e2432545c15b02d23e0231dc3852a0912fe25e869b224e017c5459137169e18ec0028705097e114c1b98b54940f133c54e477994da1f0c3bc815b140d12fe25e869b0e0a066409f84bf06e64adc5aac4cf2b352d3e25e869b151600143828b45899e500259bc04506191f2606a87c891a3234459b914c9687506c0cc4b3791a2056c404c1671af9032e40480ca966b3fc4764828920592cce14f829d20f12cc67a58f3b05323d02079c6c301e64a8a592d3af14292bde35f8a9c91bb3f8c84e815f1f31015e07080568c2f0064b8845e794da1f0c0bc85e711ba185c7ad4a8ba75e2a2a576caed1ede3ccc0c38fce95e736b46f086171ba92bb65768f8f03023c7a576c17d25a12a2e50a8a8b0a0612f256ecadd1da12b86ace873890230fac4084adf828a0c2a262c87b09892b7678986171e092b5e7578fbb05123e92567c17b1cc12a2e9d78a8a953b4384832861721d52a2e5458a918a062852545c90d09c22a1e2668a14950b0b441754205840a4b9253ec0dd00ad1d3e3a78fe2940f3b4430b8f1291bb23747bc474f8e9e3e623f9c7f31fb9216e53b8fb28ed3281c42d87691a251ce639c8fe2942b3c3c7f1815b1f311de63e1877914d90e462bc8074851b0e441468a1520ad29de768815b1ef129b68a18fb294d706040c18df894d34bf4a0b4a4b8ce633da111c5af04452926a96932c945b54b451249238ca652722b2ca2d1f6102f649180bc806b00d47a640d181a21592517c15b02ce35da4b0c9611bd928b66d581671d9d28962d485b9077528762dd8a6a942b0914812405f80be016c25f47a7806a1e9a505c0731415284e0368069098528361bd858f141701bc2614a0790b63c6a39ccd7b1d3205746ad46cd828a0ad233cc7390cf21b346b68e8893d335c40b38e8c938f47b461c97a51866056c61b499d9ace059c741439187220a324cdce3301292646b628b7b2d8a10045a741b1932206c475549919dc205ac0b48d5a836330b46c6412b836204aa4c0c36d069d25ce0b08d8892c3059c6a14087810e030a4a8d497034106ce0d981cc928717b45c14923802e02144a1491b92e60b644c047378e6e2f82482c13f292d238e2e4945928710ede60e83b71829222e01c8037006638e23f7d2e50cc9033e945837b11c5009606780248f4f00e43f7412b911639f40958e9e81a31e9c73b40cf81aa033a012c0cf01b203446c44023804a009c0118d4a869b0fcc1b6834c8acb389c2b28f308acf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e540029515020a3be42918b4a8007000c1d182d30bbe434421c8553140e5b7c2f48b8f073228ea2a9c005096a240c50386370852162a21cc3a30bbe434425b84b505a6126c21c8a070c6e1ecc1fe8429179a0c6418582b108a64c540dd828d11051316948923b14a910e61d185df21a2281c31b87b308522f3421c8005096e1a7c25a86c30562114c98a81bb051a225218cd2d926d9000e34f83a3275e001425a82d31806131426a8a070c6e0ff4a8a82352bee000c5228b3d174e175c8828097038a20743c5874b2ed60e6a001c319146221cc52a8003029222b218cd29110361d7c663855316a508d6324867f0bb608d48988318898b0e8c5038637085213122a9c1c52ea1131625a893f0b150e8e02982d307462e449b6881b0ebe0c2c24cc2a910d90ef63399724874700140298bfa867706fca86430f8bf21764108943d27c647ec31f9256849b26c466889ee846b00c433f879525ca4bda067c2f1161d014e19d80cf2746146428d861506022b44b23855d046a072c01485190a36185422e8ccf19f232fcb238d1903e204d402987fd080a0c3c56f8d32846b185456883770ca6197c263813f18ba1dac4878c230931033e0678c5b098a0cec30a800505d2317498493af0c2208d487484e502aa2b8436a85e52e7a0ef211ac611000a4c2436a86eb046a11d427288110c76133211ac4cd070a08d4aee40cf98b6033c23b824d06761854002913718b9093662d80cf275e093423c84c5067600141d195012836066427843a3a586126c1de87c30c2a1cdc3c190b913210d363998eda849b185419d8c5b000a317417483010daa033c23b86e90526456c3758479098a1334278824d18620e8c1a6950116850e8e1b983a3065e08d40ed8c2e869b18541e295fd0332230c468424d88ea11dc237837b069a1fbc30585530746093452447ef84120d34a8b86a50fde14da5e2c60b2bf92ce69228234819f43a4067941b12e74ebc467cc591fc9033e2668c5b0dd61ba49d7833b05d2001426282670c2a2ce40aa8bc5119e033c1da961d027e25ca467d0e3106e270c20188ce978b316c9d786150676001462e86d50c1656543bf4b39834230bc60e8473184125ce0c289c31366100c4b94a7d807629f23c1cbc50f06100c59c4c61aa0228522b3c5670e51317641c8045098d316e19d83012e8611e42678f5520fe0a6c85d477f8efe459262ccf1102ce377a448c6d70d4658244484c57899e285261ec5b50b4e540426783c08b47133cb05457f8afe059c2d147299eb63f9c3948f9c8e3b1724a729438898b185419d83770e1a131438e8c3d000a0ba4263806f18ae13940aa4c5782aa03940d080b904f930f619d84c52a02133c38fd3af2c151c761bb813f187a11e4ba144c5898a1c740a18a148e3b13140868a14898b185419d83770e1a50241c2871f075a0ea426786d50dd200149d784c700de011409f82350c2230bc0c285c3049a05d48d38537098a1c725edc5ed0bd627d25e2c4050f052e7e89f823d04823902500c6e9099d16ae2d585bd077d1fd61a38a00898b161c2f184c486775ae419d477f8fea3e6a399c1671b6d1cb65cf8ed087633f543968fd686770cec1bb83b117891c762b38b5486770cec1d89309186e2f6a19dd3af15b9000607480010e650c3e01c871d00aa1dfc3c2830e864737340b38efc861f0c3c191833a98973bfc0b38dce87630ec45e6c005099d19766258cbc800f19740034adf88ea34421d8cbcd07622b7ca8c4c4da67e582a623d01f05123c42611c3e318452f3654e83b106ee2f1656f84c6921b03d49d043bd921a0ef2394c7291cf50ec61d88a078d7e0c2a1d8c3b1000a281a4e1cbe10276270a594c64f165128762708bcc91af04bc46b441f8c06107a3bec5cd0ef9266e2e495ae8b73266c2dc476b8b622872298c12f0ed50e1e2ee8530864f0e1c1934b7f8c064f0a2bac203038d0e2e0c8857486830e2c1a041f78be24cba001c1f7000514e6272853896a30bdc96b47818f02513a4adc6751789237e352895a8f072dfc2008b508b0301ac0ee43b19a5e0ec423c90e8876312d446f8581188e1a7c25a845d07620f7421cc6bd06150f763b48c3f08de31221d8c3c70c2a34c47aa93af1e1e1ef407480e31a1e10e41d88733219a5cf43c183dd065a4362625cd0702fa32c22a0c2ff05ee1502623c615096a500c62386d70d3e0c2c35f86bd01e6582a623c581188d31267398fe0988f13c48744c4582ba312a61fcc1702a916061858d210616051461f830b0b0200ec25a8453000a037c35f8a0695ef5ab49234581988a0c2c0a28581188a2bdc1854c45ac16563c6174c438342561c07a8020987f54642638377153930f600284c6986f050ca814035807200d22d9c5b30b7a0fea619c6e30ce6595a2c0d51915390c6633f85810d850c566118319077a0c54a474c31a516460c1b9931f25c930be0cc8479033d30b6323961a98573c1480c828920f530a65f088ef2ef11ef66ee8f0f1cea1ef47aa4c27a0fe3d5414e904a8f7b1ef40744c2381be5dfa610cc170daa24222dcc5b90b620fda60ec47708fe068260bc6d926c1305636c82c511ca1992609cd61044a3c82608d0e327fe419a594c65d0cc20a4a569cf5921020a6c85f490da5860dcc48695f6923f247c56982ed16512b4e48f8ad2981353ec0d74bab8b4e) (ReplayFast.packedGroup 6 0x5b4451405f954e017a39fc6d905251cde63f8cba8deb32ec6228cae8dcf31cc65b441f9dca3f0c0ad8f8080bf017c00284cf1649031e8148fb280ef19d49f0405f8f5206540bb805f224e13ac1e3807728de51e4002841f099e26dc180950102563cdc39b876f14fe031ca57407780ee2f9211bc2df0b921b9a03bc813179a1ea4275946f224e51e40ca8177000a491c0d88f370e6e1dbc16986f5046e45dc180812b14fe01dc063c0c724321cfc0d7829b1f7129fe14d8db48deb285c37a4813800a241c50b8812883f0c2c20f8452942f2edc3488a7e91f7593c88188fa8d6f1adc18548a1899a2b820d1c1a3142e361c0ad8d5282c33a7c6c181611ebd0c164508304857f4e7c88182be9183230484e48a19142363c0b48d5c92a325440cf47a98f522b241808005121e133c84d4ac9800a2b240ce819f228e506c26787389593241456947a9940e0c2c0a282b10f5206ec56447a9833e1ea40d04ac98c6e2b22056d15f01591106301818d1596110431c4acb8b5a16d43174ac998222f7a553c263246a2f7a409cc0f178e30345ce8813163129fe5f191cf0b924eb2533ca69014129267a990b7053641f251bc5310f123aa2510ca211d451d860e5831d0ec1023610e808c94572d7c2518b58886f01c40348436944337940c48e888ffb1ff44ca4a0f94563dba4d4cd9109f23752421c8431fc923b64768fc711da3da40c48e20933f490c315862529d526760c181891ed526461f794ea931326240be8e5c93133e2c0c18e10930b09dca7f47b581ca18b43da46b58d761ad4332496f9ede38a40c48fce923751b421748ed91da3e1c0bd8e5891db05f40c18e0c90e742fc0c08f588f3b246c16a82e31351047e3ce8dee815743a408f80ab0e830014254cbe102762e2a055c8dd12de047c2778177032612a4a3a84eb078e243c84b8fbf1e8a394c843813701920a7c14d81af206641b439f81fd2432076411b80aa8953064c0bb8907212e3efc7a28e53210e04dc06481af0e7e1d0490c9223095242442038237015621cc1e395712a02563c96d88ed2b360982487c2e5121d25be0ca84ee92c31724458493f8cea342a487c2e114cd241e48382e32441241e53382d516350e8607183a0920742e452a411f8612240c183813d040e451c08f801b038e407484e828b1e1d240e874890309de066427583e32edd0e86a8a92fd0741118e8728f5508c64362481d4130362563cbb7400188c6000247dc2f50585234684e88c39fc605ac6ee48c19fc605a478748ad85ae0b845104847908e2fe2454c26b154d226e4df899f13a1225607193e89123226c5f84883842e482243ac453060d21ce6dd80771ca52136334937a8f472b2c53f8a0515911ab6343917d0d591e7e3cf84fa88b31e8c22c484b92da1b02214c429084601d20c5ce2503163cba423d2c5176120d64fe89ab0c862722419ca050c862ec23fec9890c8626123f7c5ad0b6a18d23e1c5bb0cc22394168479595aa0bb459543998c06104c1cc886487ef506c04f951501020fda3c1cd93248e298a2d5c5ab078a57f23b7c99d1e591cde4b08e228e67368c76381671f511c8ebca80d5181118ce352974683db180c3e041e783ea07b40f38fee847f08fc11e82411c0d08fe704823f1ee9162e6f9823f1d9115762f195768aa716c42d48c8d0c5d0ce606f83388a471814b49443986ae0d74862441f86f60ddc31b43dd8d0e19bc9b882af264d0ef615788c48007001400183a3899e34ba1ccd4eb07e90a2650f8184831b00ec02083f2800700140c68003096e12d41444349878a18ba144c30104f6250401f803d099e309a0c6c005031a0d2400184b500a60a2454f84e328be224438689d908f230f40c2418d80060d240c684b70d3e12d402983a30732037453e92b90176193c10e82d08733014c0018349031a12d425b83a3099e0ef4a6282d32e8611e4b1a8bf102fe27e44fb897d0fce0e621dec4f1115e31244ec434980064ebc26783492836582a1a4c4cf185e5404b054319a27a309a0c6c3190d3e31540c68319800a0c6400184b7096a0ef41ee894104ee00f401d88a902fe212c419834910690f761de8319000612dc25a827b128209e442688a912de241c5258874877b0c6400184b7096a09ec4a082790e450c660028318874709cc4a48645007a05fc4234319800612dc25a805306322ec45d78afb11f62524550834914810c6602982d317fa2fec1de8b0e862b177c3194235883e16b43b740038d3e000c11a8c5505135824271913b000a014c16984d5031a2a7c30394c503c22fec1448aa1138a2ea417c91b285134ce43398bdf246e276440e8791168e2ae48d68b72831b5824271913b000a014c1698bfb031a2e745508b5d138a230457d423580061a7c62a8053172208d4001960909c6001434f8053031a2a7c2d3945f298a11e426789d906161afc35e857507ba5434a0d8314831b014c5ef913b2c12138c4ec8289144228dc0c68a0e851319cc67b8b0e846b000c002869f00a631545fd4003800a0e8c00184d5046a0a2431b95151bba2cec04b8a3a846b10e400184b50d3e0e8c11a95f7000a13549d782d309360a2431b83fd2a2a0c640828ef90a462d02144c003096a1a7c1d18235000a135424d86bf288a22e483f8289203910e600184b50d3e0e8c11a95f7000a13549d78a070c6e)) (q (ReplayFast.packedGroup 6 0x5c34016418d9f8636fc0ae8f80805b08dc048805f005a11048e184d30172137c28684bb12a10426b5a876f0441028e7618950805b00b411b8440813b0edc60c402d80be024411b84df08c200b420e841109a6028c55e8bf504261a5c0e9809d1216412a04ec4bb031a0924084801b002a07847bb8fa902ba02746d1424991ba1ce416987d52ac60a9a0c6d411112a041c0f0873281470bc43ca402d80be024411b8461157a137c28784d30a2212e40c680a3089a02c4ab3802d0335028e17684df0a2212e40c6814903b61f64b88877525064d94ab387530bd2028c229861d0491075634e857903aa527a230c6090d3a573426f8461083a104420b845309a6143455e89550af21b0c333830705a6346c3b987a10ebe16845ec93c70f65168668d91fb105a1bea230c4df0c121a74ae6850f0a22134c25c88c7089b114c226444197fe2814601423780be0244b868091046e017c160c41b09be50ec16084d28757106c26f8511031a3b0c4b6844085832dfcab98eb12892506c36f423787562ff41d5805f01222c5416f82c1171208dc40a911f1a362ac4abc887914a10b0623091c32af20524464869905be4e1440a911f058216841088a7f1489232616f8b3d146208dc10896d88e83144436494f506150eae048805f07562c3c5de84df0e821e9605c91c32af206848a3949700d2134c3c1474185e21a4416f96952d850eae3a08b030f4a0eaa462c3fd0e39228e3438691160d1f5e339866915f91f163488ad315751df634388ba8123017c048970901221f143be47cf940a2da23e2c2eb2d411df63be8b130efa300c5e08abd2d4626023d2c2e7143514963e285248efb1df458a877d16061df45758a7b05f6599c413870f14364a4457a477d8efa2f0c230c2df08c11df63be8aa90d261db23bec6910eda0bc4b4a8a9a8edb0b7c9ef45a5863e16943d288c88e2f2d5c3218b3c8e2736cc38993908a7f1a1c9cf43cb952e281454a409180be02441e58b1317f6325c27088bf25ea2f044738abd16ee2ffc5fa868b25e61f3c3eb91010e2e1db40e991748797017c04883cb0efa2c1445f8b070cd250b440e91f70a7e325c53c453f960e2c1427092f50a7d1df645f8bbd09c2325c97a88e709c24bd464b85c904c60b7c28883fd0efa4e4440e87dd0c32156c5dd477d955e15bc5e8453fa5aa2c321e5c05f01220f2c45f8b0f192e138497a8b0d0a7e2c4433492f328b650b229fcaef0a7e29d21e5c05f012222fc16f84e123ea5c642f486070c1e1a141e58bf1157215be431967d11890f2e16f82630b9214441fe83cb0cd248dc40e88150fba447c30c855b1a362ada1e5c5c905be1b3c5ba8bf31576084c17683cb1a3502460488bc301222f042b780918efa024460147b3976a5df44368bad08a902463be8091162a2fdc34a851714fe2e5a3bec77d17f602443be87b316251f3621e867b2af51ece4a196a314c229723bec0910efa2c342f991971052579457a477d8e822dcc0679667104e4404bae8a588e830b7c451409181222f0c5e0856f954e2c0a1b8ca05177d024602f809106e2300c34c856f15e22c9c2fc82af0df220a43e3959115fd15be5028bfe86e30dc458a809106e210c66008643172d0dc61b8843124a6209c3879429161d0dc634c82df06e20bc4a8e881528551596082849f186513a6082966e88c32e5ca188abe889b0bac1834091812210f45ca801f05ca10f4320863d089a2be45808ae70b9e3272226c63d2e4a4f1a048c01f23461a640488c0316ee2fb42269252812310c4172809117fa27a458740918bde172434c809129ba2c52048c5c911462fbc28a809088632de45538aea862743c4b43401f8d3a19fc976856f062621149698203003d085662a86530c8e470430086d70f66473413b837925de0f5c21885c307520c2c10a855d29450a8e27494aa80bf1d0402f8be285431a5491387c72b560a8c23086ae80bf0b94150805f0f9a0a843be869b17c219a42b2805f0dc220748fb8bb717ba2db48b881d103a62aca3e6c4e923811df602f8c5505411596150805f0d42315202fc05f09510dfe96a87cd0ef9017e5ef8be315be2d0426785c905421a6c8db805f22762a7c2db8b2b0aaa1b04364864f262619fc690830105a22a741bf958f0ac92d061508607153d2cae5db8b6d17ba5e749a74b25a90e06544044adf97c62c2425482a1120e44ec9948815223e346c5594a53820e216215fc2f5057d28f632b86c485430a845f2490f8d3222c23a4c2e90596193c37742a195be1d2400282e924ea5dc4a3a8b99147a07140e682a08e932edc56f874914a6243c10b8605110609dc8bb825d283613ac50bc1f92eed243e529890f27aa1a4437c882717c61c3c9d848b7916e1b02066c0cd21ee4f223a4ca170e92285c5928ade8e9300143a44b25800a49d45f097711732552c51e4a1797be243c50b4ae18cea5ce256fcb0917ca2b7c0028ae083a309dc8b8880103a215545d587b295c32c245708be29637181413b94ac963306fca654ae1954e2f9256fca0517c11fc62ad87f095a71724334975295a319a4490968a95931c3ca144aa785be27a2048c675012129fe3678673087a4c8cadb49e98cea5c92451c371102a50e2409c69d0cfe510a0b0c9e902c10e96050809b0742505c1d285df01020eea3d4d2bb1051017e02f84bc8edf) (ReplayFast.packedGroup 6 0x1d7c37d940b171114ee5eb8aaf28525cec40a413d89be561c48a80b9113e55e40eb814f18860d0c4384091812219a42e482e5246e2054878813d2d162afa09ec5c90cd20b9491b881521e21bec29d40918b92300455d85ed0121007e00f805f192e017c016801f09c222fc5e4857909c22f240a788bf027a2f3c288413d89c2470421394f92c462544022813d061515e62708bcf0af11656b56830a8af3134c2864431844e2fc2216ca8d146610c4a6a8b68870f17ec17d93331a390d46ba79105144d00be40f8675269e16543fb401f805a017c0178c0317821a445bb91a30af2245452e85a12aaa0e1c5ca93d3021604142168bed003e19fcac28bf506a20cdc3e68ee8885b19ec170842c8b43297448a8b4b172a134c0858cc708b355c422c457998062f043488b7723462af417d89132cce2fd44148827172a4f4c0828c792e062fb463a801f1a422ffc1578cea878310942ef83c08acb494c230cdb3177d00be230805f005a19d45e186cf0d324cac40a8565157e24545cb93c702160414017456597861a645bc881d103647dc3af822717ee2e5c9e3940b114e300400f8bee88c311842b28a470bae19d4172856f8bf21a4ca344565a67a494a230c05f16c228d42b28a8f220a205487884612aaa5a1c5b9446188c228d42eb934f102a43c440e874b165e2a3c5b086910cea51a48f196870b3e2dc45b990ff04ee0714a9b8b6e8acb17ec51a85d716c219d423082fb03850ede9d8943914b108ee305823a83871a449754093a87220743a5826b076e090c38e80930386564a1c3c38705ca13f61708a5c870f0e1c5e08bbf177a50e440d875f28162e121c3c38709fa300c60085c90a77300c5cb93c70ac913f627e92531052209c3af870f28522ffc157886d172913f62f68b7716ea596451a446196ee0b9c51a4459813e0284a0d801500d213f2228c2e1149d10c65b582e714650e1e5fc8a5917f62ff45b9868b0cd2175c64e42f596962d3454485c901231a441728ae0805b0244581805f005a002404884df252a001422680a1000a286c8e48ad915c6127c0828f11275e439a048c009054602420b2c38717090246004802d00be10c404886d309be00140b28bc317fa300420d8511020a13a49d78c8682cb001422684df252a0284228841b0bba47342888165275e0bd48bd4451800a20cc5fc43e591762a6a1ecc71117dd0246048800508620e1e3218bbe857f09ac52d4091800a113426f929501221434050871e812310c4002844d09be4a5430a83872822076c22882bf0dd61ba46008b4d2b2e02421c3c4df252a001422680a10daa55e440493af2256042c0868d211582144400d8015008a0f941ef83d9043e0c3447a939c857f1a44002844d09be4a5436a81492822076c22882d30dd61ba4acb82bf070e02e43088c430ed653da1c3cabb15120e1c55a409181222fba228d41327d20422226ca132a6110c60028397172d0a9e38f850c8013017c00482a7086213848e08b0e886322fc27092f5161a2bac5818b1129ae2bd2153c009162a0a9c004802d00be00145818aeb11461b5457a843d161e177421884c92586307c58888ab1616127ca688b0d0bfe14ea218c43d16222b6c336849f24a620a43d087c708a21aac18e831f0aaa4a2c58542a780122c54004805f005a10c41538b0309922bd4588849f217211069618b0a854f017c016800908622bac58185ed24a620ac3cb8adb07022bd458895b5054e2c2a218cb1515d62c0c2f694e324a620ac3c58af515b60e0420082a711e62c2a1dbc5cd04d6083c1184009805a017c00488bf09c24bd464b95cb05a60edc3218abb0ade2fca1dbca9b0ade2e3a1b8c64316e90026016800900bd024624f868b286500260028431000a0dc40048091000a0b5c1cb867b087a041434886d3076e4b0c22043b785ae0e5c33d8763087a041434886d3076e17740ab91cd05523484282886d19024c5a1dbca59019e4f721cbca0517250246048800508610d6e3218c00846f0c7c22c88f2812300141cb8237170a17b43698bbf148e0414108835b258602445dc435b948e17342648b3f0702100404b919306b61e1c3b38c510fbd08de11b83b68883110424f88b88883296c5f5842d8a2a07144114237820a08dcb4f968a846f0bc411b43b7876e4b0c5c98a3b01222e321dbc4c9172628ec59d968b22ce464a1cbc00516c22d6c08286d316ea13a424f8c87275e349a1c3c49f28650b0e5028a5a854f10041cb400980122afc0b2c005140a2aea004c165054e2e5c00484c929c6465496193c505a6084c5fe8bef14be22ac08281c50ba6023c5414009972e084c5bc85fd000a5b6c3698bfd17862d34600849f0b4a19b45f782d709d2002428b81bf070e2fda153c2d70efa00144c08bbe82cb05941538abf29c6132454d8abb1552127c85c92c315690a9e15394e30992300416b92c314be215c5f742a7a9c60bd43be8237977e2dd49ee8a5a82cb00140b28abf117a2a2454d8abb151e50d41c084011b6610b455a416582ca1c5c5bc8a5f2d3a1d348c94165846e0b6c51482db05a644d451d85cb05ea0a9c1c0840102ca15a4b338bbe82cb0bd441588270f1644041cd816505850a9e5ba8d9f16dd08de17a8213054e172c9f28236854f2cec124c643169108de5ad888516c102462b186ec805b08dc589809100be))) (q (q (ReplayFast.packedGroup 6 0x2efc34382a108262f0414584c1017209dc31d85f3062a58bc5dd856d07cd0a8606982a71786291c5df868709ee0a84175854c854332a4145cbc106a22aa2142c063019e2f0c14286870cde2ef46aa8bc0850b2f545fc82438cea08e63498d5480c7033c121823900c6034c17082a103670b4c36a84f70de61bbc89a864b097a133451c94f123b22194aba81b304f209ec80d92fd050a0a2cb00907d1e12050488b42a185ae0b8452d8a1b14b2128c93a890280c7034c067824304721a443688063094619bc15083ab076e0f6487886f90b3613a419d43d98f72201427d86ab07fa15543e943b78bba128cb5e91cd0aaa0ff440691728757034c067824304720a8403180d305e219bc251968710521f1c3e542f1940a2c3a150c063094613dc17484bd2131018e348806307562fe4178968505410bc62ee86032c72296c5888b49012e0bc46e443abad0e20a43d087e11725018e27b927505d251d40e6806317f21bcc25e84cd0826492a031d687105620a43a587a10fc20eac1c285e508662e94521806315450eae22c833394b62fac63b8b488473033c121823901a6128c27b8332854b1f1c32c423981a613dc52d82e1076e0bac152854d070a0eac5fc962b04ee104c2ef83152c5e08e42a384cf0b110ede52d82e107562fe4654869114b62ffc1a88aba87575a1c413870f28722ffa121c0cf0756034c1168c01094613dc58a86d3097a090c5cb43ab81a6033c27b8c0109460cca1cacbb1115229121a1cb0315521df45df433b87ca2bd2199c4bd2dc10a9634882a1962222ec55d42439a4e13a2067c0d3019e090c15085df23b200141758865083209ec43a42a189ee1b642ef91d90c060e1400287c310ca170c13d821d01360a92121c343177a00141a182a1048617b45238bc106662c0a121c0d3000a13dc121891522ee133c0858c612c15090e15080cf0686001415385ed148e2f0455494290cea5514135881d177246343a585e30aaa0cec121434385420014069834314de2fec1db837f90361e843f08b9086870d0c06943518bf613021a1d687104e1c3c41487a1000a50a417ac7e11729033e06980cf000a13dc2688a47167e025c6ee82c1aae21d9c50a40cf800a034c15080cf05820bac17a43138ece230217ac4f709a208d484e42c188b232a416084f709a237745a5809714b90b06348932b103620543d090f10fc21be42fd8a9a854f0b94228423585c20b5c1728a22819f001406984f709a20a9c0678bbd05d62f041728a47167e101404b8234819f0a9c15082c117f61a4499c8675019e4a1a160d687104e1c3c880932b14ba119c58942a785420a9c5de8bc106a20ab640a90f123750a9e15082a714de2fec99c932b0cea2074465874b168e29642cf85fb2b4633d455c42a781a65a1c413870f10561f743a585ed26562974153917704ce5b2c5a542a78bda0bd4b4e8abc854b133cad242a1800a034c6018a5f1786441411bc81b0f421f845cb42359b765454849404d809a297a0eacbeb0e222d220e1ca591452295451d8a47080219ec0828236816b02d4174802c827b027c05095152b3a58e400c801700da01ac31b85ff2b2e1632069c05f016a034c016410194be2d341ec8b9681a7001417488312d1a4b242268108816b017c00f970d0095028e2ad837e8127180ca0d8eb107ed013604b8b4c8097007c02f804b0582137c3d28c03009a2af45fd8bff14ba0abc17d82e104d6423482c830120f1013626f804d097604344a88091a836233a026c4df2b0e01343a0404b80be00b400f82c1012605dc025869301222fe433480a305ca0abc370881b102a1d7c91387c721e2502c0808c050f961bec1b39477155a1f8c15240a397f219a436784df05ca0abc0518bf1016a169448a91772386596cace8b4714b25984b7540b585f61bec150882881472fe4334813d1572070c52c409180be007c16080930096024433a805f005a50b440a90f1103617b426f82e5016a174c8bb80a304ce231428840b58cea50b440d875f00be00b409e853b0af2502c54c409180be007c16080930096024402f85ed0b9200b426f82e5285220743ee80b50a220ff430f826722ee0e5205ac2e5072a028e26f9579120a596a025c05f003e0b040518bbd0b92012c058cac90fd5028e02f802d003e028c34982c101622fc499585f322fd02c62e4804b06261fa2025c5ed00be007c26f958700960ff420e84170c3e114c30e404b80be00b400f80a30d4e012c26f9587078e3b0c288850f12a212e49d780b50162134c2298945071e0c2c0f181fb0402099c92a8c2b1aa220240698365032204ac59a80372b25024600f802d0122017a049c09300be00b400f8bfd178630049958675055e206c3e395c517ee024609e80908127017c00f84df01260eac13d82348147137c05184112a2a134c15340a38c12137cac38ec30a22143c086895109a602d4058941b25062514404834303aa0534010409397fa00b402f932b103a1d2c40d82e51786007c26f8093157e02e48bb813d0146099c5fb83fd0bd61c72049c75f0f4217c433a82e50b9224e449e83c7172e4f1c52f810525c621b422a969d06be0ab404945d38fce1a4c8c286fb155a2aaca908aae872b1f9c1ca917f076d169655c87c51551070e17d85fb0bae070a2d0c69918f115e62e482e50cd248dc40a90f11036) (ReplayFast.packedGroup 6 0x2e47348e2d1cc6072473542a1854235640ae8e968543059c0ad8d7885170a2c6a6815d1d150a2e0b3815b1add04c61b1828a824b235c0928130851f0cf4322422780fa089a098cfb7026204d475441c39a82070c710428b86ba0d94865428586be0d9c8644227a822253c08c8158842b12dc25a807483eb146c5e241db9f7a3df40ad8edc83a315dc1c841c382ce37aa02dc05d00b60ad2046c08d004106d648881b50ab906ce0fe915e827313e409c410983b60d2c1b5915d0b561edc3b0410197f20404084932b103620543af911f2c96502c57d410996462eba080ca810c862a82069c51b2bf902e601c80331c9502d6086810b275e5082031c3630955007e0708a6880171a3c45d40098016034c00f805f016a46540318009014f177487e864f2dda0c24b46827b0211007e069800b014e13dc2ee801f00c600149028c552aba191c1699637042a2efc3ff8b0315520ef45dd40a7803e002c00280a702022c1c174927528ea5a340e680b88203002c002801f014e2f5c0058005003e0b5c0318b690bf2298452640a78016001403184f709d613dc05340d381a6017c005806300120ba4183968d1062116400296ad0211034e0058005003e2efc005801f00c62d845de800509ee12f40808437021a2e1443e80d28203100c00284f7097a21f486f40a7897a21f4873401f8016007c0e180a7240a1ffc0028b110da62fcc34a8100814f002c0e19205000a007c27b80a700c6074462a91c10bba1804aae86470ca658dc10a84bd03660ff43e08301055e0af20d9c4f7099a001425e86010bba1a2c25187ff0daa07d4a88839f0b86203c1138b0d066e06cc57a42278d16128c369820d0a2e0cdc2b5904303a62a6a106c643171d07d630085dd0daa1f04aca86010bba1ffc36a8dd11fb2059c0ae8f090eb63e520e8c68b03ea2e440e881b283eb19bc251840303ea4afc5c741d1866e2fc20e1c00b000a007c27b806309d612f493393cf18021a445c9849d1a3e15aa080cb9317e6145c2b540a78016029c00f8063240a1ffc002810116e22bac5ad85170da613a2080cb5f15de2e0436982a0814f002c002801f09ee018c25e80a709d62d6c5ba8d231a3e13a2053c49d1455007e00f802d0ffe002a00fc01f001602d489a805f232a00b408086d10d2217e40029475060e0c2437892c92d1a15d415482670cf20c1419985050a06065433780a70386177488c820d0b6e18bc2aa81d1093e04141138deb07923c020e8cb3b07020742113c49f256a4f5c35841d194762e34170885e838729645a38be90e222e42053c615014e070a00fc00b016a44d402f919500c6007a053c2e10441007e51a8b5b165e1c445b7400b814e2f040058063014e2d8400f81d105ca19d41138bbf177a4e4462a881b240a191c3af87c717760abc60292a9051e155458c8bb8844f19d427b8bbf10fa5c2a0e8c2e500c6007c00580a716c248d454f92050bd21a6c5de8bbb04c6100c47185550aae1b0433f8bb8814f002c031828b014e07420fac49d0509074600f81d117fe1a2c0fa8bf5066e06cc5ca41f58d4231545fd8403094619bc40687ca83a3007c91a934b227648145fd8abd17ea098c20181d3066e242c82395112089029e031800b0516007c995881b0f421f8440f87150f8e20748fb82e50cea029c0fa82bf062a0a9c5f981d1044e2aea18ac37f26550afe33a86a118aa0a9c5fc41f5a46a44ec55c92050861029e3ee8791003e13dc0bb85ef0b92100c4cd970b0c3e5aec280855506ce129413381f5035a0cec498892d0e36486418a8bf32afe0cd41e983cd07060afc053433ba69644ec185920505664c5408684cf15362c941464315a3ee1e4419b9171079a0f4c1c194988517018c5bb80630516007a17ad57f16190a2e995881b0f421f845ad42378cd25b9a005c2371782018c005823705162f0c995881521e215943e78ae885174cac40a90f117860a2c2b291e311aa2da45b287c30d0e5a2c37c8b670bf6177c546961f042e245413b941912690a2e5e1932b102a43c4230801f17864cac40a90f123c620743a5878b05ca2da4596828b16ca1a1c2ea86f9146610b42cf859d012e09dc87f839b038a0ff4b018b6285172cb427b8b67085e13446d0423780c6007c145823700162ddc5ff866f24a620a43e382a6846f002c031801f046e4cac40a90f124a619d4995881b0f8e2dd4153c4a30f950a8628b86950ad5002e03182a1054e2f0403182a1054e007c27b932b102a43c4275800b0bf2463a005c01f2656205487891e3177613dc8dd800b16cd0a9e1538315003e494c41487a105e90c565bb82a78cea21bc995881521e2478c9298b71003e13dc275800b16e50a865e1828b846e300a005c00b23710a163cf87e0846f018c00f8237265506ce3f093532245034e0828f08819f47a49c840b985422932031c2a3019e018c05c828501a613dc0d982e10516104cb4284bd054e0d0c5e142a785d2492a145c0d309ee225c5df828b178506ce14280d309ee29340d982a714320ba425e8a3921310a9e5028a50850b2f0c1428a4705c20a9c1458bf92d622c1a153c2e10bca0e1493a82e9086651d4b4681cd05422ef45dc885715510a865e5910d170d0a165e18285177e0a2e5028b02850b291c93a82e908b251d40e68b3f18ee2ee205cc28500c6033c5e182a7148e)) (q (ReplayFast.packedGroup 6 0x39e08b8023029e053400486d90326001c8a784db08ba05dc92395012ae2563c06296ad2bda0c24353869f000a000c9fa91b5025a02bc07386bb22920426bb790e51fc643841428d3881cf5dbc00484db000e1a7c15486c1153a19fc069cc0d173a29946038296815f48fc31b87ef0bbe1ad418b83ba804700240118117000e453c26d800505d60c245e689b68047002426d8023000e045c8a79309248e02bc003800909b6045c8a78023028a131c984924706e60ddc23b846f06120bacb0586e90dd60ccc26640af860204aa011c36d05d61b5400383010012139c26d8117032a2bdc0c9914f1852582c0cb86e90dd602bc15f8022815f504412d81f527d5008e1b682eb000e045c8a7800909ce136c272819515ee034cb0586eb0dd2064c61481970602214c8bd86d528220aa4057891f00461954afe85e90366184c5cf8551048a2ae42aa84030cde17343568793094e0e52011c009000e139c26d84e5022e065457b914f01a6064ca08857506da0c048bd80af2ee61fe4175960b0dd630a40cb885300865ab436a802308ba05dc37f93eb0c262e7cb4194f7048a2ae4073821f080609b40d585c3169e0d4c1eb40d38012045c0c984e709b630a40cb836d05d6177430a800709ca065457b83010f921b548a794110aea008c096804322f6582c42986e9099a034c9f58523173e02bc1229773072257f40848c4b0afe2d3c1d486210646079c1aa92988723002427384e5048a045c003914f22f602bc26d960b099a50442ba8195090e15fc5a783a918f61e8cbb68a9a86db001c08b8af70507453c0954117822e06b61b68808822f045c00281ac822f002426d8007035a072408b96ad05d20b3208bc1ad06da002426d84e7000e2d0c08b848309165ab415a809b040e0a0c1848c29142a1b5460d86e91c0a19921bed6ad014106b61b681ad00110db669080068417082cbd68590835b136c62b41ab835a06ac39741d59726075452d41f58d4a07d2191c3231fa90d36ac792932ae10c9634f84b126d50a8634f867d17a6000c362429f853e40b214ec29d2d4e3dba14ec15f02d635f2114cfbb04523dea0cbc1971c0908a60ae8db684433e7c7dd419da9fa04aa024c04925362fe2098ca8b02c63dba095c12b0441046611a841e80935bcc5d08fe6800f001c0248119119d04ae1148d9102da3aba08cc30b000e0124a808310809344aca09819c800f0c9418382e90616001400484db2c1230a4003804903262e0ca08917b22da2b5c150834c80931b54004845d02ee0af440488a10dd24954a0d8131076a0a0c0cc8c2f1c0a1fcc02481590231001e00484e509b6001c89593af0256504c1b38a4906d20a747e7436993520574507434982be3a6a192c00909b6133c15e94131706582a15eca1506ce179a074cf3301d23aba150c29b0ff10a7650782bd1352057414d8f32851f0a8463841e59086306c874419b8a22306c286415989f259b47ca412b886e043208ccf6f076238a2089c2bd1522246427c8f53053a4122046c64d0cb6195432f95c0800f02340038307001258240958b83061609e401e81171282044c0f282e90bba44ac08c941102b245b4045819b069210a41df83731085079689585a2822709e41924007861609dc13c81e50256023400483070342561cba696b705d2504c147800706d2106c4ac40078c0600142ee86d508f611c41b6811307d20d1c2a987d3000e1634340866486d30794004812b061609dcb5b85dd185a2dfc93d428f8922051c14740d38bba1b5435285ff01a50796095808d001207941b4804108f611c41b6830b04f209dc13d8941042a5a5c18381a10c060f7c1f482eb0aa60cec60a85db0d050da60958009061609dc13d83692e0e50ec5bf84d286d304acba14245879629d20f5cb9f20b2409c1228e4883cb04ac04680090922504c0a38041061609dcb5b833d1281066e18382e9061609dc20383ab03ca07ac76a412b811a00240cd812b1706136c1a4c4cd2c1507a620383ab20f104ae004808d032a04ac60e846f17060c2c1be9413060e0ba4a08916d0daa5e2c48486e92c1504ae0468195032600245c1830b04f209ec1be941306921e9c095838f060e0ba4a08916d000a09dc26d86152c12051c2fb8353067e108c89e8c29057a21840118b4f03d2102c2bf92ce8693177c0208475028e0da4494842906910df6046800909b62e0c2d1819ba8260236046941b10120024185827704f60234895810b2ed25882046c30b04f2002404684db03360c9601e895f12b10236185808d2b3a0e6c0cc408d861609e40049609033e48740cc8307185e045c8958483091610a404686d5000a1d24614976f1c0a1ba4332828324aa2022046d21d061609e40048199022e10a413d8075033e12248958119185e0c1c17597550f8624d41be832501190df636c85df2b2a188c1be83b5142907661c881d887570014153439ba25620221c8c45b03c10e0e7ca815d1bad0dfe070801f2b410d9e086810b06c301a4a5f435d8d3e02d21abc6d90ca2089a1a5c21d11bd0d0ea0d825a86771b64b0243338ec2305c2d5412d8a6204b20f2c40703c90c5692a830285170a2c6bf42bf890e120448442a7855e2f82142c36306ae435a0e4d3210d9904c61d784cc825b1e2451b812d1cf902e6a0d81a0807304c414290dd06c2431a019c0390066) (q (ReplayFast.packedGroup 6 0x32c2f3413b988230e465b816d18cd022e04581528263149cb1b412f8cc216ec00482c905d20e8a092c94d1975032e0658283060e032ea0980ca82332f844c789e512f623dc4f04113930e26f44dc89bb12ea23dc4da40d388d227ac4be89f700ce23aa065c00905d2168a021c9e313ca28b44f3403f807e010c4748f268187283c7ca408da0822ccc7a540818c4618a4a7b407f883e04c41a48eae80f701c403982b480b7265c4b889992cb22652029cfcf1de6056c7c74049847e162c11e824102b63852021c18102fa3c5201fcfbd1e8605e47be402381864de4060400d8c6e1cd431a4009800e05540048023060203a400480230602038400680a1007e5574935971f095900fe0038155099e2372006c00901c2008c180800702aa13c404d92fd0142005c0068015254623741dc803f0daa49ac325837f12c61844256403f800e055408c403980a6098a011c05b000e0554404830700b6010c00492552b3a006404082eb0daa179401180392586307caca860f0c1a20e438693bc8073002402180e1060e0bac02d8023011a56742f29255002e45b403d8015000e05543748c1b076a08ccabb807f007249dc0914039a40a001c41c804504fa00fca67811d03c6222c22e8587007204940aa87f3009200cc06b8be105e604ec2a58f9480ff0384183808d24aa01ec003818500fe270a046d321097a49dc13e407fa40a0bac3749255002e56742f283b52aee306c019c5870fe605640244023800e055427884ef142a567417586d50bca495403f9155078e005c8b6838f00f6038400386e918360ed411995770b0e008c23c84890c7600cc13e81e30b0e00e409287f30092035c0ac959280471174011405b86ce016c18382eb0dd64ebc895808d0daa0024021800702aa2924065913724ee183c13a865309da20440c2847c811b0d9c00381550bce001c27784f1060e0bac004804302aa1ba4375811304e61334046912b275e034c22e83c70daa0e14085801b2b0230a40cb89910047061401141138012010c065c045021902566f08fe702ba3e72021c00702aa010c404800904f602842ef941b0136001c0628277060e0bac36a949d0ca6307c62a8c1b09e207a42dc8e048087002402182eb0bba1b540038367225609dc089920518aa53bc89e865309da0f0c1e393af025a032c3da83db02aa06141148a49012a1aa409782f31f39025604a845713a104be35484a30e51032e00380ca825b58041c288250731032e0aa81851492032c17989a3131e0bb47c741138012010c17585dd0daa001c1b3912b04ee055427884ef078e11749d781e9032e0f0c089862d08260614114872914921aa448f80951b91044e003912b09de4ebc278808d01a644f4003815504520a9c52480cb86d22a42021c367022500260658009000e010a089c00702aa03a614e818c8197348418540c58c02180c27840958e8a26ba011c12f0045016e00381550bcd010e0aa880880130c2cb56830906160bac1b380090dae026c05085e50086248c3824043a40a005c00380430dae05542d88a1505d6506c003815518361ba41da855d08ca161c0c2877913b1010ea77873c8013001c27784f102aa04b4175941b06ce053402180092916028404f9515002e005403f857500d61b5422e83c7142a1ba4375805b0e6206141e890f90ef203143944009800e13bc278815505d61b541b3941b08ba0f1c0038a150dd2306c02d80cb0fea1fcc0c289c3012a056423a8008812b3dbc7998e29109e03a2021c00709e204b4175814d06ce05545438367000e13bc2788155142a0bac1b3941b0dd2306c1da87f505d6010c23a84790013014c31d818517f22fc434480088087216c11081f30fe6010c3fa80cb0bca0e3c36a83c7000e049404a82332c26161c0a2409583f206d408984830916122404a86648227061408989c2829b07b44329514828b1de401c840a825f161c2b3412d800e13bc2788155061a04b489a836711ba306c0f6812f04164dda097c5870ef222b420f412d861a001c0aa8235083e045e0a0879b056904260a082b481a70d1c37f40c5912227aa02dc489012a119202cc99d1c4500963fe82fb1069008e5fc89f9140a2692004c00713f2264c45d89a4800f016c02c871f001201640118007004a506c1a6819e80b7001c01180590012016c2648973000a0df202dc00900b2001c012c005039100260048023004a0d7402c84b100062304012800900b212c4267402580b20094069871e804b034c02c8007097e0314284805b1a4213dc0a2817727da0ad40f1820309a60e3c0d6819115ba00944298b55169e0d9420787990eb209c4bb98a2f0e4d0406690880881a7506c02dc05901a61c7c06981170292001c02c81450012008c15a8203097e031425796ad125e4fb402d8d210a1218dc56e830903423074917825b05a611cc080814f058e305416284d30d0606f41938c4281a7001c57b8116818b01640e4800681733bbc0b38fca815f0d6c58a4059800e008c02c80af229e233a057c1ad00b3008c0cd941b0012008c00382a903ca045c92395012ae2563c02c80c52d5a1a9c34f8005179a0d5c11388e501720c249fa80af0212121435a8849153a034a084c009000e11740bb8fe32c1a04bc08441178046067a073c363242e018a011c0e70012008c08b8007229e136c2d182e90255) (ReplayFast.packedGroup 6 0x4dcc52f401f89a6007c06942398cea08e44ec89db1382272ca16824390361e846d3423984862fe45c887bf1779034e27b804b0a22468c14280d3172a2f044ee8bff087a127c11c8bfb2aaa2af414bc5fb045d08e624f8691087a5a2c4148d270ff5034e27a867504720a6c06989d913b655544bc829713190a6e5df8bbd2aaa291c554829785ce5352069c0430cea1a4414b85df2aea55542aa829b053a127c40c8d2b1fbe4f4406981831ce10a7652d8abb2e2a4a4214dc675153628ec17f964c852f2fe42348b9102aa2c3c24f875c850b300c02184f70096144427a8385025a2e5c5e189df1802127c345828517fa177caaa8a5f157e4a442eb88d910362c543d586d922d60cd41cc4285980204bea16881b0f564e3a096c6690ce62eca00fc04309ee012c269851109ea04bc2ef864910ca180ca35801f025904be27b804b050a0a5c6018bc117f6277458985ed025d0a5e27b804b0a22468c14b8c03172a2f044ee85ed087a1a4433d870126b220a45fa87ab0b424b7c5f6429788d227da142c4f700960a141418bfd177a2764587812f05ee167c2c988b4851f0bbcb4a428589ee012c28888a5050717241218b9717865b6c1728105269e243c40d895b2bca14541548bf710262fba136c0430c0616bc2e0826c84e316bc2db862e843f272c4eb89d9043e276a03dd2050c1e085c03d8770828313dc0a042418216043400e824084db034c1fa425b834e1032129c1ad05a10916648859525090906038832a847f052c589423d85ca2772119c49f0a8a03fc14740c1a25606146908a03061609dc0604227a37a05fa078d2a301e20b2a112c2fb131908861788bfc843f19a4a16881b0d9e17ac2ad845e833f03b40cf420b93b62b444ef4203969a10045bc41f5a67e07d2011d33f004606120fac17f107e2bb20f6c69313b22c3c6498b7283d3138428841e789ee22fc025411f823e3ab20f2c8af0086037459c41cba872072ca1640ad8dee1502050c0a12b3a01ac05641d983361dfa0e5c2df0fad06d678e8d6902ba3cba056c7d5013e028412d8017015906ce0d989891eda062471241b393123f2a0cfc8090faa067a05cc0b91b8906b63278a3c83371f540cd8064833f06140cdc12127de048a0c0c75103b105b619282a082b3310c0cf414d8d2a1eb209dc9b711b904be17b82aa8087010c6974125812e224a021cd33024a010c0044125824a14146994125825e049409d814d282605b20a6c1250b52192c87e85110276271c174814c8277132402181aa824b05641b381252a0204ec03e80432d5a026a092c1ad024a05663b084d28277010c2d885190b52146c31a858719bd049628884f70086194c2d885190b52146c09295010c6a1c142c3872119ae05040aa84690275050626d804a8277146428d89f113ee4efc4f540038962000a097c5031a6504962dd86611509010e02193af2f2e3484021c12f024a010c39b412f800a133c69981810276140c09786f48277194c32586c50276050408381588277194c325818103960c7432f85a9027604944e3850506662dea0c0c1810a0634ba0c0c18102b316ec0ac866105a106060c0807d193e192c32986c10b6216a4a8086352e8a491a0acc64b1a5e194c28186c51a42192c69786530a061b140a681ad060205340d686530c9634bc28186c10a0a05642d885a90c6a0bacba2819a835b1b9c6398c9b02c6319a0cdd4e30141060632985b10a32146c32586c10a261b141bc851f112a54bc9554159829a1bd428189c70c96194c3f6414d82aa13dc26d802c825f0494329864b28de453c362411981c2007c05041178a92148a006c6010019044e6e49013044a4162084d1471011021e30085df01a64bfc04340d387d6180c1f194eb0c69032e85784f9216d03166b28f2b02ba3c6204ccb3105360a7a03dc2731199016e1c18fde809f0054091404981de582a021c1cb063a55c4ac78a24801304bc00480cb030201240199113009e193c9358042809f1b64b7682cf0b6e4bf400f96b2809300cc1748008806700cc0c080cb00120b3404c92c880870284ace96b2806700cc0cd80cb00121b6402187670f360e9c1dc9615035a013c084830a8087002436c80cb006606040d581ad03360ee41da92052eaa306c0038043061615d403d92a70a661de4069404380121b640658033030206ac0d6819b076a4e4cbaa8c1b000e506c0709255003e45b413e8045141a005430682090236193c29a818501a6044c08c84030fe500ce062818100125d540cd80cb036a0ee41d383b505a6001c024830101c22834327855d00661e6c27888d304f900ce00380090336032c36c801f075e0ed40c0941b0442014c0e480430536016c305825316625c74019405b82b20532024c0cb0616045c185818100125d54065819b05a61b64003941b00a6216c0e496ad14ce17a40d983430092016a0e4c96f030605f470940c5833606d4065951b0336002436c81b50196505c00380c4836b13440cd409981325ab418a41ad8c02177c1d095950c6906ae050959d0b29068632b8b288337032c0c083671429046608c89e2832f0aec460404380862f820cacb83256605fa0c0c0cb15ee2e0a0b6cc53197e057465a4145876614aa043c5c30ae6021a065c0cb028a03a20acc68d0d2627f20a6c2af132a27f44bf835113f5051600482e9099e))))) (q (q (q (ReplayFast.packedGroup 6 0x4704282927d24da4bd4a9d811d02aa06cc10f411da5ea2f248de870b043d030600585052696007a029c00b0a0a52ac00fc007003e002c26985050822109c1d789dd1fca377c0ae805280974ae4385401f8016007c21284d2803f002c282804b09a60e7c1d683af003e047433a812d018104765fe8c01172e2384a14401f884e1084003835d0822202400f815481bf4acc18540b181ea492495891dc8097002c28284f701be104421384210096047411c84530d92155405889d917222ef40cf8b7281630ff42e485ed016218620cfc6c90aaa17e421e86cf0e02072c4148bf1102616845f4411d972e2f0c08e9271180104761418bfc81bf06d427b804b0542002c06f84f7009604740cf820b13b1067e08e800b083a105c0da84f70096114c364855507fa26b44ec85d52d921fac3879437060d047600584f70096141408e94fd237a1c2c041815301de233a08ec19f0c2d037e58b84f70096141406f8617267e0474404801527b5037e06f93830e15037e06f9284836b13dc025800b0a0a2f0c4ef81111eb246f40cd81d901da06d2021c043281d00ce02180328103010c040429d80860cea149c0430e7d0a4602183a4851f010c48d425f8086267a12dc0432cd509660218c3e848b010c40840f3808603ca11fc04306510886021825e8437010c1494213808611920f7c043078507a602188d283a3010c19c41c3808656520d3c0432ded06960218962831f010ca7b414d80860962097c04329e1046602193f281f3010ca0e40cf808603e2043c043284501ee02185c280a73e6c7f288cf250a4cfcb87401f80861b64229869f0d921b2c372801f0a8607442e19421042e086c1a5401fa3ba4942005c01f0016134c28884e100a62e544ee8b13047e01ec3218bfe80f713645e084dd16ee2c4c27089dd227601ec55e40538a22033c02984e109b2063404380d3ae92276a043c04309b2137427086d702220a3c0978b1115d61804aaa952f010e127c0a68119014a034a0c6c165160504be339828f162204bc587414d95520a3c53d4053819e144426c84dd09c248e489d82e5029a0b9402989a1139650c44c6414d8086144427081550dae1804a9782eb02320632029c14d177a2aa40298b02829b10f434c828f161e2bac53d85c9005e095448787af161a145496f8b0a819f144427089c115ea052c0a68b9305be033c3f2414d89ba2d6c26c8b8515ea13844e0913b153601ee0528213031d007e00581e9001601ec28884d917824f4c28884d9178213745bb94c5240a2fd4a8f85f5066e05340e98abd2276007a03dc00b00f6134a069cdff2256070a03dc51109b21374902807b139627044d989d7087a1a6419b85170bea034c4ed821f093e474c2aa880a81a748d44b089d880f7010c90294c50a22136426e86d701a601ec00f81e1034e06948e980870aaa07bc5dd8bf3156e127c17c964483df072c5548bbf05f20abc99a41cb864245bc40041a5834a11a20d3cb6116ea2a3c5b8849f05f2074c81d407ba40a44ec91a890b08d2172403d81a58b9206945dd8ab7087a044434c810505f222c4647912b18e906962e4934f10361eac1908aa905f24c7203dcb6116e210f403d40d3a40a2e145ad8b8f034a007c06941a5a276034e12a8a9a80f7145c48740538b92236200fd393048a01ea005c0d30016007c0298cc116ee2ffc343965510521d7c5ff8b950cda041415784fd0521014e00f869f0d4e002c069845d09ee13cc21d8b95126624dc4ee8b77020a19ec029823f16260bdc16b953f28fe324c3b981a5034e19043d0875f079e1154435975103de5762029cb770bf22e544ee86d90e0220a43af8a5d05c221b4ba882a9038a537c0d6884917d9002e00580d300a6072c288814113b626cc0fac2e50e2507b64ed97491381030633a80c1000e206c4ed88b31381072e660801e830308845fc40538016034c00f84d300a61442096c0c1102a039e8789370818350b49a6405382ee135c0739555018205540bb80ad03ea014a060d55509ae19d427b80c1025a06042fd82ff0a7e2404426882b104e165c2e787530f221c3c37082d328ea072c052932507aa099c19a8637061a18cc2aa82a907f22e3a0e5cb7128922dba0c0cab705fa512442685cf156904b62ef861523c620ac41391f70e1e5c8cbb186e10dba2174169859928ea0604504833103a6157c2b088031f56096c82340e78cea039c09685c903962d4440a8ca5162104b65fc8b73161e0b7c38940e79a1611a2060cb930d260a72005c0d3003e134c22e91a309e610ec096815501820a842ef955528d626844c6800b13ad0306353838f09ee07b430a85df2aaa51ac056890b01ce052c57a8a7b161a0304082839281cf3d8c7c38f85034a069c07341ed85ca0a9c3398d0b03d90a9e49f8b90825b13cc09682a10bbe14a4aaa946b04d219d448589c112f227544c689d70d26071468081d3070e11247f642a193b20a7e4e0829b8b9217b4142c6930ce654f2096c511087624fc23485df0a525554a3582e5025a131440d88150ebe43c498d8b6f146a14540e28d091a0104b65ad8a9b171e4ecc51d40d39806034c6008b9711c204b4bb18a5e81a7007c279869f01a617242e78bfd0a522fba069cb9705ca277c9a7881d103620543cb875f223e126436494df035a155406987e51629034e36c884917de) (ReplayFast.packedGroup 6 0x12c40de84db108200f401d82888023109400884f30022538c0f34011a46a004c00884250c9200c434f86b3006a13d428840358bbe180c0e18864806300c421294e3001500c600980110b0612ec35c84b1084a00c402b80c4806348d400980110b0a160c25d8817096210948ec84f511b6010486d4013a9c6004c212800a802700442bd88ab29c612c435986b9275e140c0f3830501ee1dfa005c00b0a250046b528425159600441e08513097612e4009805d2f4d004eb5284250022144c25c8acb0782177c1dd80e1128a0804a86832f00324952008c011084a00d2008c4250bbe18bcb5284bb097218e413c801300225e9c1e2832f038e00c201ad4e3001500a6239847108861114237865b096a1a7c25b8a7d000612c422e83c707e216b42e0838521fa222426590e120ca43648668f55006a10e406c832d00521e140ec81e300aa049ca498f0e83b312dc25a88172bad073e2658768839700247cd40f981f248b20dfc01b0a19014e2818052837b00f48f341b584b21a6c34f84ee835744d452a419f85fa458c98d419d8036142a0cdc2fb0d2658ca0c0c5d72ac105ce8f18bf082cb4a2426484252a5e1a04455959b0c6e17fca5e837500321634035809a80b7140c02d41598bba44dc8e6927d0c8e1414b1b414f8bba09dcb5e927d239a53cc08b413d895e12cc4a0412d8cd25182025c01b0a12009425984af009504965388b14821f04fc24684c32e6a0dec56540918a06006a012c01b004a140c24d809113b2270408789ca81234c6430b870b28de024208ec1fd2b19009600d80d3004a282c2818509018a0494a3a93af0d9a0472092c301275e531408ed16d188e4202062c637296e0c2a025c9412d7218e2012c0d30036140c012804b238220d2025c503018a284c98c804a818b49f406240258036140c06986f7023a009485f411d8db65554269404b8096185a084c5c50cd21554a3040d38db6006c25881e7003612c4069810904c62e5c2e4826309365b6c33981052cae4d3a084c01b0962034c24d829b170a04244e0410f8ce650b440d87a1274d04262f68d0b0c7a08ba069c01b09621b6c0f380d30036140c9a584bb097212c498c810917fa2e445de849b087a2ae414b89d88213252418486b706161af407b861713b103de223825881a7006c25d84b90a122504503863881a32ffc3218b12815b0bf41124025815a0092062c9df172e297c5258b1481832e44587864317f102761b88aea803f084c362401d872e2bd200dc007003e007426480af003e006c00e805b013a27040698703139619f441e869b1d3a25a436089d7136627542aa88010cee174418f8524813b007c00d801d00b60344062805b0e060554002816502961b4c04e80c114b5031600f801b003a055402d84c90bba031406887031606001450d8b11020a19ec15782e12b7e08ca068c70315ea2e140028b9305ae0bbc346930b02221dcc913969a818b1804b1c405b8992016c057cadb16760014124405b80b602564e0800501a5016e2648095015e190c02d40c185ae025c053405b800a052c02d810526161ddc39d87bb02e502be00282ef17261a34a9f8773244e5a6c0878111170a136435184e30922144497a96d0812b2c3c57a8105000a2c4433682af012a2bac50d82e10f1a464a04ac15509ba138c0cd8b030212044424f80c480df00144bf401d803e1ffc00dc01f003a01bc00d84c9135a25e42ec80971342084416d89c102aa177400281050cf61c4454189d5037e1a04afa813d0482202200dc4c9015e177426480050182006c04a8a2916920b6c3438c9327be2cbc9018a88812b0bdc0a5810505ae54fc3bb873b02e6025c161401b800a17742648adb14362c4404b85d905c20414388868716161a0409e801b0a0a4734a248a7b161a1bf41078517105621dc3a5809515d5030657a8a3b16762e4c0a582f705ae1a1c18788fb16b6480c54d40af962a2e5c5388a5f009a0b6c053c2112ce101be00f806f003902561188267147d01be26482e9014d01968ce95532b2d006e032801b02163572032d5770482357200ec01f099201940378155000a025400e8b48812b055400280af003a2c444ed8b9314b60414092405b85b6296a00ec00501821bac3748c1b1012016c080810d021608a400e801b0d52565cad880948183545407440af800a02bc5cb406f80ca01bc174819d00fd01be17494131a4204348e38b3680cb0014264806502aa03040378b49140a2b6a037c0c10a2200140c080d1140a17b42e5800513b60bdc0378bbf14b6135c88e82db04222dd431f93e281a300145888af52d1620ac41487970f161e843e395b51616178434095db14362c0c8c984d715d5030600297ab000a211c28880d10b962e5c58a86d314e2030426b8a5f04062de41088ca7232217bc1c0912481a3001460040c18da62f0c04ec49f195613a2037c0f714b5019600284c905d206acb46812a803f002c00f805300ca13dcb04802c80cb325c28292f5262222fcb048a1d2e320b1416394ab2382053c323865529f22544038806f162e0d3c2c781df07520c6cae38159039e06f2029c11d00a6002c282801f01824704282927d24da02740aa89dd00ca4cfc26983af10110276282927d24da4bd4a9d8707179253148de864709a60ea42ae8587013a03444ee411d80a6002c282801f0182)) (q (ReplayFast.packedGroup 6 0x376c04b8a1a825b058c5888b1303022bac11b8b09192e2684088812d093e01da096c6690baa1a2c93c812d103615543d5846b066a0cdc17a41819622060421f8b088303058c0c082a302aa0e3c27b84d1094611748728f9926323f8c7aa8179134106060b184a3162619a41ff8aea82c749dc581410ba2564ebc086810b092a01c49564159887a145c34a824a829f12f423e90e682273d8c0b18ea2807b442441482a5007904060ac814e814b18dc289827b04f2054203bc033030201a60ec805d80662bd400389c102aa052c02e82af1ef501767c781c92836040200ec0330302007402e8b96803b0074aa8405d800a017200ec03300d2001403b801d172d01de034955d147601a40028b93226a2e340198af51722158c902858705aa4282034c069099d01d6b048263003501a60198af50122001c16b89c102aa052c7bf405d803a00ce02e8033045a2e52019c2e50db601745cb80070066557c0348b93138201dc54d82af05f241a4b5693311ca202945ad84a1099e421a034c9c1006601dc54d8a9f0c1a181c9c68b5b253a2e3c0f080a503a638d202ec007138201dc54d85fb05fe01740028b9505ca19d451d85d72a49017600389c100ee2a6c17f85fb172601745ca80691475017603b8a9b172649d45c6805d10a22e4202ed27500661bbc379864f00ba002484f82e1147501765c68033000e557c26481cd167628ecb768c76806701dc54d8033172e0b4c1748b95147619d42eb819a80670b4c03b8a9b02260ba45ca8a3b00ba2e442f8807504d62e4c01987f125ea2e3a089c077153607442508007240a2e145ad89c104aa2e3a03bc077045a2e5403b8b97000e531410b81131476077c5c891c1110609dc02e9393240a137494285812395077e03b8b9722762e4c5c28675000e27043079105103a206c8fb87ab0f8e077c21f870516b61a849798b8e822701dc5cb86a324fe4be489d803280ef078c17e8113172201dc950864f03ee2e5433a82e527c101de17e82d305d201dc5ca411385fa085c302888304ee28eca0d825d03f2044a0fbc0050dde49d45c98b91171a0abc33541e789c206fa0ecc005172501d633a8075172e001c49081d880eb2e2c2e4913b153628ec13591050e1e2a7c30687eb00ea2d6a0efcb8b170a21f434591730aaa156c5c7957f066a5d020c0caf50302077c5cb4181972a06040f39757147506065ca81f703022a6c9b791fb104228ec8828b94830319d416c913b17261a34157872b100e1abc43e95f1147606044e041f785de078a0f3c2ed05de2a6c64b89c083c7001c4e041df856e2e5400e81df14760b746cb89650ce22c6c5c641df8d261db454d41d9a6e227020e8c4d9092d00a626b802880d319bc343968e80530d1c0144047aaaa012c4174035825e104c01a8047044500ee01d806881f300ec07c4091807602420dfc03b037d031e01d80c6833b00ec0ce40538076014a025c03b009504f601d813c804b00ec012401b8076006a069c03b01a5071e01d8214837b00ec42541bb807610a20dbc03b047d06d601d857c834f00ec47e41a5807625b20c7c03b12ad05ce01d895282db00ec4a5416b8076251a0a8c03b1289050601d8940824f00ec49d40218076008207dc03b08a5038e0c7815280ab173402a403b8076001c420408789c2050201dc0870075033e02f89d280f7180403d40b3ad0e05ca01ec4350df100ee01d803d0309021e0bb8a1e80eb17bcb66406981f62e6c0a84031ae2e27da014c6a50c12469c9bb95cd03fe0dec01484b30166223403a8f5d07e203743f7402980525afc09f93772a321a9430495cd26ee0dec8d381ff00525afc09f80750ae21ae40938031082a06ec88594250b660d041c680cf00d2021c010827f0a7100c61f895670b7a069a014d37706f6469c0ff86a50c125734018951900ea1afc239865b0c9a0f1c22e8029082a06ec07194b102da132c385821b0f7900c6239864d0c1200c41f8935b0b5a05aa018cdcb0c9a4ddc01892fb0c4e05ae93d91b88063196c3269377234e1824ad8887b070a178c1fd807b04ae00c2014c64d00520fca059d37706f6469c0ff86a50c125734258928309664dd4446896700ea0fc41f994cd0b5a02cc44393f10c9a14da093c34725d9011e023826c81fb1c7c28940f984764a8207bc6110ee1032e0658fce81c33f3c5678f8e81b30a4c64440cd853a096a063c6d50bba0692062c7ff0012055447f406981f211fc98c405d8c022a7c02bc0092381010e1bc806907ae010c21b875507c201ea000cfb300ae3de4000906328de1cb4062906680af00048318149275e29da020c01518bd0006833849b000e000483280571b5a031c020816b20aa0024a6f805c80af419483380c51ef229dc60d9061000e4cfc79e941b1c92419c02b800109f20d8c09c845d09da0f1c066838f0ecd0316832800700024e8415d80fd1da205a482a800900bb28040da40419f661cb48a780c6801f0f8c0e84001a0ca01740008f3d007a126c00d4001a0ca0004830850520cd0006020800120ca003c00d404180824192000cfb30e5a4194000805da0c60106281906680033b447d980d700ae419424d83632836006c724804120ba18c4000405795860c2c20480f51ef205f482c4055841e09ac0fb40318c12469c03d91a5036d004e3168512801712c4002800b0856) (ReplayFast.packedGroup 6 0x3c200ac085275e006400a960a8033001c13d8015010a30dca808a6304f64bf4ace809b0712177c03d8015010a006400980090a0e04f41dd948f2892162444784f480f71b5c03d408584f2004c0428009002a144c0c780070c561094a8a8625015604ec39c8301124a051c07a808b019902ae00980850012005428984252a2a504c2f34085a1d2005604280150026042c46740858026042ca808311002b005400393af0036274c009810b1086004c08580851836377c7cd815d1fc90216042800712490216a37801b002a03a4009810b28de210c315862501de001c0714015802a05dc13b8013021653fc41b40158026042c0d980ab02ee004c085827704f602ec4578017002a021406384d10cba04ba055c177003604f401285090026042c13b91c1021e5404a4a94ff28de0c1405580b92efa047a05cc0b9023e0bfc0828aa4821f05dc0d98617021e22ba085c091001103ee009830a814b002c15982b1014a063ca5b80dc814b0acc0c780a481e7020c01d40dd8036144a06bc0250a1d033e0b6849481870e3c16085e7071e030c00380aa81870c4c46840b5a75e144a055c2e902a900d61268982804f0bac0904013a46a09ec13c803500262f3401340438a0a010a050c0b503b500de1f780368133001c11e40878122133a040c09109a1014e043805280c7142400d402f8d9e00ba02fc1350e4500de06e8244804f017cb05805f006e09ec13c80350026009c5c1959d2836018c09f819910ce1e0a031c5df04f2050404c83732b36245a02fc03704f609e401a802704ee451c0a1896b03820c6201bc0350d9218b4bb786290c4609ec13c8013004e192413b81c300be033c05680631e6d004e0a8801b00261b2201ac27904f600d4050827b01f6160c01a82710602192400280370592193c32b80f3099e04ea01bc301026100d61598301004e09e4002818f034e06ec26a80aa804f09e413d80050d3e071c01a830101f60acc2c181bd29a6193c013836b0e8e01e411a82cb091e4aca013c69f04f609e40e38035056606f4327827701f60cfc89e858329a60c0491f82690016117400282710592020401380c30196492c67982b905f629ea013c6a7080e241c8418fbd210a400c817908b026e035c01381f1006e579a040c00725661254249833d09e100d613c827b038e192436481a5006a020408594130a9d042ea098147022a054a01ac005060e0bac13c827b038e1b24316862329b606b4a6f869f247e002c3248277000a0b440918133021613942df83ed006a122426781cf2ede274a085c10b101104ce1ae84cf050d04c60028120813305cc0d386c8811b0264046412d85f20bbc53d4123a5fa0a42090c23500f1044e4ed814b162103e6a0d85e680ff1a7c00186c480f301fc03c88c10122427a03fd09d213e01fc267867d001103a600389d280f3504c03c407f91e2133a03cd3af1f0203a484e8c1b1f86427400d807f1e8e05e484c9095249601e409c407fa13e44ac03f812b0326243203cc45d019d018ea09801e80b30944a7f401f80b2001400f84cf1f11007e4e9801f03464cfc7e7817902ba358a00fc9d32836018c0d98185003e04841b0812280c74cfc0c240598012274c0d989d300b2506c0d14059a67e185a00fc9d3030a11e447688090012007c002805902fa060c6f18e0f1716135422783b51c15016600286a7030a11e4476848908ba28840998b8b089e016403184d5184a1ec41da92191fa63d9470e80791fa1007e7e789d3003e056c0bd8de6803f274c01580091012061423c88ed09163a4465180f90cfa007a07ccb8b09aa113c1da8f82816b044c0af81691d21018e03184ab06be0d6426a8c25076a430a056c2fd05f22b1a051d491101101d6b04826300e902860a8801b02d501d627080750a1901560e28982807b001c0924023870a07a200ec033003a0ba4002803d2ee2465493a81d4803b08b40119275000e17b430a8055015a00742b480a113aa2ad4415826b041e028c0cf87bf0ea6091c5f38b6f0fa22ee202ac023045a001401e977124ea0ba42e38007042e4a848e386f122320a0404881010b4e054c044826700aa24740d540558d0e1b442b1878110a900f60038023045a49d401e84f72c1e42e41ee89d4807b08b401185ed000a02d437c882b0f2e49d45f58055007a2fcc29e8a5a807b0ba40028a5b186a00f45a44055800a001c4ed927517d608b401185ed016a1be441487ab105647dc55d82ff2a8246045f98bbf0d4a296c3a9938100aa18245ba40b58d2608b201ec5e501f1008e002812d106212a409685e5071e0ba4116800500462fe405a83c7036e00cc253866d0d0e24ac4938ab90bf600f437c40b5816a001c4ec40b5835200ccb608b72804720c417480050daa1bbc323864f000e0024950851d016a001c0048131029e504c01140b5816a04c684f8f1102d23f92096c12d02620244080927505d251d40e681630dde193cb7682e90609058ebb38a4117460b840e2900682630ba488994132ae206c2096c4cd000a00248744101a75e006a00ec22d015a0072050c00514b6295452c801d8ad220ac3cb942f28a60074b078032803b0ba48ca801d2b6a2bca02dc05b192e002493e405b825a0e3c02d92050201016e050860f21ea016c00440a196220e3c9619205014204c4586858702c615642ad8b1e82c7))) (q (q (ReplayFast.packedGroup 6 0xb403789db13961dec40d86cf0d1610f43fd80251a5900c601489db00de00b403b89cb18764b842aa824f13a900a6016806f13b619a4031841b005249e403b89d7103a1e5c0da929713a900b603789ad001a00b401884d7008d00c601689db13be1a1c21286691366012c289849b027a5a943d48db2805b277c212802d1396276c34384250cd255d42aa80250a26126c3558077100a10f401e402d89ea035a00ec3fd0836446c4d9401b810646fa00bc02718a9003600e801b24fa325c90284a10dae09dc0168117001a0214a6181571756005c9f5401d803644dc013860f153e325c0f6801b226e009c342860f153e4814a9d84a1003a00c40618076806302e403b818d0cea027421e803100a601a45f9405380ee535c1064031961a535c588402d8036325c3079205094201b403980bd1075003600d860f153e481431a800d0c6e07fc5d5401b89ee54ec00d84e10e0e009c016401baa76128400d8c55006203843ed80648063006c91a8c55004e00c403a87fc8037006c902953b0942014a03ad205227a470404884a1115e01e2029c0b513b1006e03a953b04c606fca9d826301ba014ca9d8263003654ec90295110122022c2318098803754ec13180e30036144cac7960a81c754ec13181bf09c2481407680e3298a453c0f0808c81c754ec1318b45037d014ea9d826301c612840bb8053013646f43c740e182ee0382071c4a102ee014c048870701c3026c013815480a7006c02940cda5665bc495840c79fc65c4c85d40b5977a2ae45b9825517e101e600a828c8067089c04d402781c2034425086a10066183c10b8c97004e5314063403381a21284350869b0d4600cc27081e7120a588cb5680cc8067034425086a3237a4a740bf80d109424a7435191bd0cae1a8434d80330592033498a8301229e5ab40f59247016a0094b05403381a216dc16390f500f2024401940e181a21a8434d8657271628741688bc9101e024404585e725fa5ab404640d1818a1a6c00440cd8616032689e808c818f077443f402780d609ccae44005800a009a062c0052e85030e00280d0818300140a240bf800a1e72043c005010d020600280808173001491c40b5800a265a057c00515a902b60028a72815700145fd40a7800a0baa01ac005139200d44ff4095815a274a018c9db00ee000405380310132025405780ab04d625da057c1d12e9102564e781d1012902ae4c587091135026626c89ca8063000405380ab0132001493e80308157001424f845d014e024404c89f704c6439204cc0050132090c9c840a780de01dc4ed91c10c021c0c04889cb093e1a2c87285070c6e042431a406f800a2772031c9b32a760014005845d09ee277c055806f096243a4873806309a601dc87180a706c6433c78883b502061dfc05f805b1eb101be4ed80ab13bd014e93685128017001426b805309b601bc00580af189a582c41f817e815f4f9c0ca403385a6065c461400b800a136c037815509b2135c4ee89df136617e405589db0016276401985c9050902ae00281f513b901be002845d0156014c0378f551f3203ac07c8e7509ee3f8c06491d502522572055c00500de014c3a7409f9f3203e473a8189217501be00284db00a6022a026c00513ba277c4f489a0800b00140264065a53a2bb201ec6d121e24c3c392401d8d360302002c00500de027c032801d007a02e458580ab01ba2c3c24d90b88157007450d801502ca01dc3888ada814f040405a409f80c6001c00e81550579021612f926d010a530a032d2c30202024426486810bc20194b77809f0efd025eb57944b03ae0d1204ac9a50c862712010c341004101a69ca832080bb21cc7f2405ba7fa06fa02bc4cf009b001c00e805700de00f447781a900ee583c02684fe80af007404a404d807a039c3dc403d807a015c1168b14807b00f402b838f045a01bc00382d7024a297c02e804d014d015e02b803d01860e3c116806f099a0174048864325ea49f453d95571619015e02b8005001249f497a8007018a016c89a82d3000e00f4116806f012e2c3453d89a114360abc0e9812d266a112c2aa8069161d025e0038097110226341de89d6812f295c1de8a0880b7015c0028007018a00f41168b0b13aa220452a405780de02ac01e822d00de001402d8b0b14f644d4961866f00ee0b4c04881051436001cba492f5012e176410782af025a2c3454196e5266900f61168057007a02bc05c80c709921102063c0b9000e001400492f524fa2c3453d806f000a0abc0f6812d266a1554034855b161d01a600a889c807b08b400297ab00ae00f4034868117dd01a60348005251212a416b8a5f0422001c082852f13bd00f602b822d16422b943409289045a001c0aa89ab007a001458e800903523db202bc22d01722c5456d852100de001402b80c700124bd49398b0c818f015c037919525120b4c323913714f62c3c42b8a1a817301bc055c64300ed015e002954d00ad01be055801d000a001c089815500de13240e5406f803a001c0aa800502264b0c03b81051d3203e4895876900de269c43489ec815700740558005162102ae055800514b502ae0558005012e01dc00382db04220adc0899670815700145a440858c0a0212014c4d70052067204dc1c901c1022e99f8a14810b0864110814d04c10196003806480f701ac08e4019a29e) (ReplayFast.packedGroup 6 0x24402b40198006004c01c91c72a020064095401185320a2a001c01d005e009c00384f1061200740178007004e13bc0048007298a000c0084035a37a4e5a017c007003a000410b8039019a017200ec02f000e00d4029803b01a6007201dc035000e014c01d801b008100ee01a800700a6019c022933f1b2500d60058007006a0114023803c805f00ec01780070016015e0258052803b001c10b81bf06160074366404b8002016c02e403b805e001c01d803d237a0104023c091000e0122020c00700ba000201ec007042e009c02982d12836024427a873907c6068406e403b800e000410b805f000e000401791bd0e1602443c7402f800e009c008803b005e46f4027403b805e0044041803b004e001c277815301de015c6c9403b8022491c003821700d609d406d94c5196500be0088027000e00048ce806905c200bc01e801300ce00ea01ec00700024a8407980468077004401780572826364a017c027000e000403482e100224674a6282170db20024006861100064a840db8281007616b48ed80890082099499f803d02361d9409d804307e9000e308869f0026000c07b808900360fb40674011800e085c01380532eaa471c1688009001a13bc009864f0cae198c140861101ee049c0f4801100060184a0d80b707da22dc06c8097005e012c39c406985fa02b2033c00728362434022c0070002009c07b800d008901960bb870b267e0c12031c2fd05f202ba02fc2d12b06061202cc0072a160244ac7960b00024cfc0bf40558122014e00081b300aa4cfc0294055a8362022029c6170001013e00084ef0e1501368a7830a809300040bf941b0092476a022c719031501065358e191e4d00b600a8308804b20dc0004017a7da00b2007c00f0082530a006c4f1001613d2000c017001a005c0008025008a01ba000c01700de0004022c29f13bd005e00b80270009005e4ef86f7002e02fc0264017802e26cc037867512f2175c171856e802f01bc37b932b102a43c437d801709de46ec022801512f2263410b8a17009d005e037932b10361f1c40e8797002e25e44eb9377068e15549b98c0513aa4bb44ed401780de514499540018002005a012c025002d014607d8016809f472c00b4015802a005a025c615018101160498016806f1854022402fa3de005a016c637002d009e01b8027001a0024383401d840e01ea00bc077000e276400b8bfd015619cc17e933b2769005e00b803717f1005e3218b0f005e13dcb0786a713b200b400b84bd09da009c05586730d9e4be497a90b305f2007200bc497005e13dc00b402d89c62ef44ec802f09ee583c35384e3097a00b423490b105f204447a8804b157100be017804f00a2014c02a8bfc805f0144027805317fa1a4421e80ab0ce64d645f8802f0f5e4b7c02c8be880a301445de40598a2a173c48740558f7e2fe2029c00d17bd01460298a5901564a4440d875f05ce2f7cba8886d038a019c0288be880a7013c0298bfd015619cc5b9931b104e1c3c9a64053aa762f7a027c007009e041405582e512fa175c948895b10360aa43af83072ea207144f5867f108a01fc4f895e5139d013e0558c4f17f1012eac191bd2715011e7e08e550306422201ec1fb01ea064c32b81b90ea202a43b292e8806f001c34d8037001a597201cc30700260c2a01bc037014e4d2c273803702aa003402b88dc806f4d2c01b847909ce1a6c38285b7246a481405880cd04a500de0069205246a4d2c27380390006531434d87050c1a16dc2d3913700260784185803d05a2193c33186c1092a0dbc01b403d801a4a7402b828d0f1e263201cd34b09ce1a6c00686d726264e3408c815300fa015c1838019036100de360849525564574aef4035a8ba0c2a018cc131e4500b60138d7280530bf417c8a10804353fc184401b8322006a009c013018a0c0405380290db205dc01085af005a2bb4168852d035a0022016d41b00b2021c626808c8053015c0634021806e0792009c015000e0b4c01089db00de00a44ec85c9005a33bc00989f517b601bc2e489d30602099c30d96cb0aaa155c4d886c913de000cae9931922820232016c02113b601bc01489d90b920c04133802d103a20543ee90f11aa202cc8f18555139a000c364402d80de1724a1b40298042276c0378301108a00a42e485cf13d500a601483010042276c422806f04ce0b4c01682ad0dc500b603782d312fa27ac91d881d038a1a4c3a584c10b3e4d12014c02113b6004c169806f060221144f7923b10361d7c40e874b0ce2099c4c1805524ba3e9414a81670455008600b80c48027031400980178d4e0022009c01301a244da009c007240a099c1698021002653bc00b8029132a27cc43189a6805309ec01989850176013c5764021800e00a401089db17f200e401680d10e0900b606280070dae169c2db85b50c1a07bc04d950100ae5dbc0728899051d00860039205018a0c04010852d019100a6003920506022f844e98a9f0c1a00a40018039178e2b14605825516f900a6902802188da1b2433f82092b1609f200ecaad159a2a4c0ac8aa0802302dc0104001802213dc30a9235002a00040698fe301aa029483f81f300be04d488281af103a20543a1878b21e21d5c13786fb006a26c400e839c804b00a4037802d13b600c44d98025137e00f400689c8807b19a4b4c40258052)) (q (ReplayFast.packedGroup 4 0xc00490be801f003c00190ba801f024400190be801705dc00580550e9e05dc99f80030055002e0bb8003003e06a47e4817700a6003c00a80090006007c36c800b00a2005c065400f8006003c00991c7014200dc086400f80061b64005800302ee007c0d4803901964fb4536400b82ee014c60d81a3267e003c0c240038006001c000801d001652440e4400b804e002c0018019000e02540008063035200a42eb934f103e1c5400e805309fe126c00497550e76004c16980210502006c00095d5040a4b3400880ff267e05bc0c38030802300440b04021804e002c0018019000e0254000801d005206a400982d1043a008405d806b02ea5dca010c1c90001007601380030032001c00080630016025401485d7269e207c39d81a905a605240b8816f011e03fc00e80872c1500760018007000200941c5805c8037000495192b10146061200cc02d004e000c00d82cb050200740bb806300520b8c01f811b2562006200dc0030036001c010401b8036007600380008037002c0bb88f9256600e2005c00b000e000402988370002006c02e4019806e0c0a005c0030122001c00580010066027c1c580488007000c00382170032033401a8039003a00bc00580528033000c0038001003200740178053030a002c01e402faa02012c02c80fc803b) (q (ReplayFast.packedGroup 2 0x5dc06f817f00160024026941b000645ea004c00f002600540058003001200dca808a528013004400780130012002c0018027254209cc3278657042e05dc36c950110b2019499f914f28de041c3c786c700e20204021800d009e008c3fa91568023003c009800b02ee000ca7f82172a024eac42c4009801e) (ReplayFast.packedGroup 0 0xe000400280090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31077 : (runProg 6 (evenMask 217) (s31077,get4 s31077 0) p31077).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 18] [60] 0 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 39] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h26 h27 h45 h46 h47 h64 h78 h80 h86 h90 h91 h95 h96 h106 h109 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have good : Claims4 f s31077 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3841,(R (R Z7521 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u68 Z1008 68),(R Z5059 u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2033,(R (R Z5836 u45 45) u109 109),Z2033,Z2033⟩,⟨(R u117 Z2834 117),(R Z6913 u46 46),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4222 u45 45) u109 109),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u121 Z1280 121),Z5231,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2226,(R Z6157 u47 47),Z2226,Z2226⟩,⟨(R u121 Z2977 121),Z7048,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R Z4582 u106 106),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨(R u96 Z1643 96),(R Z5550 u106 106),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z6568 u64 64) u128 128),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨(R Z3237 u47 47),Z7158,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z711,(R Z4919 u86 86),Z711,Z711⟩,⟨(R u53 Z1874 53),Z5744,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2707,(R Z6781 u80 80),Z2707,Z2707⟩,⟨Z3641,(R (R Z7361 u64 64) u128 128),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R (R Z7566 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z1082,(R Z5111 u86 86),Z1082,Z1082⟩,⟨Z2067,Z5862,Z2067,Z2067⟩,⟨Z2891,(R Z6941 u80 80),Z2891,Z2891⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4384 u106 106),(R (R Z7768 u64 64) u128 128),(R (R Z280 u78 78) u86 86)⟩,⟨(R u27 (R Z1363 u25 25) 27),(R Z5273 u106 106),(R u27 (R Z1363 u25 25) 27),(R u27 (R Z1363 u25 25) 27)⟩,⟨Z2246,(R Z6258 u95 95),Z2246,Z2246⟩,⟨(R u121 Z3036 121),(R Z7072 u80 80),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4628 u45 45) u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1734,Z5576,Z1734,Z1734⟩,⟨Z2560,(R Z6678 u47 47),Z2560,Z2560⟩,⟨Z3355,(R Z7188 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R (R Z756 u80 80) u95 95),(R (R Z4971 u45 45) u109 109),(R (R Z756 u80 80) u95 95),(R (R Z756 u80 80) u95 95)⟩,⟨Z1954,(R Z5774 u106 106),Z1954,Z1954⟩,⟨(R u53 Z2732 53),Z6812,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3710,(R Z7401 u80 80),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4092 u45 45) u109 109),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,(R (R Z5153 u86 86) u106 106),Z1137,Z1137⟩,⟨(R u57 Z2093 57),Z5990,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2921 57),(R (R Z6970 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z332,(R (R Z4481 u45 45) u109 109),(R (R (R Z7796 u64 64) u95 95) u128 128),Z332⟩,⟨(R Z1472 u25 25),Z5292,(R Z1472 u25 25),(R Z1472 u25 25)⟩,⟨(R Z2291 u106 106),(R (R (R Z6348 u64 64) u80 80) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3099 u128 128),(R Z7098 u95 95),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),Z4662,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1802,(R (R Z5680 u45 45) u109 109),Z1802,Z1802⟩,⟨Z2639,Z6726,Z2639,Z2639⟩,⟨Z3471,(R (R Z7247 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨(R u26 Z873 26),(R (R (R Z5013 u45 45) u106 106) u109 109),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1974,(R (R Z5794 u45 45) u109 109),Z1974,Z1974⟩,⟨(R u117 Z2751 117),(R Z6848 u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3763,(R (R Z7450 u47 47) u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4160 u45 45) u86 86) u109 109),(R (R Z7677 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R Z1179 u95 95),(R Z5172 u86 86),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2193,Z6101,Z2193,Z2193⟩,⟨(R u121 Z2943 121),(R (R (R Z7008 u64 64) u95 95) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4546,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u26 (R u14 Z1517 14) 26),Z5528,(R u26 (R u14 Z1517 14) 26),(R u26 (R u14 Z1517 14) 26)⟩,⟨Z2437,(R (R Z6448 u64 64) u128 128),Z2437,Z2437⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7133 u46 46),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z657 14),Z4708,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u4 Z1834 4),(R (R Z5717 u45 45) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2675,(R Z6749 u80 80),Z2675,Z2675⟩,⟨Z3568,(R Z7297 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R Z969 u91 91),Z5036,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2011,(R (R Z5820 u45 45) u109 109),Z2011,Z2011⟩,⟨(R u117 Z2784 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3803,(R (R (R Z7483 u46 46) u47 47) u80 80),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R (R Z7530 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5065 u45 45) u86 86) u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2052,Z5842,Z2052,Z2052⟩,⟨(R u117 Z2844 117),(R Z6923 u95 95),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4234,(R (R Z7738 u47 47) u95 95),(R u65 Z218 65)⟩,⟨(R u26 Z1302 26),(R (R Z5250 u45 45) u109 109),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2233,(R (R Z6166 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u57 Z3001 57),(R Z7053 u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4589 u45 45) u109 109),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R Z5559 u45 45) u109 109),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩,⟨Z2491,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2491,Z2491⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R Z7166 u64 64) u128 128),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨Z719,(R Z4927 u106 106),Z719,Z719⟩,⟨(R u117 Z1907 117),(R Z5760 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2714,(R Z6787 u80 80),Z2714,Z2714⟩,⟨Z3674,(R (R Z7366 u46 46) u95 95),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3883,(R Z7579 u95 95),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1093,(R (R (R Z5130 u45 45) u86 86) u109 109),Z1093,Z1093⟩,⟨Z2072,Z5867,Z2072,Z2072⟩,⟨Z2898,(R (R (R Z6945 u64 64) u80 80) u128 128),Z2898,Z2898⟩⟩,⟨⟨Z303,(R (R Z4392 u45 45) u109 109),(R (R (R Z7775 u64 64) u95 95) u128 128),Z303⟩,⟨Z1394,(R (R Z5277 u45 45) u109 109),Z1394,Z1394⟩,⟨Z2264,Z6270,Z2264,Z2264⟩,⟨Z3072,(R Z7077 u80 80),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4634 u45 45) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1750,Z5585,Z1750,Z1750⟩,⟨Z2585,(R (R Z6686 u64 64) u128 128),Z2585,Z2585⟩,⟨Z3385,(R (R Z7193 u80 80) u95 95),Z3385,Z3385⟩⟩,⟨⟨(R u14 Z762 14),Z4977,(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1961,(R Z5779 u106 106),Z1961,Z1961⟩,⟨(R u117 Z2738 117),Z6823,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3718,(R (R Z7419 u46 46) u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4114,(R (R Z7626 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z1153,(R Z5160 u86 86),Z1153,Z1153⟩,⟨Z2138,Z6010,Z2138,Z2138⟩,⟨(R u121 Z2931 121),(R (R Z6981 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4498,Z7806,(R u4 Z339 4)⟩,⟨(R Z1495 u95 95),Z5300,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2388,(R Z6366 u95 95),Z2388,Z2388⟩,⟨(R Z3103 u128 128),(R (R Z7106 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z599,Z4678,Z599,Z599⟩,⟨Z1813,(R (R Z5684 u45 45) u109 109),Z1813,Z1813⟩,⟨Z2658,(R Z6733 u80 80),Z2658,Z2658⟩,⟨Z3530,(R Z7259 u95 95),Z3530,Z3530⟩⟩,⟨⟨(R Z913 u86 86),(R Z5020 u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1984,Z5803,Z1984,Z1984⟩,⟨(R u53 Z2755 53),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3780,(R (R (R Z7457 u46 46) u80 80) u95 95),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4174 u86 86),(R Z7688 u95 95),(R u68 Z168 68)⟩,⟨Z1185,(R Z5177 u86 86),Z1185,Z1185⟩,⟨(R Z2212 u47 47),Z6118,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2947 57),Z7017,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4557 u45 45) u106 106) u109 109),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u96 Z1530 96),Z5533,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2447,(R (R Z6492 u64 64) u128 128),Z2447,Z2447⟩,⟨Z3203,(R Z7138 u95 95),Z3203,Z3203⟩⟩,⟨⟨(R u14 Z664 14),Z4722,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u68 Z1848 68),Z5722,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2690,(R Z6761 u47 47),Z2690,Z2690⟩,⟨Z3575,(R Z7302 u80 80),Z3575,Z3575⟩⟩,⟨⟨(R u4 Z978 4),Z5042,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2016,(R (R Z5824 u45 45) u109 109),Z2016,Z2016⟩,⟨Z2806,Z6895,Z2806,Z2806⟩,⟨Z3826,Z7491,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R Z7537 u95 95),(R u65 Z26 65)⟩,⟨(R u53 Z1032 53),(R Z5072 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2058,Z5852,Z2058,Z2058⟩,⟨(R u117 Z2848 117),(R Z6929 u47 47),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u14 Z237 14),Z4242,(R Z7750 u46 46),(R u14 Z237 14)⟩,⟨(R u26 (R Z1311 u25 25) 26),Z5263,(R u26 (R Z1311 u25 25) 26),(R u26 (R Z1311 u25 25) 26)⟩,⟨Z2237,Z6206,Z2237,Z2237⟩,⟨(R u57 Z3011 57),(R Z7059 u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u27 Z512 27),Z4605,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R u1 Z1668 1),(R (R Z5563 u45 45) u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z6650 u64 64) u128 128),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3333,(R (R (R Z7171 u47 47) u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z742,Z4931,Z742,Z742⟩,⟨Z1931,(R (R (R Z5764 u45 45) u106 106) u109 109),Z1931,Z1931⟩,⟨Z2718,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2718,Z2718⟩,⟨Z3684,(R Z7373 u46 46),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3970,Z7589,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1100,(R Z5137 u86 86),Z1100,Z1100⟩,⟨Z2078,Z5954,Z2078,Z2078⟩,⟨(R Z2907 u128 128),Z6957,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z316,Z4406,(R (R Z7787 u46 46) u95 95),Z316⟩,⟨(R u96 Z1438 96),Z5284,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2274,(R Z6284 u47 47),Z2274,Z2274⟩,⟨Z3076,Z7082,Z3076,Z3076⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4639 u45 45) u109 109),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1763 u106 106),Z5657,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2608,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2608,Z2608⟩,⟨Z3425,(R Z7200 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z840 65),Z5001,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1966,(R Z5785 u106 106),Z1966,Z1966⟩,⟨(R u117 Z2742 117),Z6831,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3725,(R (R Z7430 u46 46) u80 80),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4122 u86 86),Z7635,(R u4 Z151 4)⟩,⟨Z1161,(R Z5164 u86 86),Z1161,Z1161⟩,⟨(R Z2157 u46 46),(R (R Z6025 u64 64) u128 128),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2935 121),(R Z6992 u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4513 u106 106),(R (R Z7817 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R Z1499 u95 95),Z5309,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6400 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7117 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z646 u78 78),Z4689,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1817,Z5692,Z1817,Z1817⟩,⟨Z2663,Z6738,Z2663,Z2663⟩,⟨Z3538,(R Z7283 u46 46),Z3538,Z3538⟩⟩,⟨⟨Z917,Z5026,Z917,Z917⟩,⟨(R Z2001 u47 47),Z5808,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2759 53),Z6869,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3787,(R Z7461 u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4186 u86 86),(R Z7697 u95 95),(R u68 Z172 68)⟩,⟨(R Z1208 u32 32),(R Z5189 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2217,Z6126,Z2217,Z2217⟩,⟨(R u57 Z2951 57),(R (R Z7030 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4565 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u27 Z1566 27),Z5540,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2451 u109 109),Z6514,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨(R Z3207 u128 128),(R Z7143 u95 95),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),(R Z4904 u86 86),(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R u68 Z1857 68),(R (R Z5727 u45 45) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2697,Z6768,Z2697,Z2697⟩,⟨Z3591,Z7310,Z3591,Z3591⟩⟩,⟨⟨(R u4 Z986 4),Z5047,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2024,(R (R Z5828 u45 45) u109 109),Z2024,Z2024⟩,⟨(R u53 Z2810 53),Z6899,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3830,(R (R Z7500 u64 64) u128 128),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3875,(R (R Z7556 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u117 Z1065 117),(R Z5106 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2062,Z5858,Z2062,Z2062⟩,⟨(R Z2880 u64 64),(R Z6936 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z258,Z4250,(R (R Z7762 u64 64) u128 128),Z258⟩,⟨(R u27 Z1346 27),(R Z5268 u106 106),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨Z2241,(R (R Z6232 u64 64) u128 128),Z2241,Z2241⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7064 u46 46),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z532,Z4620,Z532,Z532⟩,⟨(R u65 Z1698 65),Z5568,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6670 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3341,Z7183,Z3341,Z3341⟩⟩,⟨⟨(R (R Z752 u80 80) u95 95),Z4936,(R (R Z752 u80 80) u95 95),(R (R Z752 u80 80) u95 95)⟩,⟨Z1947,(R Z5768 u106 106),Z1947,Z1947⟩,⟨(R u53 Z2725 53),(R Z6797 u95 95),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3694,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4074,(R Z7599 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1130,(R (R Z5148 u86 86) u106 106),Z1130,Z1130⟩,⟨Z2082,(R Z5970 u80 80),Z2082,Z2082⟩,⟨(R Z2911 u128 128),Z6964,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z327,Z4470,(R (R (R Z7791 u46 46) u47 47) u95 95),Z327⟩,⟨Z1450,(R (R Z5288 u45 45) u109 109),Z1450,Z1450⟩,⟨Z2285,(R (R Z6314 u80 80) u95 95),Z2285,Z2285⟩,⟨Z3092,(R Z7091 u46 46),Z3092,Z3092⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4645 u45 45) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1787,Z5662,Z1787,Z1787⟩,⟨Z2613,(R (R Z6712 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3454,Z7221,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z851 65),Z5008,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1970,(R (R Z5790 u45 45) u109 109),Z1970,Z1970⟩,⟨(R u117 Z2747 117),(R Z6839 u95 95),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3758,(R (R Z7440 u46 46) u80 80),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4143 u86 86),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u68 Z160 68)⟩,⟨Z1174,(R (R (R Z5168 u45 45) u86 86) u109 109),Z1174,Z1174⟩,⟨(R Z2161 u46 46),Z6077,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2939 121),(R Z7004 u95 95),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4522 u45 45) u109 109),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u26 Z1507 26),(R Z5522 u106 106),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2433,(R Z6440 u47 47),Z2433,Z2433⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7123,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4698,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u4 Z1827 4),(R Z5708 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2668,Z6743,Z2668,Z2668⟩,⟨Z3550,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z5032 u45 45) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2007,Z5816,Z2007,Z2007⟩,⟨(R u53 Z2763 53),(R (R Z6878 u46 46) u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3795,(R Z7474 u80 80),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4213 u106 106),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u1 Z186 1)⟩,⟨(R u96 Z1226 96),Z5226,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2222,Z6146,Z2222,Z2222⟩,⟨(R u57 (R u26 Z2955 26) 57),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u57 (R u26 Z2955 26) 57),(R u57 (R u26 Z2955 26) 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4574 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1570 27),(R Z5545 u106 106),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2472,(R (R Z6530 u64 64) u128 128),Z2472,Z2472⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7148 u46 46),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z706,(R (R (R Z4913 u45 45) u86 86) u109 109),Z706,Z706⟩,⟨(R u68 Z1863 68),(R (R Z5731 u45 45) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2701,Z6774,Z2701,Z2701⟩,⟨Z3596,(R (R Z7342 u64 64) u128 128),Z3596,Z3596⟩⟩,⟨⟨(R u68 Z999 68),Z5053,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2028,(R (R Z5832 u45 45) u109 109),Z2028,Z2028⟩,⟨(R u53 Z2820 53),Z6907,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3835,(R (R Z7511 u64 64) u128 128),Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R Z7522 u95 95),(R u1 Z18 1)⟩,⟨(R u68 Z1010 68),(R Z5061 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2038,(R (R Z5837 u45 45) u109 109),Z2038,Z2038⟩,⟨(R u117 Z2835 117),(R Z6914 u47 47),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z212 65),Z4228,(R Z7735 u95 95),(R u65 Z212 65)⟩,⟨(R (R Z1282 u90 90) u91 91),Z5232,(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2228,(R Z6158 u47 47),Z2228,Z2228⟩,⟨(R (R Z2998 u90 90) u106 106),(R Z7049 u46 46),(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4584 u106 106),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u96 (R (R Z1653 u80 80) u95 95) 96),(R (R Z5551 u45 45) u109 109),(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u96 (R (R Z1653 u80 80) u95 95) 96)⟩,⟨Z2481,(R Z6578 u95 95),Z2481,Z2481⟩,⟨(R Z3258 u128 128),(R Z7159 u46 46),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z713,(R Z4920 u86 86),Z713,Z713⟩,⟨(R u53 Z1887 53),Z5746,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2709,(R Z6782 u80 80),Z2709,Z2709⟩,⟨Z3647,(R Z7362 u95 95),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3880,(R Z7569 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,(R Z5113 u86 86),Z1087,Z1087⟩,⟨Z2068,Z5864,Z2068,Z2068⟩,⟨Z2892,(R (R Z6942 u46 46) u80 80),Z2892,Z2892⟩⟩,⟨⟨Z281,Z4386,(R Z7771 u95 95),Z281⟩,⟨(R u27 (R Z1364 u25 25) 27),(R Z5274 u106 106),(R u27 (R Z1364 u25 25) 27),(R u27 (R Z1364 u25 25) 27)⟩,⟨Z2248,(R Z6260 u95 95),Z2248,Z2248⟩,⟨(R u121 Z3037 121),(R (R Z7073 u80 80) u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4629 u45 45) u109 109),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1735,Z5582,Z1735,Z1735⟩,⟨Z2576,(R Z6679 u47 47),Z2576,Z2576⟩,⟨Z3357,(R Z7190 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z757 u95 95),Z4972,(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z1955,(R Z5775 u106 106),Z1955,Z1955⟩,⟨(R u53 Z2735 53),(R Z6814 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3712,(R (R Z7402 u80 80) u95 95),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4097,Z7613,(R u4 Z144 4)⟩,⟨Z1143,(R (R Z5154 u86 86) u106 106),Z1143,Z1143⟩,⟨(R u121 Z2123 121),(R Z5994 u95 95),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),Z6976,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z333,(R (R Z4482 u45 45) u109 109),Z7797,Z333⟩,⟨(R Z1473 u25 25),Z5293,(R Z1473 u25 25),(R Z1473 u25 25)⟩,⟨(R Z2292 u106 106),Z6350,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3100 u128 128),Z7099,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z587 68),Z4663,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1803,(R (R Z5681 u45 45) u109 109),Z1803,Z1803⟩,⟨Z2645,(R Z6727 u46 46),Z2645,Z2645⟩,⟨Z3472,(R Z7248 u95 95),Z3472,Z3472⟩⟩,⟨⟨(R u26 Z875 26),(R Z5014 u106 106),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1975,(R (R Z5795 u45 45) u109 109),Z1975,Z1975⟩,⟨(R u117 Z2752 117),(R (R Z6852 u46 46) u95 95),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3775,(R (R (R Z7452 u64 64) u80 80) u128 128),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4166 u86 86),(R (R Z7681 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R Z1180 u95 95),(R Z5173 u86 86),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2198,Z6106,Z2198,Z2198⟩,⟨(R u121 Z2944 121),Z7009,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4549,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R u26 Z1518 26),Z5529,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2444,Z6469,Z2444,Z2444⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7134 u47 47),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z658 14),Z4714,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u4 Z1836 4),Z5719,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2677,(R Z6755 u95 95),Z2677,Z2677⟩,⟨Z3569,(R (R Z7298 u80 80) u95 95),Z3569,Z3569⟩⟩,⟨⟨Z970,Z5038,Z970,Z970⟩,⟨Z2012,(R (R Z5821 u45 45) u109 109),Z2012,Z2012⟩,⟨(R u117 Z2785 117),Z6885,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3806,(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3861,(R Z7531 u95 95),(R u65 Z23 65)⟩,⟨(R u68 Z1016 68),(R Z5066 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2053,Z5843,Z2053,Z2053⟩,⟨(R u117 Z2845 117),Z6924,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4235,(R Z7739 u95 95),(R u65 Z219 65)⟩,⟨(R u26 Z1305 26),Z5257,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2234,(R (R Z6168 u64 64) u128 128),Z2234,Z2234⟩,⟨(R u57 Z3002 57),Z7055,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4590 u45 45) u109 109),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R Z5560 u45 45) u109 109),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩,⟨(R Z2502 u80 80),(R (R Z6626 u64 64) u128 128),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨(R Z3263 u95 95),(R (R Z7167 u46 46) u47 47),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z722,Z4928,Z722,Z722⟩,⟨(R u117 Z1909 117),(R (R (R Z5761 u45 45) u106 106) u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2715,(R Z6788 u80 80),Z2715,Z2715⟩,⟨Z3675,(R (R Z7367 u47 47) u95 95),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3884,Z7582,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1097,(R Z5131 u86 86),Z1097,Z1097⟩,⟨Z2073,Z5868,Z2073,Z2073⟩,⟨Z2901,(R Z6950 u95 95),Z2901,Z2901⟩⟩,⟨⟨Z306,Z4398,(R (R (R Z7781 u64 64) u95 95) u128 128),Z306⟩,⟨(R u27 (R u26 Z1396 26) 27),Z5280,(R u27 (R u26 Z1396 26) 27),(R u27 (R u26 Z1396 26) 27)⟩,⟨Z2267,Z6273,Z2267,Z2267⟩,⟨(R Z3073 u64 64),(R (R Z7078 u46 46) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4635 u45 45) u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R Z1760 u106 106),Z5586,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2598,(R (R Z6688 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3386,(R Z7197 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u14 Z771 14),Z4978,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1963,(R Z5780 u106 106),Z1963,Z1963⟩,⟨(R u117 Z2739 117),(R Z6825 u46 46),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3719,(R (R (R Z7422 u64 64) u80 80) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4116,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u4 Z148 4)⟩,⟨Z1155,(R Z5161 u86 86),Z1155,Z1155⟩,⟨Z2140,(R Z6014 u46 46),Z2140,Z2140⟩,⟨(R u121 Z2932 121),Z6985,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4506,Z7810,(R u4 Z340 4)⟩,⟨(R Z1496 u95 95),Z5302,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R (R Z2395 u106 106) u109 109),Z6377,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨(R Z3104 u128 128),Z7108,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u14 Z602 14),Z4682,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨Z1814,(R (R Z5685 u45 45) u109 109),Z1814,Z1814⟩,⟨Z2659,Z6734,Z2659,Z2659⟩,⟨Z3531,(R (R (R Z7264 u64 64) u95 95) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R Z914 u90 90),(R (R Z5021 u45 45) u109 109),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1990,Z5804,Z1990,Z1990⟩,⟨(R u53 Z2756 53),(R Z6859 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3783,(R (R (R Z7458 u47 47) u80 80) u95 95),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4178 u86 86),Z7689,(R u68 Z169 68)⟩,⟨Z1186,(R Z5183 u86 86),Z1186,Z1186⟩,⟨(R Z2214 u47 47),Z6119,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z2948 57),Z7020,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4558 u45 45) u106 106) u109 109),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R Z5534 u45 45) u109 109),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R Z2448 u109 109),(R Z6497 u95 95),(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3204,(R Z7140 u95 95),Z3204,Z3204⟩⟩,⟨⟨(R u14 Z666 14),Z4726,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u68 Z1851 68),Z5723,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2692,(R (R Z6763 u64 64) u128 128),Z2692,Z2692⟩,⟨Z3577,(R (R Z7303 u46 46) u80 80),Z3577,Z3577⟩⟩,⟨⟨(R u4 Z980 4),Z5043,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2018,(R (R Z5825 u45 45) u109 109),Z2018,Z2018⟩,⟨(R u53 Z2807 53),Z6896,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3827,(R Z7492 u95 95),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,(R (R (R Z7538 u64 64) u95 95) u128 128),(R u65 Z27 65)⟩,⟨(R u53 Z1038 53),(R Z5103 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2059,Z5854,Z2059,Z2059⟩,⟨Z2857,(R (R Z6931 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R u14 Z242 14),Z4246,(R Z7755 u46 46),(R u14 Z242 14)⟩,⟨(R u26 (R Z1312 u25 25) 26),Z5264,(R u26 (R Z1312 u25 25) 26),(R u26 (R Z1312 u25 25) 26)⟩,⟨Z2238,(R Z6222 u47 47),Z2238,Z2238⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7060,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z515,Z4606,Z515,Z515⟩,⟨(R u65 Z1689 65),(R (R Z5564 u45 45) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z6652 u64 64) u128 128),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3335,(R (R Z7172 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z744,Z4933,Z744,Z744⟩,⟨Z1937,(R (R (R Z5765 u45 45) u106 106) u109 109),Z1937,Z1937⟩,⟨(R u53 Z2721 53),Z6793,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3689,(R (R Z7387 u64 64) u128 128),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4052 u86 86),(R Z7593 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,(R Z5139 u86 86),Z1101,Z1101⟩,⟨Z2079,Z5958,Z2079,Z2079⟩,⟨Z2908,(R (R Z6958 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨Z317,Z4414,(R (R Z7788 u47 47) u95 95),Z317⟩,⟨(R u96 Z1439 96),(R (R Z5285 u45 45) u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2275,Z6286,Z2275,Z2275⟩,⟨Z3086,Z7085,Z3086,Z3086⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4641 u45 45) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1764 u106 106),Z5658,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2609,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2609,Z2609⟩,⟨Z3427,(R (R (R Z7201 u64 64) u80 80) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5004 u45 45) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1967,(R Z5787 u106 106),Z1967,Z1967⟩,⟨(R u117 Z2743 117),Z6833,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3727,(R (R (R Z7433 u64 64) u80 80) u128 128),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4134 u86 86),(R (R Z7642 u64 64) u128 128),(R u4 Z154 4)⟩,⟨Z1162,(R (R (R Z5165 u45 45) u86 86) u109 109),Z1162,Z1162⟩,⟨(R Z2158 u46 46),(R (R Z6026 u64 64) u128 128),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u121 Z2936 121),(R Z6997 u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4514 u106 106),Z7821,(R u4 Z347 4)⟩,⟨Z1500,Z5311,Z1500,Z1500⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6422,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7118,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4690,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1818,Z5697,Z1818,Z1818⟩,⟨Z2665,(R Z6739 u95 95),Z2665,Z2665⟩,⟨Z3540,(R (R Z7286 u64 64) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R u27 Z935 27),(R (R Z5029 u45 45) u109 109),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z2002 u47 47),Z5813,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2760 53),(R Z6870 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3789,(R Z7462 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4187 u86 86),(R Z7699 u95 95),(R u68 Z173 68)⟩,⟨(R u96 Z1213 96),(R Z5192 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2219,Z6130,Z2219,Z2219⟩,⟨(R u57 Z2952 57),(R (R Z7031 u46 46) u47 47),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4566 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1567,(R Z5542 u106 106),Z1567,Z1567⟩,⟨Z2452,(R Z6524 u47 47),Z2452,Z2452⟩,⟨(R Z3208 u128 128),(R (R (R Z7144 u64 64) u95 95) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R Z4907 u86 86),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u68 Z1859 68),(R (R Z5728 u45 45) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2698,Z6769,Z2698,Z2698⟩,⟨Z3593,(R (R Z7319 u64 64) u128 128),Z3593,Z3593⟩⟩,⟨⟨(R u4 Z987 4),Z5048,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2025,(R (R Z5829 u45 45) u109 109),Z2025,Z2025⟩,⟨(R u53 Z2817 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3831,Z7501,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R (R Z7560 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z5107 u45 45) u86 86) u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2064,Z5859,Z2064,Z2064⟩,⟨(R Z2881 u64 64),(R (R Z6937 u80 80) u95 95),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4252,(R (R Z7763 u46 46) u47 47),(R (R Z275 u78 78) u86 86)⟩,⟨(R u27 Z1347 27),(R (R (R Z5269 u45 45) u106 106) u109 109),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨Z2242,(R Z6234 u80 80),Z2242,Z2242⟩,⟨(R u121 Z3026 121),(R (R Z7067 u64 64) u128 128),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4621 u45 45) u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1706,Z5570,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6672 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3351,(R Z7184 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R Z753 u80 80),Z4968,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R Z1948 u46 46),(R Z5769 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2726 53),Z6800,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3696,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4085,(R Z7600 u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1132,(R (R (R (R Z5149 u45 45) u86 86) u106 106) u109 109),Z1132,Z1132⟩,⟨Z2083,Z5974,Z2083,Z2083⟩,⟨(R u57 Z2914 57),Z6965,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z328,(R Z4473 u106 106),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z328⟩,⟨(R Z1469 u25 25),(R (R Z5289 u45 45) u109 109),(R Z1469 u25 25),(R Z1469 u25 25)⟩,⟨Z2287,(R (R Z6334 u46 46) u80 80),Z2287,Z2287⟩,⟨Z3093,(R (R Z7094 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4646 u45 45) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1789,(R (R (R Z5664 u45 45) u106 106) u109 109),Z1789,Z1789⟩,⟨Z2623,(R Z6716 u80 80),Z2623,Z2623⟩,⟨Z3456,(R (R Z7226 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z854 65),Z5009,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1971,(R (R Z5791 u45 45) u109 109),Z1971,Z1971⟩,⟨(R u117 Z2748 117),(R Z6844 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3759,(R (R (R Z7443 u64 64) u80 80) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4150 u86 86) u106 106),Z7661,(R u68 Z161 68)⟩,⟨(R Z1176 u95 95),(R (R (R Z5169 u45 45) u86 86) u109 109),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R Z2162 u46 46),Z6078,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2940 121),(R (R Z7005 u46 46) u95 95),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4524 u45 45) u109 109),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u14 Z1508 14),(R (R Z5524 u45 45) u109 109),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2434,Z6442,Z2434,Z2434⟩,⟨Z3158,(R (R Z7127 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u14 Z653 14),Z4702,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u4 Z1828 4),(R (R (R Z5709 u45 45) u106 106) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2671,(R Z6744 u46 46),Z2671,Z2671⟩,⟨Z3563,(R (R Z7292 u64 64) u128 128),Z3563,Z3563⟩⟩,⟨⟨Z966,(R (R Z5033 u45 45) u109 109),Z966,Z966⟩,⟨Z2008,(R (R Z5817 u45 45) u109 109),Z2008,Z2008⟩,⟨(R u117 Z2780 117),(R Z6879 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3797,(R (R Z7475 u46 46) u80 80),Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4217,(R (R Z7722 u64 64) u128 128),(R u65 Z202 65)⟩,⟨(R u96 Z1228 96),(R (R Z5227 u45 45) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2223,Z6150,Z2223,Z2223⟩,⟨(R u57 (R u26 Z2956 26) 57),(R (R Z7036 u64 64) u128 128),(R u57 (R u26 Z2956 26) 57),(R u57 (R u26 Z2956 26) 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4576 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1571 27),(R Z5547 u106 106),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z6532 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R Z3233 u64 64),Z7150,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z707,(R Z4914 u86 86),Z707,Z707⟩,⟨(R u68 Z1864 68),Z5732,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2703,(R Z6775 u46 46),Z2703,Z2703⟩,⟨Z3613,(R (R Z7352 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨(R u68 Z1002 68),Z5054,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2029,(R (R Z5833 u45 45) u109 109),Z2029,Z2029⟩,⟨(R u53 Z2821 53),(R Z6908 u95 95),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3837,Z7512,Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3858,Z7523,(R u65 Z20 65)⟩,⟨(R u68 Z1012 68),(R (R Z5063 u86 86) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2044,Z5838,Z2044,Z2044⟩,⟨(R u117 Z2836 117),(R (R Z6916 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z213 65),Z4229,(R Z7736 u95 95),(R u65 Z213 65)⟩,⟨(R u26 Z1299 26),Z5234,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2230,Z6162,Z2230,Z2230⟩,⟨Z2999,(R Z7050 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R Z4586 u106 106),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z5555,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2482,(R Z6581 u95 95),Z2482,Z2482⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R Z7162 u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨Z716,Z4923,Z716,Z716⟩,⟨(R u117 Z1900 117),(R (R (R Z5753 u45 45) u106 106) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2710,(R Z6783 u80 80),Z2710,Z2710⟩,⟨Z3651,(R Z7364 u95 95),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3881,(R Z7574 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,(R Z5114 u86 86),Z1088,Z1088⟩,⟨Z2070,Z5865,Z2070,Z2070⟩,⟨Z2895,(R (R Z6943 u47 47) u80 80),Z2895,Z2895⟩⟩,⟨⟨Z301,(R (R Z4389 u45 45) u109 109),(R (R Z7772 u46 46) u95 95),Z301⟩,⟨(R u27 (R Z1365 u25 25) 27),(R Z5275 u106 106),(R u27 (R Z1365 u25 25) 27),(R u27 (R Z1365 u25 25) 27)⟩,⟨Z2249,Z6266,Z2249,Z2249⟩,⟨(R u121 Z3039 121),(R Z7074 u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z546,(R (R Z4630 u45 45) u109 109),Z546,Z546⟩,⟨Z1739,Z5583,Z1739,Z1739⟩,⟨Z2581,Z6682,Z2581,Z2581⟩,⟨Z3359,(R Z7191 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u14 Z759 14),Z4975,(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1957,(R Z5776 u106 106),Z1957,Z1957⟩,⟨(R u53 Z2736 53),Z6818,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3713,(R (R (R Z7410 u64 64) u80 80) u128 128),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4105,(R (R Z7617 u64 64) u128 128),(R u4 Z145 4)⟩,⟨Z1146,(R (R Z5156 u86 86) u106 106),Z1146,Z1146⟩,⟨(R u121 Z2125 121),Z6002,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R Z2929 u25 25) 57),(R Z6978 u46 46),(R u57 (R Z2929 u25 25) 57),(R u57 (R Z2929 u25 25) 57)⟩⟩,⟨⟨Z334,Z4490,(R Z7799 u46 46),Z334⟩,⟨Z1479,Z5294,Z1479,Z1479⟩,⟨Z2293,Z6358,Z2293,Z2293⟩,⟨(R Z3101 u128 128),Z7100,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4670,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1805,(R (R Z5682 u45 45) u109 109),Z1805,Z1805⟩,⟨Z2646,(R (R Z6730 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3527,(R Z7253 u46 46),Z3527,Z3527⟩⟩,⟨⟨(R u26 Z882 26),(R Z5017 u106 106),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1976,Z5797,Z1976,Z1976⟩,⟨Z2753,(R (R Z6853 u47 47) u95 95),Z2753,Z2753⟩,⟨Z3776,(R (R Z7453 u80 80) u95 95),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4170 u86 86),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R Z1181 u95 95),(R Z5174 u86 86),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2204,(R Z6109 u80 80),Z2204,Z2204⟩,⟨(R u121 Z2945 121),Z7010,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4552,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u26 (R u14 Z1519 14) 26),Z5531,(R u26 (R u14 Z1519 14) 26),(R u26 (R u14 Z1519 14) 26)⟩,⟨Z2445,Z6471,Z2445,Z2445⟩,⟨(R Z3183 u46 46),(R (R Z7136 u64 64) u128 128),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u14 Z660 14),Z4717,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u4 Z1837 4),Z5720,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2678,Z6759,Z2678,Z2678⟩,⟨Z3570,(R Z7299 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u4 Z973 4),Z5040,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2013,(R (R Z5822 u45 45) u109 109),Z2013,Z2013⟩,⟨(R u117 Z2787 117),(R Z6886 u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3808,(R (R (R (R Z7487 u47 47) u64 64) u80 80) u128 128),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3863,(R Z7533 u95 95),(R u65 Z24 65)⟩,⟨Z1023,(R Z5068 u86 86),Z1023,Z1023⟩,⟨Z2055,Z5848,Z2055,Z2055⟩,⟨(R u117 Z2846 117),Z6927,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z225,Z4237,(R (R (R Z7740 u64 64) u95 95) u128 128),Z225⟩,⟨(R u26 Z1308 26),Z5259,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2235,Z6182,Z2235,Z2235⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7057,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z4597,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z5561 u45 45) u109 109),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z6628 u64 64) u128 128),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3317,(R Z7168 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R Z729 u47 47),(R (R Z4929 u45 45) u109 109),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R u117 Z1913 117),(R (R (R Z5762 u45 45) u106 106) u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2716,(R (R Z6789 u46 46) u80 80),Z2716,Z2716⟩,⟨Z3677,(R Z7368 u95 95),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3886,(R (R Z7587 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1098,(R Z5133 u86 86),Z1098,Z1098⟩,⟨Z2076,Z5869,Z2076,Z2076⟩,⟨Z2904,Z6952,Z2904,Z2904⟩⟩,⟨⟨Z310,Z4402,(R (R Z7783 u46 46) u95 95),Z310⟩,⟨(R u27 (R u26 Z1397 26) 27),Z5281,(R u27 (R u26 Z1397 26) 27),(R u27 (R u26 Z1397 26) 27)⟩,⟨Z2268,Z6274,Z2268,Z2268⟩,⟨(R Z3074 u64 64),(R (R Z7079 u47 47) u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4637 u45 45) u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1761,Z5654,Z1761,Z1761⟩,⟨Z2606,(R (R (R Z6697 u46 46) u64 64) u128 128),Z2606,Z2606⟩,⟨Z3390,(R (R Z7198 u46 46) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u14 Z773 14),(R (R Z4994 u45 45) u109 109),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1964,(R Z5782 u106 106),Z1964,Z1964⟩,⟨(R u117 Z2740 117),(R (R Z6828 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3721,(R (R Z7425 u80 80) u95 95),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4118,(R (R Z7632 u64 64) u128 128),(R u4 Z149 4)⟩,⟨Z1156,(R Z5162 u86 86),Z1156,Z1156⟩,⟨Z2145,(R Z6018 u47 47),Z2145,Z2145⟩,⟨(R u121 Z2933 121),Z6990,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4509,(R (R (R Z7814 u46 46) u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R Z1497 u95 95),Z5303,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z6394,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3105,Z7112,Z3105,Z3105⟩⟩,⟨⟨Z637,Z4683,Z637,Z637⟩,⟨Z1815,(R (R Z5686 u45 45) u109 109),Z1815,Z1815⟩,⟨Z2660,Z6735,Z2660,Z2660⟩,⟨Z3533,(R Z7274 u46 46),Z3533,Z3533⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z5024,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R Z1998 u47 47),Z5806,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2757 53),(R (R Z6862 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3784,(R (R Z7459 u80 80) u95 95),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4182 u86 86),(R Z7693 u46 46),(R u68 Z170 68)⟩,⟨Z1195,(R Z5186 u86 86),Z1195,Z1195⟩,⟨(R Z2215 u47 47),Z6121,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z2949 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4559 u45 45) u106 106) u109 109),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R u27 Z1564 27),Z5538,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2449 u109 109),(R Z6498 u95 95),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨(R Z3205 u128 128),(R (R Z7141 u46 46) u95 95),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u14 Z669 14),Z4730,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u68 Z1853 68),(R (R Z5725 u45 45) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2693,(R Z6764 u80 80),Z2693,Z2693⟩,⟨Z3579,(R (R Z7304 u47 47) u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u4 Z982 4),Z5044,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2021,(R (R Z5826 u45 45) u109 109),Z2021,Z2021⟩,⟨(R u53 Z2808 53),(R Z6897 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3828,Z7496,Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R Z7542 u46 46),(R u65 Z28 65)⟩,⟨(R u117 Z1062 117),(R Z5104 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2060,Z5855,Z2060,Z2060⟩,⟨Z2859,(R Z6933 u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u14 Z243 14),Z4248,(R (R Z7758 u64 64) u128 128),(R u14 Z243 14)⟩,⟨(R u26 (R Z1313 u25 25) 26),Z5265,(R u26 (R Z1313 u25 25) 26),(R u26 (R Z1313 u25 25) 26)⟩,⟨Z2239,(R Z6224 u47 47),Z2239,Z2239⟩,⟨(R u57 Z3013 57),Z7062,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z523,Z4609,Z523,Z523⟩,⟨(R u65 Z1692 65),(R (R Z5565 u45 45) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6654,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3337,Z7178,Z3337,Z3337⟩⟩,⟨⟨Z746,Z4934,Z746,Z746⟩,⟨Z1943,(R (R (R Z5766 u45 45) u106 106) u109 109),Z1943,Z1943⟩,⟨(R u53 Z2722 53),Z6795,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3691,(R (R Z7391 u64 64) u128 128),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4056,(R Z7597 u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1102,(R (R (R Z5140 u45 45) u86 86) u109 109),Z1102,Z1102⟩,⟨Z2080,Z5962,Z2080,Z2080⟩,⟨(R Z2909 u128 128),Z6961,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z322,Z4418,(R Z7789 u95 95),Z322⟩,⟨(R (R Z1444 u90 90) u91 91),(R (R Z5286 u45 45) u109 109),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,⟨Z2276,(R (R Z6290 u64 64) u128 128),Z2276,Z2276⟩,⟨Z3087,(R Z7086 u95 95),Z3087,Z3087⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4642 u45 45) u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1765,Z5659,Z1765,Z1765⟩,⟨Z2610,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2610,Z2610⟩,⟨Z3430,Z7205,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z845 65),Z5006,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1968,(R Z5788 u106 106),Z1968,Z1968⟩,⟨(R u117 Z2744 117),(R Z6835 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3729,(R (R Z7435 u80 80) u95 95),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4141 u86 86),(R (R Z7651 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1165,(R (R (R Z5166 u45 45) u86 86) u109 109),Z1165,Z1165⟩,⟨(R Z2159 u46 46),(R (R Z6028 u64 64) u128 128),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2937 121),(R Z6998 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4520,(R (R Z7822 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u26 Z1505 26),Z5312,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6425,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7119 u95 95),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4692,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u4 Z1822 4),Z5701,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,Z6740,Z2666,Z2666⟩,⟨Z3543,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3543,Z3543⟩⟩,⟨⟨Z947,(R (R Z5030 u45 45) u109 109),Z947,Z947⟩,⟨(R Z2003 u47 47),Z5814,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2761 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3791,(R (R (R Z7467 u64 64) u80 80) u128 128),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4188 u86 86),(R (R Z7702 u47 47) u95 95),(R u68 Z174 68)⟩,⟨(R u96 Z1216 96),Z5224,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2220,(R Z6133 u95 95),Z2220,Z2220⟩,⟨(R u57 (R u26 Z2953 26) 57),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u57 (R u26 Z2953 26) 57),(R u57 (R u26 Z2953 26) 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4567 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1568,(R (R (R Z5543 u45 45) u106 106) u109 109),Z1568,Z1568⟩,⟨(R Z2453 u109 109),Z6526,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3209,Z7145,Z3209,Z3209⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),(R Z4910 u86 86),(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R u68 Z1860 68),(R (R Z5729 u45 45) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2699,(R Z6770 u95 95),Z2699,Z2699⟩,⟨Z3594,(R Z7323 u95 95),Z3594,Z3594⟩⟩,⟨⟨(R u4 Z989 4),Z5050,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2026,(R (R Z5830 u45 45) u109 109),Z2026,Z2026⟩,⟨(R u53 Z2818 53),Z6901,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3832,(R Z7503 u95 95),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3877,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u117 Z1069 117),(R Z5108 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2065,Z5860,Z2065,Z2065⟩,⟨Z2882,(R Z6938 u80 80),Z2882,Z2882⟩⟩,⟨⟨(R Z277 u86 86),Z4374,(R (R (R Z7765 u46 46) u64 64) u128 128),(R Z277 u86 86)⟩,⟨(R u27 Z1349 27),(R Z5270 u106 106),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨Z2243,Z6250,Z2243,Z2243⟩,⟨(R u121 Z3027 121),(R Z7069 u80 80),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z541,(R (R Z4625 u45 45) u109 109),Z541,Z541⟩,⟨Z1712,Z5571,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6673 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3352,(R Z7185 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R Z4969 u106 106),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨(R Z1949 u46 46),(R Z5770 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2728 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3707,(R (R Z7397 u64 64) u128 128),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4089 u45 45) u109 109),(R (R Z7601 u46 46) u95 95),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,(R (R Z5150 u86 86) u106 106),Z1134,Z1134⟩,⟨(R u57 Z2086 57),Z5978,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2917 57),(R Z6967 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z329,(R Z4474 u106 106),(R (R Z7794 u47 47) u95 95),Z329⟩,⟨(R Z1470 u25 25),(R (R Z5290 u45 45) u109 109),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R Z2289 u106 106),(R (R Z6340 u47 47) u80 80),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3094,Z7095,Z3094,Z3094⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4647 u45 45) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1796,(R Z5671 u106 106),Z1796,Z1796⟩,⟨Z2634,Z6719,Z2634,Z2634⟩,⟨Z3462,(R (R Z7237 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z859,Z5010,Z859,Z859⟩,⟨Z1972,(R (R Z5792 u45 45) u109 109),Z1972,Z1972⟩,⟨(R u117 Z2749 117),(R Z6845 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3761,(R (R Z7444 u80 80) u95 95),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4157 u45 45) u86 86) u109 109),(R (R Z7672 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R Z1177 u95 95),(R (R (R Z5170 u45 45) u86 86) u109 109),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2189,(R (R Z6098 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u121 Z2941 121),(R (R Z7006 u47 47) u95 95),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4529,Z7835,(R u68 Z366 68)⟩,⟨Z1509,Z5525,Z1509,Z1509⟩,⟨Z2435,(R (R Z6445 u64 64) u128 128),Z2435,Z2435⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7128 u95 95),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z654 14),Z4704,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u4 Z1831 4),(R Z5713 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2672,(R Z6745 u47 47),Z2672,Z2672⟩,⟨Z3564,(R Z7294 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R Z967 u91 91),(R (R Z5034 u45 45) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2009,(R (R Z5818 u45 45) u109 109),Z2009,Z2009⟩,⟨(R u117 Z2781 117),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3799,(R (R (R Z7478 u64 64) u80 80) u128 128),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4220,(R (R Z7726 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R Z1231 u86 86),Z5228,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2224,(R Z6153 u46 46),Z2224,Z2224⟩,⟨(R u121 Z2973 121),(R Z7038 u80 80),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4578 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1572 27),(R Z5548 u106 106),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2476 u46 46) u47 47),(R (R Z6565 u64 64) u128 128),(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7151 u64 64) u128 128),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z708,(R Z4917 u86 86),Z708,Z708⟩,⟨Z1865,Z5734,Z1865,Z1865⟩,⟨Z2704,(R (R Z6778 u64 64) u128 128),Z2704,Z2704⟩,⟨Z3620,(R Z7353 u95 95),Z3620,Z3620⟩⟩,⟨⟨(R u68 Z1004 68),Z5055,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2030,(R (R Z5834 u45 45) u109 109),Z2030,Z2030⟩,⟨(R u53 Z2822 53),Z6910,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3839,(R Z7513 u95 95),Z3839,Z3839⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R Z7528 u47 47),(R u65 Z21 65)⟩,⟨(R u68 Z1013 68),(R Z5064 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2047,Z5839,Z2047,Z2047⟩,⟨(R u117 Z2843 117),Z6919,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4230,(R (R Z7737 u46 46) u95 95),(R u65 Z214 65)⟩,⟨(R u26 Z1300 26),Z5247,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2232,(R (R Z6165 u64 64) u128 128),Z2232,Z2232⟩,⟨(R u57 Z3000 57),(R (R Z7052 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4588 u106 106),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z5556,(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,⟨Z2485,(R (R Z6592 u47 47) u95 95),Z2485,Z2485⟩,⟨(R (R Z3260 u95 95) u128 128),Z7165,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨Z717,Z4926,Z717,Z717⟩,⟨(R u117 Z1903 117),(R Z5758 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2713,(R (R Z6784 u80 80) u95 95),Z2713,Z2713⟩,⟨Z3671,(R Z7365 u95 95),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3882,(R (R Z7577 u64 64) u128 128),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,(R Z5129 u86 86),Z1090,Z1090⟩,⟨Z2071,Z5866,Z2071,Z2071⟩,⟨Z2897,(R Z6944 u80 80),Z2897,Z2897⟩⟩,⟨⟨Z302,(R (R Z4390 u45 45) u109 109),(R (R Z7773 u47 47) u95 95),Z302⟩,⟨(R u27 (R Z1367 u25 25) 27),(R Z5276 u106 106),(R u27 (R Z1367 u25 25) 27),(R u27 (R Z1367 u25 25) 27)⟩,⟨Z2254,Z6269,Z2254,Z2254⟩,⟨Z3052,(R Z7076 u80 80),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4633 u45 45) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1744,Z5584,Z1744,Z1744⟩,⟨Z2582,(R (R Z6685 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3382,(R Z7192 u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u14 Z760 14),Z4976,(R u14 Z760 14),(R u14 Z760 14)⟩,⟨Z1959,(R Z5778 u106 106),Z1959,Z1959⟩,⟨(R u117 Z2737 117),Z6821,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3715,(R (R Z7414 u80 80) u95 95),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4108,(R (R Z7622 u64 64) u128 128),(R u4 Z146 4)⟩,⟨Z1151,(R (R (R Z5157 u45 45) u86 86) u109 109),Z1151,Z1151⟩,⟨(R (R Z2131 u106 106) u109 109),Z6006,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u121 Z2930 121),Z6980,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4494,Z7803,(R u4 Z335 4)⟩,⟨Z1481,Z5297,Z1481,Z1481⟩,⟨(R Z2294 u106 106),Z6362,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3102,(R Z7103 u46 46),Z3102,Z3102⟩⟩,⟨⟨(R Z595 u80 80),Z4674,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1808,(R (R Z5683 u45 45) u109 109),Z1808,Z1808⟩,⟨Z2649,Z6732,Z2649,Z2649⟩,⟨Z3528,(R (R Z7256 u64 64) u128 128),Z3528,Z3528⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5018 u106 106),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1977,Z5798,Z1977,Z1977⟩,⟨(R u53 Z2754 53),(R Z6854 u95 95),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3778,(R (R Z7456 u80 80) u95 95),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4172 u86 86),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1182,(R Z5176 u86 86),Z1182,Z1182⟩,⟨(R Z2210 u47 47),(R Z6110 u80 80),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2946,(R (R Z7015 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z387,(R Z4554 u106 106),(R (R (R Z7847 u47 47) u64 64) u128 128),Z387⟩,⟨(R u14 Z1520 14),(R Z5532 u106 106),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2446,(R (R Z6490 u64 64) u128 128),Z2446,Z2446⟩,⟨(R (R Z3184 u46 46) u64 64),(R Z7137 u95 95),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u14 Z663 14),Z4718,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u4 Z1838 4),Z5721,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2683,(R Z6760 u46 46),Z2683,Z2683⟩,⟨Z3574,(R Z7301 u80 80),Z3574,Z3574⟩⟩,⟨⟨(R u4 Z976 4),Z5041,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2014,(R (R Z5823 u45 45) u109 109),Z2014,Z2014⟩,⟨(R Z2805 u86 86),(R Z6892 u95 95),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3823,(R (R (R Z7488 u64 64) u80 80) u128 128),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R (R Z7536 u47 47) u95 95),(R u65 Z25 65)⟩,⟨(R u53 Z1027 53),(R Z5069 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2056,Z5849,Z2056,Z2056⟩,⟨(R u117 Z2847 117),(R Z6928 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z228,Z4238,(R (R Z7747 u64 64) u128 128),Z228⟩,⟨(R u26 (R Z1310 u25 25) 26),(R (R Z5260 u45 45) u109 109),(R u26 (R Z1310 u25 25) 26),(R u26 (R Z1310 u25 25) 26)⟩,⟨Z2236,(R Z6197 u95 95),Z2236,Z2236⟩,⟨(R u57 Z3010 57),Z7058,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z493,Z4599,Z493,Z493⟩,⟨(R u1 Z1663 1),(R (R Z5562 u45 45) u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6642 u47 47),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3331,(R (R (R Z7169 u46 46) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R Z731 u47 47),Z4930,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1924,(R (R (R Z5763 u45 45) u106 106) u109 109),Z1924,Z1924⟩,⟨Z2717,(R (R Z6790 u47 47) u80 80),Z2717,Z2717⟩,⟨Z3682,(R (R (R Z7369 u64 64) u95 95) u128 128),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z3934 u106 106),(R Z7588 u95 95),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1099,(R Z5134 u86 86),Z1099,Z1099⟩,⟨Z2077,Z5871,Z2077,Z2077⟩,⟨(R Z2906 u128 128),Z6953,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z315,Z4404,(R (R (R Z7786 u64 64) u95 95) u128 128),Z315⟩,⟨(R u27 (R u26 Z1398 26) 27),Z5282,(R u27 (R u26 Z1398 26) 27),(R u27 (R u26 Z1398 26) 27)⟩,⟨Z2273,(R Z6278 u46 46),Z2273,Z2273⟩,⟨(R Z3075 u64 64),(R (R (R Z7081 u64 64) u80 80) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4638 u45 45) u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1762 u106 106),(R (R Z5655 u45 45) u109 109),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2607,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2607,Z2607⟩,⟨Z3422,(R (R Z7199 u47 47) u80 80),Z3422,Z3422⟩⟩,⟨⟨(R Z783 u32 32),Z4999,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1965,(R Z5784 u106 106),Z1965,Z1965⟩,⟨(R u117 Z2741 117),(R Z6830 u95 95),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3722,(R Z7428 u80 80),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4120,Z7633,(R u4 Z150 4)⟩,⟨Z1158,(R Z5163 u86 86),Z1158,Z1158⟩,⟨Z2151,Z6022,Z2151,Z2151⟩,⟨(R u121 Z2934 121),(R (R Z6991 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4510,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1498,Z5306,Z1498,Z1498⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R Z6398 u64 64) u128 128),(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7114 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z639,Z4686,Z639,Z639⟩,⟨Z1816,Z5687,Z1816,Z1816⟩,⟨Z2661,Z6737,Z2661,Z2661⟩,⟨Z3534,(R (R Z7282 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z5025,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z2000,Z5807,Z2000,Z2000⟩,⟨(R u53 Z2758 53),(R (R Z6868 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3786,(R (R (R (R Z7460 u64 64) u80 80) u95 95) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4185 u86 86),(R (R Z7696 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R Z1207 u32 32),(R Z5188 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2216,Z6122,Z2216,Z2216⟩,⟨(R u57 (R u26 Z2950 26) 57),(R (R Z7026 u64 64) u128 128),(R u57 (R u26 Z2950 26) 57),(R u57 (R u26 Z2950 26) 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4562 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u27 Z1565 27),Z5539,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2450 u109 109),Z6501,(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨(R Z3206 u128 128),(R (R Z7142 u47 47) u95 95),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R u14 Z675 14) u46 46),Z4732,(R (R u14 Z675 14) u46 46),(R (R u14 Z675 14) u46 46)⟩,⟨(R u68 Z1854 68),(R (R Z5726 u45 45) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2694,Z6766,Z2694,Z2694⟩,⟨Z3589,(R (R (R Z7306 u64 64) u80 80) u128 128),Z3589,Z3589⟩⟩,⟨⟨(R u4 Z984 4),Z5046,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2023,(R (R Z5827 u45 45) u109 109),Z2023,Z2023⟩,⟨(R u53 Z2809 53),(R Z6898 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3829,Z7499,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,(R (R Z7545 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u117 Z1064 117),(R (R Z5105 u86 86) u106 106),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2061,Z5856,Z2061,Z2061⟩,⟨Z2878,(R Z6934 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u14 Z248 14),Z4249,(R Z7759 u46 46),(R u14 Z248 14)⟩,⟨(R u26 Z1314 26),Z5267,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2240,(R (R Z6229 u64 64) u128 128),Z2240,Z2240⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7063,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z526,Z4611,Z526,Z526⟩,⟨(R u65 Z1694 65),Z5566,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6666,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3339,(R Z7179 u95 95),Z3339,Z3339⟩⟩,⟨⟨Z749,Z4935,Z749,Z749⟩,⟨(R Z1945 u46 46),(R (R (R Z5767 u45 45) u106 106) u109 109),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2724 53),Z6796,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3692,(R (R Z7392 u46 46) u47 47),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4066,(R Z7598 u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1129,(R Z5144 u86 86),Z1129,Z1129⟩,⟨Z2081,Z5966,Z2081,Z2081⟩,⟨(R Z2910 u128 128),(R Z6962 u95 95),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z323,Z4420,(R (R (R Z7790 u64 64) u95 95) u128 128),Z323⟩,⟨Z1447,(R (R Z5287 u45 45) u109 109),Z1447,Z1447⟩,⟨Z2278,(R Z6310 u80 80),Z2278,Z2278⟩,⟨Z3088,Z7087,Z3088,Z3088⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4643 u45 45) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1782,Z5660,Z1782,Z1782⟩,⟨Z2611,(R (R Z6710 u64 64) u128 128),Z2611,Z2611⟩,⟨Z3451,Z7220,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z849 65),Z5007,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1969,(R (R Z5789 u45 45) u109 109),Z1969,Z1969⟩,⟨(R u117 Z2745 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3756,(R Z7439 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4142 u86 86),(R (R Z7656 u46 46) u95 95),(R u68 Z159 68)⟩,⟨Z1167,(R (R (R Z5167 u45 45) u86 86) u109 109),Z1167,Z1167⟩,⟨Z2160,Z6030,Z2160,Z2160⟩,⟨(R u121 Z2938 121),Z6999,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4521 u45 45) u109 109),(R Z7823 u46 46),(R u4 Z352 4)⟩,⟨(R u26 (R u14 Z1506 14) 26),Z5521,(R u26 (R u14 Z1506 14) 26),(R u26 (R u14 Z1506 14) 26)⟩,⟨Z2432,Z6430,Z2432,Z2432⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7120,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4694,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u4 Z1825 4),Z5706,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2667,Z6742,Z2667,Z2667⟩,⟨Z3548,(R Z7290 u47 47),Z3548,Z3548⟩⟩,⟨⟨Z956,(R (R Z5031 u45 45) u109 109),Z956,Z956⟩,⟨Z2005,Z5815,Z2005,Z2005⟩,⟨(R u53 Z2762 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3792,(R (R (R Z7473 u64 64) u80 80) u128 128),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4206,(R Z7703 u95 95),(R u1 Z176 1)⟩,⟨(R u96 Z1217 96),(R Z5225 u106 106),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2221,Z6142,Z2221,Z2221⟩,⟨(R u57 Z2954 57),(R Z7034 u47 47),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4570 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1569,(R Z5544 u106 106),Z1569,Z1569⟩,⟨Z2454,(R (R Z6529 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3211,Z7147,Z3211,Z3211⟩⟩,⟨⟨Z705,(R Z4912 u86 86),Z705,Z705⟩,⟨(R u68 Z1862 68),(R (R Z5730 u45 45) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2700,Z6773,Z2700,Z2700⟩,⟨Z3595,(R Z7328 u46 46),Z3595,Z3595⟩⟩,⟨⟨(R u4 Z990 4),Z5052,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2027,(R (R Z5831 u45 45) u109 109),Z2027,Z2027⟩,⟨(R u53 Z2819 53),(R Z6902 u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3833,Z7506,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3878,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R Z1070 u86 86),(R Z5109 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2066,Z5861,Z2066,Z2066⟩,⟨(R Z2883 u64 64),(R Z6940 u80 80),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4382 u106 106),(R (R (R Z7767 u47 47) u64 64) u128 128),(R (R Z279 u78 78) u86 86)⟩,⟨(R u27 Z1358 27),(R Z5271 u106 106),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2245,Z6254,Z2245,Z2245⟩,⟨(R u121 Z3028 121),(R Z7071 u80 80),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4626 u45 45) u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1729,Z5573,Z1729,Z1729⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6677 u47 47),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3353,(R (R Z7187 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R (R Z755 u80 80) u95 95),Z4970,(R (R Z755 u80 80) u95 95),(R (R Z755 u80 80) u95 95)⟩,⟨Z1952,(R Z5773 u106 106),Z1952,Z1952⟩,⟨(R u53 Z2729 53),(R Z6809 u95 95),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3708,(R Z7398 u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4090 u45 45) u109 109),(R Z7603 u95 95),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,(R (R Z5151 u86 86) u106 106),Z1135,Z1135⟩,⟨(R u57 Z2091 57),Z5986,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2920 57),Z6969,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z330,Z4478,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z330⟩,⟨Z1471,(R (R Z5291 u45 45) u109 109),Z1471,Z1471⟩,⟨(R Z2290 u106 106),(R (R (R Z6346 u64 64) u80 80) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3098,Z7097,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4648 u45 45) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1799,(R (R Z5672 u45 45) u109 109),Z1799,Z1799⟩,⟨Z2635,Z6725,Z2635,Z2635⟩,⟨Z3469,Z7242,Z3469,Z3469⟩⟩,⟨⟨Z864,(R Z5012 u106 106),Z864,Z864⟩,⟨Z1973,(R (R Z5793 u45 45) u109 109),Z1973,Z1973⟩,⟨(R u117 Z2750 117),(R (R Z6847 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3762,(R (R Z7449 u46 46) u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4158 u45 45) u86 86) u109 109),(R Z7674 u46 46),(R u68 Z163 68)⟩,⟨Z1178,(R (R (R Z5171 u45 45) u86 86) u109 109),Z1178,Z1178⟩,⟨Z2191,(R (R Z6100 u64 64) u128 128),Z2191,Z2191⟩,⟨(R u121 Z2942 121),(R Z7007 u95 95),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4537,(R (R Z7836 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u14 Z1510 14),Z5526,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2436,(R (R Z6446 u64 64) u128 128),Z2436,Z2436⟩,⟨(R Z3180 u64 64),Z7129,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u14 Z655 14),Z4706,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u4 Z1833 4),(R Z5714 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2674,(R (R Z6747 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3566,(R Z7296 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z5035 u45 45) u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2010,(R (R Z5819 u45 45) u109 109),Z2010,Z2010⟩,⟨(R u117 Z2782 117),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3801,(R (R (R Z7482 u64 64) u80 80) u128 128),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4221 u45 45) u109 109),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u121 Z1279 121),Z5229,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2225,(R Z6154 u46 46),Z2225,Z2225⟩,⟨(R u121 Z2974 121),Z7042,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z440,(R Z4579 u106 106),Z440,Z440⟩,⟨Z1573,(R Z5549 u106 106),Z1573,Z1573⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z6566 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7157 u64 64) u128 128),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z710,(R Z4918 u86 86),Z710,Z710⟩,⟨Z1871,Z5737,Z1871,Z1871⟩,⟨Z2706,(R Z6780 u80 80),Z2706,Z2706⟩,⟨Z3633,(R Z7359 u47 47),Z3633,Z3633⟩⟩,⟨⟨(R u68 Z1006 68),Z5056,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2032,(R (R Z5835 u45 45) u109 109),Z2032,Z2032⟩,⟨(R u117 Z2833 117),Z6912,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3840,Z7514,Z3840,Z3840⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31077 ok31077)
