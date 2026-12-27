import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s29032 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1105948) (lf 108864805060676) (lf 90117)) (node (lf 96218610196643) (lf 112161729380396) (lf 96218610196643) (lf 96218610196643)) (node (lf 7047094345) (lf 15234367508) (lf 7047094345) (lf 7047094345)) (node (lf 974899) (lf 828750296124751892) (lf 974899) (lf 974899))) (node (node (lf 1812045835) (lf 12483354682) (lf 1812045835) (lf 1812045835)) (node (lf 130303739076749) (lf 963865983809404974) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916739) (lf 1044959919260631078) (lf 14295916739) (lf 14295916739)) (node (lf 2056379) (lf 12617695254) (lf 2056379) (lf 2056379))) (node (node (lf 1812127763) (lf 1144013269854748700) (lf 1812127763) (lf 1812127763)) (node (lf 11363716796102272647188) (lf 138552290541646) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 140752254075040) (lf 972854491231715340) (lf 140752254075040) (lf 140752254075040)) (node (lf 3162395) (lf 103364831084576) (lf 3162395) (lf 3162395))) (node (node (lf 1279039888305586188) (lf 98966650126366) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 140200551866527) (lf 9371900865823608832078) (lf 140200551866527) (lf 140200551866527)) (node (lf 1941675) (lf 140747017977870) (lf 1941675) (lf 1941675)) (node (lf 3473751) (lf 140750106263600) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1204359) (lf 10603446279) (lf 14765719640) (lf 1204359)) (node (lf 3825606697) (lf 9371864818334892130348) (lf 3825606697) (lf 3825606697)) (node (lf 13758980291) (lf 15234940950) (lf 13758980291) (lf 13758980291)) (node (lf 1859795) (lf 103366441500692) (lf 1859795) (lf 1859795))) (node (node (lf 42333143932939) (lf 927843783054671879) (lf 42333143932939) (lf 42333143932939)) (node (lf 105015240155307) (lf 139650057355316) (lf 105015240155307) (lf 105015240155307)) (node (lf 9003002018649834406084) (lf 1044959920468590648) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2089087) (lf 720660608143589402) (lf 2089087) (lf 2089087))) (node (node (lf 10256524826167014998022) (lf 1144016568389681180) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 101716906541208) (lf 17046683738) (lf 101716906541208) (lf 101716906541208)) (node (lf 128108474179749) (lf 8559982881516640485388) (lf 128108474179749) (lf 128108474179749)) (node (lf 3211559) (lf 891800692518862880) (lf 3211559) (lf 3211559))) (node (node (lf 88521357582479) (lf 138549069316126) (lf 88521357582479) (lf 88521357582479)) (node (lf 5033730115) (lf 9371981933915436531796) (lf 5033730115) (lf 5033730115)) (node (lf 7315497005) (lf 990883187016384526) (lf 7315497005) (lf 7315497005)) (node (lf 3424613) (lf 972880885953790008) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1105927) (lf 963864887183458348) (lf 1105927) (lf 1105927)) (node (lf 3959808043) (lf 98967723868206) (lf 3959808043) (lf 3959808043)) (node (lf 130305886822541) (lf 16845586458) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980549845) (lf 120959030247444) (lf 16980549845) (lf 16980549845))) (node (node (lf 81604190059559036492267526) (lf 1026937269984591879) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8781505959783715651726) (lf 7896161325630509187124) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1108004270019068054) (lf 140752723673156) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2105599) (lf 855787293628678170) (lf 2105599) (lf 2105599))) (node (node (lf 5972893717) (lf 1135024762163740700) (lf 5972893717) (lf 5972893717)) (node (lf 103916399648923) (lf 8412643141396086767674) (lf 103916399648923) (lf 103916399648923)) (node (lf 135805189808295) (lf 792710505600253964) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391803) (lf 7231952429390097743908) (lf 3391803) (lf 3391803))) (node (node (lf 10625473221738958618640) (lf 7822347315643144585246) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 125907840311491) (lf 1022435872064864268) (lf 125907840311491) (lf 125907840311491)) (node (lf 8523735087) (lf 1153025967741452302) (lf 8523735087) (lf 8523735087)) (node (lf 3424627) (lf 12348686392) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1253511) (lf 1026916381478387758) (lf 1253511) (lf 1253511)) (node (lf 11068532859376786292772) (lf 7527109347266800336942) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130855776895118) (lf 1022408385884373028) (lf 130855776895118) (lf 130855776895118)) (node (lf 139654554501334) (lf 846764700942467094) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 2214731789) (lf 1144001175226662940) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (node (lf 12765696388194831515674) (lf 2056412) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195149) (lf 90170691190816) (lf 3195149) (lf 3195149))) (node (node (lf 50031738740763) (lf 7895981169550786134046) (lf 50031738740763) (lf 50031738740763)) (node (lf 1135011022429913260) (lf 7896134317226884448332) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15638241449) (lf 7969849200743446724620) (lf 15638241449) (lf 15638241449)) (node (lf 3490125) (lf 120958896881702) (lf 3490125) (lf 3490125))) (node (node (lf 88253503491431971867082756) (lf 1144001175227154462) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486173379) (lf 1022435872199081998) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906709681) (lf 828744798566531092) (lf 15906709681) (lf 15906709681)) (node (lf 3473789) (lf 14765490256) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 286727) (lf 116553869918213) (lf 8560262135479863541828) (lf 286727)) (node (lf 8486285992611741450374) (lf 11543461932) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012103) (lf 16846127124) (lf 15638012103) (lf 15638012103)) (node (lf 111830139851395718072385586) (lf 972865486348091412) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5033385995) (lf 14362386518) (lf 5033385995) (lf 5033385995)) (node (lf 8707655931444491223180) (lf 1135002771931217966) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 963886882651390098) (lf 1022425978875985968) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 208915598884980) (lf 107762206408726) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 14161207443) (lf 14227767324) (lf 14161207443) (lf 14161207443)) (node (lf 134702859493557) (lf 125358553464916) (lf 134702859493557) (lf 134702859493557)) (node (lf 1892579) (lf 140746883760140) (lf 1892579) (lf 1892579)) (node (lf 3522845) (lf 1044938478381236256) (lf 3522845) (lf 3522845))) (node (node (lf 34636831121435) (lf 7822230222052832739358) (lf 34636831121435) (lf 34636831121435)) (node (lf 139650796044446) (lf 9371909873022863589454) (lf 139650796044446) (lf 139650796044446)) (node (lf 1958059) (lf 990876589946519566) (lf 1958059) (lf 1958059)) (node (lf 3277145) (lf 1153025970023153712) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597579) (lf 954849988058529799) (lf 1597579) (lf 1597579)) (node (lf 11879653543) (lf 9371873825534146887724) (lf 11879653543) (lf 11879653543)) (node (lf 927853687049044106) (lf 1130491477735243802) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2007157) (lf 120958627545108) (lf 2007157) (lf 2007157))) (node (node (lf 81000833945388945089052676) (lf 927853678659469317) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015240155279) (lf 9371783757939645825076) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761367) (lf 15235514556) (lf 1761367) (lf 1761367)) (node (lf 1720444884832075838) (lf 8560009910810986151962) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 711652314142883974) (lf 1135019264605519900) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12416516248) (lf 138553901154406) (lf 12416516248) (lf 12416516248)) (node (lf 9003056068993060733092) (lf 846764700271378444) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3375405) (lf 10738073632) (lf 3375405) (lf 3375405))) (node (node (lf 105014032031895) (lf 7822257243650597011486) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161600707) (lf 1144031961552732246) (lf 14161600707) (lf 14161600707)) (node (lf 1941677) (lf 990888684574605326) (lf 1941677) (lf 1941677)) (node (lf 3408231) (lf 855785089639366712) (lf 3408231) (lf 3408231)))) (node (node (node (lf 581639) (lf 1135001673023848492) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 810743596478529582) (lf 11611234467) (lf 11611234467)) (node (lf 1062962225558880396) (lf 1022408385615937568) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443416757) (lf 972885277557686292) (lf 16443416757) (lf 16443416757))) (node (node (lf 113810124955787) (lf 1144030862041055239) (lf 113810124955787) (lf 113810124955787)) (node (lf 26941189365801) (lf 963869282344288308) (lf 26941189365801) (lf 26941189365801)) (node (lf 5973401685) (lf 15235334214) (lf 5973401685) (lf 5973401685)) (node (lf 3326211) (lf 990896381961420826) (lf 3326211) (lf 3326211))) (node (node (lf 10805780631) (lf 138546787336220) (lf 10805780631) (lf 10805780631)) (node (lf 105015911211163) (lf 954865381624414266) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076870067985174806694) (lf 7969822179145682452492) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522875) (lf 1153022670682914852) (lf 3522875) (lf 3522875))) (node (node (lf 2617548835) (lf 9298086841542593069086) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 1044959917515800588) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1958095) (lf 108861181181966) (lf 1958095) (lf 1958095)) (node (lf 3375481) (lf 1153040264211398712) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1253509) (lf 837768495663366196) (lf 1253509) (lf 1253509)) (node (lf 97318390292645) (lf 9297996778346138517550) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396576851988690042896) (lf 124805576261668) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1693418338862825560) (lf 8560009908611962896406) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 5436088337) (lf 954857684640038940) (lf 5436088337) (lf 5436088337)) (node (lf 3959840803) (lf 116561923440716) (lf 3959840803) (lf 3959840803)) (node (lf 16980353229) (lf 5903597691702104670220) (lf 16980353229) (lf 16980353229)) (node (lf 3162383) (lf 792721500716531744) (lf 3162383) (lf 3162383))) (node (node (lf 837756402512576650) (lf 9371720695450234617886) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1564735) (lf 9371900864724097204300) (lf 1564735) (lf 1564735)) (node (lf 893003) (lf 1153025967607234572) (lf 893003) (lf 893003)) (node (lf 3211601) (lf 990899681301659686) (lf 3211601) (lf 3211601))) (node (node (lf 125905692565667) (lf 9372080983420424912926) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 140754333843470) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1153052362330144944) (lf 120956345565204) (lf 1153052362330144944) (lf 1153052362330144944)) (node (lf 3383707) (lf 1802428) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548875) (lf 125353251864604) (lf 118760544075846) (lf 548875)) (node (lf 1384489) (lf 139649520484396) (lf 1384489) (lf 1384489)) (node (lf 1044953874296258756) (lf 1022401787874983958) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 2007251) (lf 140748226035732) (lf 2007251) (lf 2007251))) (node (node (lf 13624254603) (lf 16912523388) (lf 13624254603) (lf 13624254603)) (node (lf 1433647) (lf 9371981913024715604014) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486623812) (lf 1044959919931719728) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141304224522429) (lf 14765178902) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 29139004465171) (lf 15435874332) (lf 29139004465171) (lf 29139004465171)) (node (lf 1098981675520925874) (lf 14362034262) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 59930430971941) (lf 8559964867118130970636) (lf 59930430971941) (lf 59930430971941)) (node (lf 3244321) (lf 990896382364074016) (lf 3244321) (lf 3244321))) (node (node (lf 17044242358287) (lf 102265185058846) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228325409) (lf 9298194954321929224270) (lf 4228325409) (lf 4228325409)) (node (lf 2056363) (lf 720654011073822734) (lf 2056363) (lf 2056363)) (node (lf 3440987) (lf 120958090870832) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7158066364012550996100) (lf 1134993975837704199) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 963864884297777196) (lf 12416524453) (lf 12416524453)) (node (lf 59928820162573) (lf 124807187480602) (lf 59928820162573) (lf 59928820162573)) (node (lf 958517) (lf 12617121812) (lf 958517) (lf 958517))) (node (node (lf 112711552868493) (lf 1026932874152804428) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015105904783) (lf 8412634130898297126964) (lf 105015105904783) (lf 105015105904783)) (node (lf 12618104419007622332438) (lf 127558584074344) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140204310388927) (lf 7010555466210603302938) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 963857191810515078) (lf 1026933971449659420) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11585104751532957909018) (lf 7822338323837052616762) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 108203214782563847118798918) (lf 990879888347234316) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408175) (lf 140752253616160) (lf 3408175) (lf 3408175))) (node (node (lf 855771900802187414) (lf 9297996769550045495326) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 55530505150531) (lf 1144039658134208602) (lf 55530505150531) (lf 55530505150531)) (node (lf 16980484301) (lf 101164599672846) (lf 16980484301) (lf 16980484301)) (node (lf 3359083) (lf 7969876246530466807864) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1630343) (lf 11677319175) (lf 1630343) (lf 1630343)) (node (lf 12550791339) (lf 113261375242286) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 124805307826208) (lf 1695823) (lf 1695823)) (node (lf 974951) (lf 17180524564) (lf 974951) (lf 974951))) (node (node (lf 7600842263877932630150) (lf 1135032459349426276) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 97318524526761) (lf 9371972909123995729972) (lf 97318524526761) (lf 97318524526761)) (node (lf 14564384969) (lf 1859664) (lf 14564384969) (lf 14564384969)) (node (lf 3547567) (lf 108861986488346) (lf 3547567) (lf 3547567))) (node (node (lf 14563942553) (lf 1144040757645852700) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150619963546) (lf 9298122885732774887482) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047274537) (lf 855787292689154060) (lf 7047274537) (lf 7047274537)) (node (lf 3522881) (lf 17181212708) (lf 3522881) (lf 3522881))) (node (node (lf 11476967587) (lf 9298113863140357341214) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172896167501956) (lf 1022401787338113038) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16040911023) (lf 1153040261392826382) (lf 16040911023) (lf 16040911023)) (node (lf 3506553) (lf 1153049060304551992) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1384593) (lf 98964972716084) (lf 1384593) (lf 1384593)) (node (lf 95119232770189) (lf 8486421103894734667822) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513254010118275088) (lf 1044959919126413348) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 1693418338057388088) (lf 990883187553255446) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 11879456911) (lf 1144008871808172060) (lf 11879456911) (lf 11879456911)) (node (lf 12148170915) (lf 126457528238156) (lf 12148170915) (lf 12148170915)) (node (lf 14832836769) (lf 720652908340871180) (lf 14832836769) (lf 14832836769)) (node (lf 3227925) (lf 846777895753285664) (lf 3227925) (lf 3227925))) (node (node (lf 102264984453258) (lf 7527055295275178770462) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228243487) (lf 1135019264605634636) (lf 4228243487) (lf 4228243487)) (node (lf 909355) (lf 118756651761676) (lf 909355) (lf 909355)) (node (lf 3375445) (lf 990893084902883376) (lf 3375445) (lf 3375445))) (node (node (lf 6641602578041397330052) (lf 8486285994806401679404) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 124805710135316) (lf 1646665) (lf 1646665)) (node (lf 140753327947952) (lf 828746997589819412) (lf 140753327947952) (lf 140753327947952)) (node (lf 3506559) (lf 107764890763326) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204357) (lf 774706006386376734) (lf 1044953867785797712) (lf 1204357)) (node (lf 7046766631) (lf 7600977387255553949740) (lf 7046766631) (lf 7046766631)) (node (lf 6107553867) (lf 1022425977131155478) (lf 6107553867) (lf 6107553867)) (node (lf 2023635) (lf 120957419438100) (lf 2023635) (lf 2023635))) (node (node (lf 11476885643) (lf 17046741118) (lf 11476885643) (lf 11476885643)) (node (lf 34637770711055) (lf 116560312827956) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510330785989) (lf 124806918438968) (lf 121510330785989) (lf 121510330785989)) (node (lf 9445872513900345131196) (lf 6789122479731647971354) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 83418980732527781374738436) (lf 954865381221548060) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515577) (lf 139652339056726) (lf 1515577) (lf 1515577)) (node (lf 107598678076771388835266596) (lf 7010456379322219577356) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195173) (lf 882793493264105504) (lf 3195173) (lf 3195173))) (node (node (lf 10551816850933027127318) (lf 117658348077086) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 175926021652512) (lf 9371909876321398472788) (lf 175926021652512) (lf 175926021652512)) (node (lf 7315693645) (lf 90169483231246) (lf 7315693645) (lf 7315693645)) (node (lf 3318163) (lf 1153049059767681072) (lf 3318163) (lf 3318163)))) (node (node (node (lf 565253) (lf 837764097616855084) (lf 565253) (lf 565253)) (node (lf 15637881001) (lf 1135001672419590188) (lf 15637881001) (lf 15637881001)) (node (lf 112713566560397) (lf 1022435873004388378) (lf 112713566560397) (lf 112713566560397)) (node (lf 7852564565) (lf 127555966140436) (lf 7852564565) (lf 7852564565))) (node (node (lf 918828891648401540) (lf 954876376337989639) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 131404458745999) (lf 927840485325258804) (lf 131404458745999) (lf 131404458745999)) (node (lf 118211661586583) (lf 1044959920871243838) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153061709118554302) (lf 7969822186842263846938) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 3825410071) (lf 1035944469373550620) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559987) (lf 9371864826031473524794) (lf 105016045559987) (lf 105016045559987)) (node (lf 135805324288199) (lf 846766899294666764) (lf 135805324288199) (lf 135805324288199)) (node (lf 3375413) (lf 6789194542823244169252) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 8412634118803669221406) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 124803965157388) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 8523735143) (lf 120958896685070) (lf 8523735143) (lf 8523735143)) (node (lf 3285391) (lf 1153029269094957112) (lf 3285391) (lf 3285391)))) (node (node (node (lf 598041) (lf 927837189676056622) (lf 598041) (lf 598041)) (node (lf 1417261) (lf 125356003328046) (lf 1417261) (lf 1417261)) (node (lf 113813078204559) (lf 15235022880) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986798679) (lf 17181671444) (lf 7986798679) (lf 7986798679))) (node (node (lf 1140973581) (lf 837756396002066460) (lf 1140973581) (lf 1140973581)) (node (lf 11879702673) (lf 116560715481146) (lf 11879702673) (lf 11879702673)) (node (lf 977398781112287384) (lf 15235481688) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3227913) (lf 14765211674) (lf 3227913) (lf 3227913))) (node (node (lf 32437673631771) (lf 94568603549726) (lf 32437673631771) (lf 32437673631771)) (node (lf 139100906021045) (lf 1144016568389943354) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108608659625) (lf 12617613324) (lf 128108608659625) (lf 128108608659625)) (node (lf 3162439) (lf 1153018272770555942) (lf 3162439) (lf 3162439))) (node (node (lf 1351717) (lf 9371909846634584522782) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 1022413881966198798) (lf 118211393167559) (lf 118211393167559)) (node (lf 17248936169) (lf 17181032462) (lf 17248936169) (lf 17248936169)) (node (lf 3375485) (lf 120959433932868) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1646761) (lf 1144013269854748677) (lf 1646761) (lf 1646761)) (node (lf 103915728511117) (lf 927837186790375470) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107619411) (lf 124807187578918) (lf 6107619411) (lf 6107619411)) (node (lf 1007707) (lf 990893083158052886) (lf 1007707) (lf 1007707))) (node (node (lf 792721505079378060) (lf 12080021532) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 1482805) (lf 117661569302606) (lf 1482805) (lf 1482805)) (node (lf 14765719712) (lf 103363488415756) (lf 14765719712) (lf 14765719712)) (node (lf 3162391) (lf 990893083829141536) (lf 3162391) (lf 3162391))) (node (node (lf 18143888187405) (lf 783713202621235230) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705567) (lf 9372081008709192351820) (lf 69823216705567) (lf 69823216705567)) (node (lf 109412288176133264657432618) (lf 17181016076) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3490133) (lf 882808892869345328) (lf 3490133) (lf 3490133))) (node (node (lf 8412526040113757855876) (lf 7822230229749414133804) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416069) (lf 124807320944660) (lf 5436416069) (lf 5436416069)) (node (lf 958515) (lf 120956614033428) (lf 958515) (lf 958515)) (node (lf 98964972404764) (lf 1153040264614051902) (lf 98964972404764) (lf 98964972404764)))))) (node (node (node (node (node (lf 155653) (lf 112155286536197) (lf 972885277557784644) (lf 155653)) (node (lf 127005338443943) (lf 113261241024556) (lf 127005338443943) (lf 127005338443943)) (node (lf 7047159881) (lf 124809065988116) (lf 7047159881) (lf 7047159881)) (node (lf 811091) (lf 103364830691348) (lf 811091) (lf 811091))) (node (node (lf 2885787659) (lf 13691297868) (lf 2885787659) (lf 2885787659)) (node (lf 130304812884109) (lf 9371909855430677545006) (lf 130304812884109) (lf 130304812884109)) (node (lf 14295916691) (lf 140752723427366) (lf 14295916691) (lf 14295916691)) (node (lf 2072701) (lf 990896381692985366) (lf 2072701) (lf 2072701))) (node (node (lf 3422773267) (lf 12482723868) (lf 3422773267) (lf 3422773267)) (node (lf 11363716797751741415444) (lf 139651802185806) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 827491) (lf 120955674460172) (lf 827491) (lf 827491)) (node (lf 3375389) (lf 972880884343177248) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 6862999530218191224862) (lf 1302559) (lf 1302559)) (node (lf 140200551768223) (lf 963883575995449422) (lf 140200551768223) (lf 140200551768223)) (node (lf 1958115) (lf 990874390923231246) (lf 1958115) (lf 1958115)) (node (lf 3490135) (lf 855780691592855600) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597575) (lf 10604306462) (lf 17181638744) (lf 1597575)) (node (lf 7046832169) (lf 7822347323339725979692) (lf 7046832169) (lf 7046832169)) (node (lf 13758980235) (lf 16845553686) (lf 13758980235) (lf 13758980235)) (node (lf 1859763) (lf 855785088431357972) (lf 1859763) (lf 1859763))) (node (node (lf 42333143965709) (lf 954865384510095418) (lf 42333143965709) (lf 42333143965709)) (node (lf 97318524510351) (lf 7527109350565335220276) (lf 97318524510351) (lf 97318524510351)) (node (lf 1098999269854716114) (lf 140752723574840) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1720444884832141422) (lf 7969714100451206758426) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 84023517438318590189256710) (lf 927853678659469340) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416614568) (lf 126459138850916) (lf 12416614568) (lf 12416614568)) (node (lf 9003074085041039229124) (lf 1153006176397639692) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3227943) (lf 108862389141536) (lf 3227943) (lf 3227943))) (node (node (lf 105014166282391) (lf 139648580960286) (lf 105014166282391) (lf 105014166282391)) (node (lf 13356277955) (lf 9372081013107238862932) (lf 13356277955) (lf 13356277955)) (node (lf 1941733) (lf 1153012773601722382) (lf 1941733) (lf 1941733)) (node (lf 3457381) (lf 120958897029176) (lf 3457381) (lf 3457381)))) (node (node (node (lf 122887) (lf 94566926204972) (lf 122887) (lf 122887)) (node (lf 3959775267) (lf 7527082325669036064814) (lf 3959775267) (lf 3959775267)) (node (lf 130306960629901) (lf 1044959918455324698) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980549813) (lf 12751192084) (lf 16980549813) (lf 16980549813))) (node (node (lf 81605370651179753903570950) (lf 1035944471454072916) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8781505959783715618958) (lf 954862083089530932) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108004270018969750) (lf 124807857963078) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2105597) (lf 120958896783386) (lf 2105597) (lf 2105597))) (node (node (lf 3825475609) (lf 1144031961552699420) (lf 3825475609) (lf 3825475609)) (node (lf 103916399583387) (lf 9298086856935755857978) (lf 103916399583387) (lf 103916399583387)) (node (lf 9076870068535266394310) (lf 990888684440387596) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440955) (lf 990893084097576996) (lf 3440955) (lf 3440955))) (node (node (lf 10805829785) (lf 7896134291938117009438) (lf 10805829785) (lf 10805829785)) (node (lf 125908377182403) (lf 124809334849548) (lf 125908377182403) (lf 125908377182403)) (node (lf 7449731119) (lf 107761669537806) (lf 7449731119) (lf 7449731119)) (node (lf 3506547) (lf 140749837041720) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1384583) (lf 1035923580733145134) (lf 1384583) (lf 1384583)) (node (lf 11068532859376786292748) (lf 7822257252446690033710) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 130855776862350) (lf 1022418281489170468) (lf 130855776862350) (lf 130855776862350)) (node (lf 7986815065) (lf 7969714098252183502870) (lf 7986815065) (lf 7986815065))) (node (node (lf 3288473613) (lf 810742494416699420) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 138550948364346) (lf 3959857203) (lf 3959857203)) (node (lf 12765696388194831515674) (lf 127558584336488) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244301) (lf 846768000148488224) (lf 3244301) (lf 3244301))) (node (node (lf 85232590831888008332066826) (lf 774706003366477854) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 138551150198964) (lf 9371873843126332932172) (lf 138551150198964) (lf 138551150198964)) (node (lf 1049465172316979368) (lf 990896381021896716) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3539277) (lf 12617826342) (lf 3539277) (lf 3539277))) (node (node (lf 88255274414891845003001860) (lf 9298185920734395400222) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 124809334865934) (lf 127008023044291) (lf 127008023044291)) (node (lf 17248919729) (lf 103364159520788) (lf 17248919729) (lf 17248919729)) (node (lf 3506557) (lf 120960776110168) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548871) (lf 116557158711324) (lf 14765555780) (lf 548871)) (node (lf 1035920284480454790) (lf 125355869110316) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270277) (lf 1859604) (lf 14564270277) (lf 14564270277)) (node (lf 2023669) (lf 120957016735764) (lf 2023669) (lf 2023669))) (node (node (lf 9597722763) (lf 1089626) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486540) (lf 1144009971320176686) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1744981) (lf 124806381568048) (lf 1744981) (lf 1744981)) (node (lf 208915598884972) (lf 108861718052886) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 12013756563) (lf 14362001436) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025317) (lf 126458065109076) (lf 134702591025317) (lf 134702591025317)) (node (lf 1859779) (lf 846759202713157644) (lf 1859779) (lf 1859779)) (node (lf 3522847) (lf 140750106132512) (lf 3522847) (lf 3522847))) (node (node (lf 18144022421519) (lf 810734800385507358) (lf 18144022421519) (lf 18144022421519)) (node (lf 1144019321196232862) (lf 1135020364117262414) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859787) (lf 84671925010446) (lf 1859787) (lf 1859787)) (node (lf 3342681) (lf 990899681972748336) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1335443) (lf 954849991481524254) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 7896161321232462676012) (lf 12416524455) (lf 12416524455)) (node (lf 1679437) (lf 1022407285701640218) (lf 1679437) (lf 1679437)) (node (lf 1024117) (lf 12348489748) (lf 1024117) (lf 1024117))) (node (node (lf 81000834017446539126980612) (lf 927853678659469319) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458762415) (lf 7600977391653600460852) (lf 131404458762415) (lf 131404458762415)) (node (lf 48934106488855) (lf 16846127292) (lf 48934106488855) (lf 48934106488855)) (node (lf 14093884496544902529086) (lf 1153009475872096282) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 7895918115861830975622) (lf 1144026463994478620) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716906541208) (lf 139653412798566) (lf 101716906541208) (lf 101716906541208)) (node (lf 9003074083391570215076) (lf 7010483400919983849484) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440941) (lf 1044923081460154400) (lf 3440941) (lf 3440941))) (node (node (lf 105014032031887) (lf 7896044219945569435678) (lf 105014032031887) (lf 105014032031887)) (node (lf 14161633475) (lf 9371972927815693402198) (lf 14161633475) (lf 14161633475)) (node (lf 16980484325) (lf 1153018271159943182) (lf 16980484325) (lf 16980484325)) (node (lf 3424615) (lf 990896383974686776) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1171591) (lf 1144008872278605868) (lf 1171591) (lf 1171591)) (node (lf 12550774955) (lf 9371756733043346669614) (lf 12550774955) (lf 12550774955)) (node (lf 1062970472097464460) (lf 1022413883174158368) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1135041811574325428) (lf 13153894420) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 113811198828687) (lf 117656670388310) (lf 113811198828687) (lf 113811198828687)) (node (lf 3288719405) (lf 9371909858729212428340) (lf 3288719405) (lf 3288719405)) (node (lf 12691760790363645214744) (lf 1044959921408114758) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3416479) (lf 104463939911706) (lf 3416479) (lf 3416479))) (node (node (lf 12416393367) (lf 139646433181724) (lf 12416393367) (lf 12416393367)) (node (lf 102816351084699) (lf 9298113878533520130106) (lf 102816351084699) (lf 102816351084699)) (node (lf 1908841) (lf 990893082486964236) (lf 1908841) (lf 1908841)) (node (lf 3350935) (lf 855787294299766820) (lf 3350935) (lf 3350935))) (node (node (lf 2885984291) (lf 9371873817837565493278) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 140752723214348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1958063) (lf 8560181040999756775438) (lf 1958063) (lf 1958063)) (node (lf 3408249) (lf 14765457464) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1384581) (lf 918833288956182580) (lf 1384581) (lf 1384581)) (node (lf 103915728511147) (lf 9371783754641110941742) (lf 103915728511147) (lf 103915728511147)) (node (lf 12396576851988690042896) (lf 1022435873675477028) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1693418338862825528) (lf 6125057705276382412822) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 5436219409) (lf 963864884028997660) (lf 5436219409) (lf 5436219409)) (node (lf 3959840787) (lf 117661435084876) (lf 3959840787) (lf 3959840787)) (node (lf 139103053717709) (lf 6493893502061884063756) (lf 139103053717709) (lf 139103053717709)) (node (lf 3244303) (lf 990888685782564896) (lf 3244303) (lf 3244303))) (node (node (lf 86871821664394) (lf 6641611579735509680158) (lf 86871821664394) (lf 86871821664394)) (node (lf 4228341807) (lf 963882476483821644) (lf 4228341807) (lf 4228341807)) (node (lf 892971) (lf 1153029266142167052) (lf 892971) (lf 892971)) (node (lf 3244369) (lf 120957419782182) (lf 3244369) (lf 3244369))) (node (node (lf 125906229436579) (lf 95669054717996) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466154191170060422) (lf 124804904730644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130857723297968) (lf 10066509844) (lf 130857723297968) (lf 130857723297968)) (node (lf 3408255) (lf 17181671612) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 286739) (lf 138547391594524) (lf 14765572166) (lf 286739)) (node (lf 2751782949) (lf 7600896322462261133356) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 1022405086409916438) (lf 1663051) (lf 1663051)) (node (lf 2007219) (lf 882795691481792532) (lf 2007219) (lf 2007219))) (node (node (lf 10403045515) (lf 16912449543) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994343) (lf 9372080992216517935150) (lf 34637904994343) (lf 34637904994343)) (node (lf 12544308436063486623764) (lf 124807187726392) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 139104664395965) (lf 140752253534230) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 29139004497941) (lf 16912449564) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098979476296319140) (lf 125358687682646) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 57731139018789) (lf 5903651734897633214476) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277089) (lf 104464342564896) (lf 3277089) (lf 3277089))) (node (node (lf 34636696870935) (lf 112160789856286) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228259873) (lf 9371981930616901648462) (lf 4228259873) (lf 4228259873)) (node (lf 1663147) (lf 990879888481452046) (lf 1663147) (lf 1663147)) (node (lf 3473755) (lf 11811815472) (lf 3473755) (lf 3473755)))) (node (node (node (lf 106501) (lf 783720902088310828) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 9298122878036193493036) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386436) (lf 138001327013914) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8389566565) (lf 118759872987156) (lf 8389566565) (lf 8389566565))) (node (node (lf 774698310208405636) (lf 1026932871938015239) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105015105872015) (lf 9371864822732938641460) (lf 105015105872015) (lf 105015105872015)) (node (lf 119311441748119) (lf 17181728956) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153061709118619886) (lf 990888685379911706) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 1253401) (lf 1035941170838618140) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957843482) (lf 918836584605384762) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 108203214782563847118798886) (lf 87970325725196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3457327) (lf 127554087092256) (lf 3457327) (lf 3457327))) (node (node (lf 855771900802187406) (lf 9371783745845017919518) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 55530505183301) (lf 1144040757645852762) (lf 55530505183301) (lf 55530505183301)) (node (lf 16980484269) (lf 1153022669206519822) (lf 16980484269) (lf 16980484269)) (node (lf 3391851) (lf 990899682509619256) (lf 3391851) (lf 3391851)))) (node (node (node (lf 204807) (lf 11678048302) (lf 204807) (lf 204807)) (node (lf 11745452171) (lf 116559910174766) (lf 11745452171) (lf 11745452171)) (node (lf 44535523106831) (lf 1022435873407041568) (lf 44535523106831) (lf 44535523106831)) (node (lf 974935) (lf 14496235540) (lf 974935) (lf 974935))) (node (node (lf 7600842271574581174406) (lf 1144040757645852677) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97318524526737) (lf 9372080995515052818484) (lf 97318524526737) (lf 97318524526737)) (node (lf 14564384921) (lf 127558583386192) (lf 14564384921) (lf 14564384921)) (node (lf 3383707) (lf 120956614475802) (lf 3383707) (lf 3383707))) (node (node (lf 14564139161) (lf 1144052852273938460) (lf 14564139161) (lf 14564139161)) (node (lf 9224218816401005428890) (lf 9371909862027747311674) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7047258185) (lf 103363488907276) (lf 7047258185) (lf 7047258185)) (node (lf 3547567) (lf 6789194543922755797030) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 9371900839435329765406) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 1022405085873045518) (lf 1630279) (lf 1630279)) (node (lf 17114718415) (lf 14765113358) (lf 17114718415) (lf 17114718415)) (node (lf 3539321) (lf 120959031279678) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1646737) (lf 1026919680013271092) (lf 1646737) (lf 1646737)) (node (lf 103915460059277) (lf 9371864819434403758126) (lf 103915460059277) (lf 103915460059277)) (node (lf 1728595) (lf 140752723410980) (lf 1728595) (lf 1728595)) (node (lf 1693417238545760312) (lf 91269531746326) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 10805715085) (lf 11677319196) (lf 10805715085) (lf 10805715085)) (node (lf 12148170899) (lf 138552156323916) (lf 12148170899) (lf 12148170899)) (node (lf 17248788641) (lf 738667307118788620) (lf 17248788641) (lf 17248788641)) (node (lf 3277077) (lf 7010591498306157215776) (lf 3277077) (lf 3277077))) (node (node (lf 18143888236565) (lf 7600842271570151194654) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341871) (lf 1144026463994593356) (lf 8523341871) (lf 8523341871)) (node (lf 811083) (lf 1153040261258608652) (lf 811083) (lf 811083)) (node (lf 3391829) (lf 101166881374256) (lf 3391829) (lf 3391829))) (node (node (lf 8412490009117514285188) (lf 9371729710346070769708) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 5436416071) (lf 124806381305876) (lf 5436416071) (lf 5436416071)) (node (lf 974965) (lf 103364427989012) (lf 974965) (lf 974965)) (node (lf 3539327) (lf 1153029269497610302) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335429) (lf 783713205641134110) (lf 1802320) (lf 1335429)) (node (lf 3288670245) (lf 7896125292435443646508) (lf 3288670245) (lf 3288670245)) (node (lf 6107521091) (lf 124804636737558) (lf 6107521091) (lf 6107521091)) (node (lf 2023603) (lf 103365904564244) (lf 2023603) (lf 2023603))) (node (node (lf 13624369291) (lf 17046683655) (lf 13624369291) (lf 13624369291)) (node (lf 91277957943850287122169894) (lf 117659824472116) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510599237829) (lf 1022435875017654328) (lf 121510599237829) (lf 121510599237829)) (node (lf 9445872513900345000124) (lf 846764701210902554) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 83418980840614172431630340) (lf 963872580610506780) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 466997) (lf 15301640282) (lf 466997) (lf 466997)) (node (lf 130307766132901) (lf 7969687071156861091852) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227941) (lf 7969876233336327274528) (lf 3227941) (lf 3227941))) (node (node (lf 88521357615255) (lf 10603937822) (lf 88521357615255) (lf 88521357615255)) (node (lf 175926021586976) (lf 1135023662652145748) (lf 175926021586976) (lf 175926021586976)) (node (lf 7315693613) (lf 1153011674090078222) (lf 7315693613) (lf 7315693613)) (node (lf 3514795) (lf 855787295641944120) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1155205) (lf 918828887084204039) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 1144008871808548908) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 124809334964250) (lf 121509793849485) (lf 121509793849485)) (node (lf 7852564533) (lf 17181409300) (lf 7852564533) (lf 7852564533))) (node (node (lf 1171471) (lf 1144027563506122759) (lf 1171471) (lf 1171471)) (node (lf 7010555477762724118670) (lf 8412643138097551884340) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 135804116066455) (lf 140752723623998) (lf 135804116066455) (lf 135804116066455)) (node (lf 1148555360443678910) (lf 990893083426488346) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 5972893719) (lf 1135023662652096540) (lf 5972893719) (lf 5972893719)) (node (lf 105016045559979) (lf 7822347331036307374138) (lf 105016045559979) (lf 105016045559979)) (node (lf 135805324288167) (lf 846767998806310924) (lf 135805324288167) (lf 135805324288167)) (node (lf 3424565) (lf 8560081973902582349860) (lf 3424565) (lf 3424565))) (node (node (lf 18144022470673) (lf 8486421095098641645598) (lf 18144022470673) (lf 18144022470673)) (node (lf 97926681115941660810297348) (lf 1022405085738827788) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927759) (lf 12617629710) (lf 7449927759) (lf 7449927759)) (node (lf 3482023) (lf 108863999754296) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79791760605869320014184452) (lf 954858787440328750) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 24741897609229) (lf 126455514972206) (lf 24741897609229) (lf 24741897609229)) (node (lf 131405532684431) (lf 16845635616) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114783975) (lf 2097172) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214731791) (lf 927828389891653660) (lf 2214731791) (lf 2214731791)) (node (lf 11879686313) (lf 117660227125306) (lf 11879686313) (lf 11879686313)) (node (lf 1558312547387064394) (lf 1044959922616074328) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3260681) (lf 140752253567002) (lf 3260681) (lf 3260681))) (node (node (lf 50029859676187) (lf 6862963501421172195358) (lf 50029859676187) (lf 50029859676187)) (node (lf 139100906021037) (lf 9371972912422530613306) (lf 139100906021037) (lf 139100906021037)) (node (lf 15638257865) (lf 1044938477039058956) (lf 15638257865) (lf 15638257865)) (node (lf 3375437) (lf 846777896155938854) (lf 3375437) (lf 3375437))) (node (node (lf 55528894275619) (lf 1026907583170691102) (lf 55528894275619) (lf 55528894275619)) (node (lf 127007486189767) (lf 1022418280012775438) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040927409) (lf 1153049057485979662) (lf 16040927409) (lf 16040927409)) (node (lf 3391869) (lf 13154877508) (lf 3391869) (lf 3391869)))) (node (node (node (lf 7379454317793767374980) (lf 1144013270325116980) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812916909) (lf 9298086850338686091310) (lf 130304812916909) (lf 130304812916909)) (node (lf 6107586627) (lf 1022425978204897318) (lf 6107586627) (lf 6107586627)) (node (lf 1007675) (lf 101165136543766) (lf 1007675) (lf 1007675))) (node (node (lf 1204243) (lf 954862082686615580) (lf 1204243) (lf 1204243)) (node (lf 31339638464533) (lf 13825163342) (lf 31339638464533) (lf 31339638464533)) (node (lf 140752254075040) (lf 855760899175251980) (lf 140752254075040) (lf 140752254075040)) (node (lf 3211543) (lf 101165807632416) (lf 3211543) (lf 3211543))) (node (node (lf 1279039888305635348) (lf 8486285987109820284958) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823216607263) (lf 7896161339924160348238) (lf 69823216607263) (lf 69823216607263)) (node (lf 1958125) (lf 78070694445070) (lf 1958125) (lf 1958125)) (node (lf 3539285) (lf 972880885416919088) (lf 3539285) (lf 3539285))) (node (node (lf 1368103) (lf 810742496966901804) (lf 1368103) (lf 1368103)) (node (lf 5973286981) (lf 124807723646996) (lf 5973286981) (lf 5973286981)) (node (lf 1007735) (lf 10334978068) (lf 1007735) (lf 1007735)) (node (lf 98965106622492) (lf 14765506622) (lf 98965106622492) (lf 98965106622492)))))) (node (node (node (node (node (lf 90119) (lf 112159112134684) (lf 13153992772) (lf 90119)) (node (lf 127005338427555) (lf 116559775957036) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490512069) (lf 14764761108) (lf 13490512069) (lf 13490512069)) (node (lf 811059) (lf 855771894291628052) (lf 811059) (lf 811059))) (node (node (lf 1812062219) (lf 13825531982) (lf 1812062219) (lf 1812062219)) (node (lf 6936768500368374268044) (lf 1026916379263713326) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134467) (lf 1022418282294476848) (lf 14430134467) (lf 14430134467)) (node (lf 1711436586065756268) (lf 104463671476246) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10403111059) (lf 13690830876) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447603) (lf 117661971955796) (lf 103916265447603) (lf 103916265447603)) (node (lf 843875) (lf 9395404812) (lf 843875) (lf 843875)) (node (lf 3473693) (lf 120958896832544) (lf 3473693) (lf 3473693))) (node (node (lf 18144022454295) (lf 7527082316872943042590) (lf 18144022454295) (lf 18144022454295)) (node (lf 105015844126878) (lf 8412679181188222074958) (lf 105015844126878) (lf 105015844126878)) (node (lf 2056431) (lf 82472901722126) (lf 2056431) (lf 2056431)) (node (lf 3178841) (lf 990896383437815856) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1204363) (lf 918821194462494750) (lf 2097372) (lf 1204363)) (node (lf 7046897705) (lf 7896134299634698403884) (lf 7046897705) (lf 7046897705)) (node (lf 13893198019) (lf 1044959918186889238) (lf 13893198019) (lf 13893198019)) (node (lf 1728691) (lf 101160438923284) (lf 1728691) (lf 1728691))) (node (node (lf 42334217805837) (lf 1026922978548154426) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015240155303) (lf 7600896326860307644468) (lf 105015240155303) (lf 105015240155303)) (node (lf 1098997070630109380) (lf 124807321976894) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 14093884496544902529086) (lf 990879889286758426) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118208171548823) (lf 963882476215304220) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416614552) (lf 138553766936676) (lf 12416614552) (lf 12416614552)) (node (lf 9003074085041039229092) (lf 6493974566855176880140) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3260711) (lf 972865486348484640) (lf 3260711) (lf 3260711))) (node (node (lf 105014166282383) (lf 7527109338470707314718) (lf 105014166282383) (lf 105014166282383)) (node (lf 13624713411) (lf 1026938369496268886) (lf 13624713411) (lf 13624713411)) (node (lf 2072813) (lf 7305703364793423233038) (lf 2072813) (lf 2072813)) (node (lf 3506533) (lf 12617973816) (lf 3506533) (lf 3506533)))) (node (node (node (lf 188423) (lf 1026915281966759980) (lf 188423) (lf 188423)) (node (lf 3959775243) (lf 7822230230848925761582) (lf 3959775243) (lf 3959775243)) (node (lf 1062970472097464516) (lf 140752723329050) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16443547861) (lf 1044939574134423572) (lf 16443547861) (lf 16443547861))) (node (node (lf 113810124972175) (lf 1144030862041055237) (lf 113810124972175) (lf 113810124972175)) (node (lf 8781505959233624260750) (lf 9298113875234985246772) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108003719927611542) (lf 1022435875957178438) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162371) (lf 12617728026) (lf 3162371) (lf 3162371))) (node (node (lf 5972959257) (lf 125351037190172) (lf 5972959257) (lf 5972959257)) (node (lf 105015911276715) (lf 9371873833230728282170) (lf 105015911276715) (lf 105015911276715)) (node (lf 9076870068535266394278) (lf 846777894411108364) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473723) (lf 101166076067876) (lf 3473723) (lf 3473723))) (node (node (lf 10805829777) (lf 927828390697353246) (lf 10805829777) (lf 10805829777)) (node (lf 125907840344261) (lf 138003474382860) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958119) (lf 1153029266276384782) (lf 1958119) (lf 1958119)) (node (lf 3539315) (lf 990910677626060856) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1646727) (lf 1144009971790233646) (lf 1646727) (lf 1646727)) (node (lf 11068532857727317475340) (lf 7896044228741662457902) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1071970524325265550) (lf 124807187562532) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 7986683961) (lf 990879889018322966) (lf 7986683961) (lf 7986683961))) (node (node (lf 5435957261) (lf 11543085084) (lf 5435957261) (lf 5435957261)) (node (lf 3557187619) (lf 139650460008506) (lf 3557187619) (lf 3557187619)) (node (lf 14832804045) (lf 2097379) (lf 14832804045) (lf 14832804045)) (node (lf 3260685) (lf 990883188224344096) (lf 3260685) (lf 3260685))) (node (node (lf 102815008776339) (lf 8486276979910565527582) (lf 102815008776339) (lf 102815008776339)) (node (lf 138551150198956) (lf 7896161338824648720460) (lf 138551150198956) (lf 138551150198956)) (node (lf 909421) (lf 104463000387596) (lf 909421) (lf 909421)) (node (lf 3457359) (lf 990896382766727206) (lf 3457359) (lf 3457359))) (node (node (lf 125905424130211) (lf 9371972897029367824414) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023109831) (lf 15234875406) (lf 127008023109831) (lf 127008023109831)) (node (lf 17248886961) (lf 82468740972564) (lf 17248886961) (lf 17248886961)) (node (lf 3539325) (lf 14497054808) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 155659) (lf 116553869918215) (lf 140752253911108) (lf 155659)) (node (lf 1035923583082487942) (lf 126455380754476) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638012101) (lf 127558583386132) (lf 15638012101) (lf 15638012101)) (node (lf 2056437) (lf 10737680404) (lf 2056437) (lf 2056437))) (node (node (lf 10403029131) (lf 15301910628) (lf 10403029131) (lf 10403029131)) (node (lf 8707709974640019669132) (lf 9371972905825460846638) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48933972369429) (lf 138003474677808) (lf 48933972369429) (lf 48933972369429)) (node (lf 1711436586065756268) (lf 10066984982) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14161240211) (lf 737308) (lf 14161240211) (lf 14161240211)) (node (lf 846777897163571364) (lf 138552693194836) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1859747) (lf 675616915288408076) (lf 1859747) (lf 1859747)) (node (lf 3178785) (lf 855771895499833376) (lf 3178785) (lf 3178785))) (node (node (lf 34636831121431) (lf 9297969747952281223198) (lf 34636831121431) (lf 34636831121431)) (node (lf 139650795946142) (lf 1144027563506221134) (lf 139650795946142) (lf 139650795946142)) (node (lf 1859755) (lf 6493974567954688507918) (lf 1859755) (lf 1859755)) (node (lf 3359067) (lf 1153029268558086192) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597587) (lf 86870479028254) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 954857685043019820) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 1022408385213284378) (lf 42336231399437) (lf 42336231399437)) (node (lf 958565) (lf 140749836845076) (lf 958565) (lf 958565))) (node (node (lf 81000834017453136398098436) (lf 954875280114745420) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131403519221903) (lf 7896125296833490157620) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104419557713788998) (lf 1859772) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141304358953151) (lf 990883187821690906) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 963853893275631750) (lf 963883575726948380) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1531963) (lf 139654889193596) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 720652911562194956) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 118757993938976) (lf 3457325) (lf 3457325))) (node (node (lf 105014031999119) (lf 837756398149779486) (lf 105014031999119) (lf 105014031999119)) (node (lf 8338874188302428700867) (lf 9298194958719975735382) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906676941) (lf 846777894545326094) (lf 15906676941) (lf 15906676941)) (node (lf 3457383) (lf 104465953177656) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1237127) (lf 810743599364210734) (lf 1237127) (lf 1237127)) (node (lf 11611234443) (lf 102266258800686) (lf 11611234443) (lf 11611234443)) (node (lf 8707854107422429315212) (lf 1022418281220735008) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 13288128532) (lf 2023543) (lf 2023543))) (node (node (lf 6420178585566483398790) (lf 1026938369496236039) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3288719377) (lf 1026919677798596660) (lf 3288719377) (lf 3288719377)) (node (lf 14564384981) (lf 124809065988176) (lf 14564384981) (lf 14564384981)) (node (lf 3449251) (lf 1153025968546758682) (lf 3449251) (lf 3449251))) (node (node (lf 14563877015) (lf 1144039658134208540) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029098) (lf 9371900854828492554298) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274597) (lf 101164465455116) (lf 7047274597) (lf 7047274597)) (node (lf 3375425) (lf 120958896865316) (lf 3375425) (lf 3375425))) (node (node (lf 3422855203) (lf 7896161313535881281566) (lf 3422855203) (lf 3422855203)) (node (lf 8412670170696942895236) (lf 124804099375118) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114718439) (lf 1153030365788028942) (lf 17114718439) (lf 17114718439)) (node (lf 3424633) (lf 140752253812792) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1646725) (lf 954862085975212084) (lf 1646725) (lf 1646725)) (node (lf 97318390292621) (lf 7600977388355065577518) (lf 97318390292621) (lf 97318390292621)) (node (lf 1513254010252525584) (lf 124809335046180) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1693418338862694456) (lf 90170020102166) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 9731956877) (lf 94564040146972) (lf 9731956877) (lf 9731956877)) (node (lf 11289668610479358230546) (lf 13690945612) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 138553297895628) (lf 639588118269378572) (lf 138553297895628) (lf 138553297895628)) (node (lf 3326223) (lf 96767761055776) (lf 3326223) (lf 3326223))) (node (node (lf 102265185853586) (lf 95668115193886) (lf 102265185853586) (lf 102265185853586)) (node (lf 4228341791) (lf 9298122895628379537484) (lf 4228341791) (lf 4228341791)) (node (lf 909411) (lf 9395896332) (lf 909411) (lf 909411)) (node (lf 3260753) (lf 17181229094) (lf 3260753) (lf 3260753))) (node (node (lf 99517413531813) (lf 7895990184446622285868) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489772093574) (lf 124805307432980) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 140753462198448) (lf 1044917583901540372) (lf 140753462198448) (lf 140753462198448)) (node (lf 3441023) (lf 2097340) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139646903238684) (lf 17181491270) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 837764094731173932) (lf 3288670247) (lf 3288670247)) (node (lf 5302231115) (lf 1022408384944848918) (lf 5302231115) (lf 5302231115)) (node (lf 2056439) (lf 120957285203988) (lf 2056439) (lf 2056439))) (node (node (lf 11476787339) (lf 16912539772) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 102266661453876) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308434414017740820) (lf 1022421581366280248) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 139104127525053) (lf 127553416003606) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 46732801187861) (lf 17046683676) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675319574692) (lf 126458199326806) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 107598678076773038304280644) (lf 6789095450437302304780) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326241) (lf 8560145022098342395936) (lf 3326241) (lf 3326241))) (node (node (lf 34636696870927) (lf 113260301500446) (lf 34636696870927) (lf 34636696870927)) (node (lf 3825606689) (lf 963886874530332756) (lf 3825606689) (lf 3825606689)) (node (lf 9224444023323630321834) (lf 87970459942926) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3490139) (lf 14765391920) (lf 3490139) (lf 3490139)))) (node (node (node (lf 172037) (lf 810742499852582956) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 9371909854331165917228) (lf 12416589993) (lf 12416589993)) (node (lf 12249124496039062568972) (lf 1022425977399590938) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8389566549) (lf 14765490196) (lf 8389566549) (lf 8389566549))) (node (node (lf 918813498284261508) (lf 1144026464464650316) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 131404458746023) (lf 7822347327737772490804) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311441649815) (lf 138003474792510) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445881521099734106302) (lf 846777895350632474) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1677910037) (lf 1135020364117164060) (lf 1677910037) (lf 1677910037)) (node (lf 11585104749883086422042) (lf 8412634134196832010298) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 108203214755541699262988326) (lf 8560009903114404757516) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3309873) (lf 17181179936) (lf 3309873) (lf 3309873))) (node (node (lf 855771900802154638) (lf 7600977379558972555294) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 55531042054213) (lf 1144052852273938522) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906480301) (lf 103363623125006) (lf 15906480301) (lf 15906480301)) (node (lf 3457387) (lf 107764488110136) (lf 3457387) (lf 3457387)))) (node (node (node (lf 598023) (lf 837765197128482862) (lf 598023) (lf 598023)) (node (lf 12550758563) (lf 117659421818926) (lf 12550758563) (lf 12550758563)) (node (lf 12322920481182758551622) (lf 124809335013408) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523800679) (lf 140751984590868) (lf 8523800679) (lf 8523800679))) (node (node (lf 7600842271574514024582) (lf 1144040757645852679) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11879702701) (lf 112162668904506) (lf 11879702701) (lf 11879702701)) (node (lf 14564368585) (lf 17181728848) (lf 14564368585) (lf 14564368585)) (node (lf 3178761) (lf 118757591285786) (lf 3178761) (lf 3178761))) (node (node (lf 972878685320454294) (lf 6420241643651337650206) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 9224227823600260169882) (lf 1026922976333479994) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258153) (lf 972880883000999948) (lf 7047258153) (lf 7047258153)) (node (lf 3260741) (lf 990888686185218086) (lf 3260741) (lf 3260741))) (node (node (lf 12013854883) (lf 963857187716382750) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 1022407284896333838) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114718383) (lf 140752253468686) (lf 17114718383) (lf 17114718383)) (node (lf 3187075) (lf 12752224318) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1384601) (lf 1026919677798285319) (lf 1384601) (lf 1384601)) (node (lf 103915728511141) (lf 7822347324439237607470) (lf 103915728511141) (lf 103915728511141)) (node (lf 5839167571) (lf 1022413883576811558) (lf 5839167571) (lf 5839167571)) (node (lf 1024123) (lf 96767089967126) (lf 1024123) (lf 1024123))) (node (node (lf 11879456909) (lf 927837185984806940) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 139651667968076) (lf 12550824099) (lf 12550824099)) (node (lf 17248755873) (lf 792710503452540940) (lf 17248755873) (lf 17248755873)) (node (lf 3293461) (lf 828750297735561248) (lf 3293461) (lf 3293461))) (node (node (lf 18143888236557) (lf 7822203200455068467230) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523341855) (lf 9371972922318135263308) (lf 8523341855) (lf 8523341855)) (node (lf 811051) (lf 14765096972) (lf 811051) (lf 811051)) (node (lf 3424597) (lf 8560118009296671146032) (lf 3424597) (lf 3424597))) (node (node (lf 8412526037914533249156) (lf 7527082324569524437036) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286983) (lf 124806918242324) (lf 5973286983) (lf 5973286983)) (node (lf 958563) (lf 855768595756695572) (lf 958563) (lf 958563)) (node (lf 94560953008135) (lf 990910678028714046) (lf 94560953008135) (lf 94560953008135))))) (node (node (node (node (lf 1597573) (lf 10603446277) (lf 15570108496) (lf 1597573)) (node (lf 3825541157) (lf 918828888023990316) (lf 3825541157) (lf 3825541157)) (node (lf 6107521035) (lf 1022435872735952918) (lf 6107521035) (lf 6107521035)) (node (lf 2056403) (lf 120958090608660) (lf 2056403) (lf 2056403))) (node (node (lf 7453250302387237781643) (lf 17046757502) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 91277957943850287122169870) (lf 12080332852) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 134704738771141) (lf 124809335210040) (lf 134704738771141) (lf 134704738771141)) (node (lf 9445872513899808129212) (lf 7010483408616565243930) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 83418980840616371656237060) (lf 102260621656092) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 466985) (lf 15435874394) (lf 466985) (lf 466985)) (node (lf 134705812644037) (lf 990876589812301836) (lf 134705812644037) (lf 134705812644037)) (node (lf 3309861) (lf 990899680899006496) (lf 3309861) (lf 3309861))) (node (node (lf 88521357615247) (lf 125354929586206) (lf 88521357615247) (lf 88521357615247)) (node (lf 175925618933792) (lf 1144030862041104468) (lf 175925618933792) (lf 175925618933792)) (node (lf 8389501005) (lf 6789149494732342476814) (lf 8389501005) (lf 8389501005)) (node (lf 3375461) (lf 882808893406216248) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1351813) (lf 927836090164428844) (lf 1351813) (lf 1351813)) (node (lf 3154485291) (lf 9371981911925203976236) (lf 3154485291) (lf 3154485291)) (node (lf 130306960629957) (lf 138003474497562) (lf 130306960629957) (lf 130306960629957)) (node (lf 7852433461) (lf 104458973855764) (lf 7852433461) (lf 7852433461))) (node (node (lf 43433863553039) (lf 963886877416013908) (lf 43433863553039) (lf 43433863553039)) (node (lf 8781505959783715651750) (lf 8486430114392524308532) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108004270019068102) (lf 15235317828) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17249067261) (lf 101165404979226) (lf 17249067261) (lf 17249067261))) (node (node (lf 2214797333) (lf 1144030862041055260) (lf 2214797333) (lf 2214797333)) (node (lf 105016045559963) (lf 7896134307331279798330) (lf 105016045559963) (lf 105016045559963)) (node (lf 128108608413863) (lf 990883186882166796) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522869) (lf 1153018272636338212) (lf 3522869) (lf 3522869))) (node (node (lf 2214846493) (lf 9298077834343338311710) (lf 2214846493) (lf 2214846493)) (node (lf 112713432342723) (lf 1022418279878557708) (lf 112713432342723) (lf 112713432342723)) (node (lf 7449927727) (lf 990896381156114446) (lf 7449927727) (lf 7449927727)) (node (lf 3359091) (lf 1153030368606601272) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1106053) (lf 963865986695086126) (lf 1106053) (lf 1106053)) (node (lf 26941055082509) (lf 138550143057966) (lf 26941055082509) (lf 26941055082509)) (node (lf 130855776895174) (lf 1044959918857977888) (lf 130855776895174) (lf 130855776895174)) (node (lf 17114783959) (lf 990876590483390486) (lf 17114783959) (lf 17114783959))) (node (node (lf 3288473615) (lf 963857187447488540) (lf 3288473615) (lf 3288473615)) (node (lf 11879686289) (lf 12482986042) (lf 11879686289) (lf 11879686289)) (node (lf 1558312547387064346) (lf 140752723837016) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3293449) (lf 17181130778) (lf 3293449) (lf 3293449))) (node (node (lf 50031738724379) (lf 7600833264370896437278) (lf 50031738724379) (lf 50031738724379)) (node (lf 139100905971885) (lf 9372080998813587701818) (lf 139100905971885) (lf 139100905971885)) (node (lf 15638257833) (lf 140750105968652) (lf 15638257833) (lf 15638257833)) (node (lf 3440973) (lf 8560118003799113007142) (lf 3440973) (lf 3440973))) (node (node (lf 55528894308389) (lf 1035914782559649822) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023060679) (lf 1022425976594284558) (lf 127008023060679) (lf 127008023060679)) (node (lf 17248936113) (lf 720658405899026452) (lf 17248936113) (lf 17248936113)) (node (lf 3416479) (lf 140750643232836) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1138699) (lf 1144013269854748679) (lf 1138699) (lf 1138699)) (node (lf 130304007577741) (lf 9371873826633658515502) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107586579) (lf 124805710479398) (lf 6107586579) (lf 6107586579)) (node (lf 2072827) (lf 1153022669743390742) (lf 2072827) (lf 2072827))) (node (node (lf 1543675923) (lf 98962086723612) (lf 1543675923) (lf 1543675923)) (node (lf 11363716797751741530148) (lf 125358150811726) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 17181671584) (lf 882782497342128140) (lf 17181671584) (lf 17181671584)) (node (lf 3227927) (lf 1153022670414479392) (lf 3227927) (lf 3227927))) (node (node (lf 1279039888305635340) (lf 9297942726354516951070) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105015911243935) (lf 954876376740692046) (lf 105015911243935) (lf 105015911243935)) (node (lf 1941731) (lf 120955808677902) (lf 1941731) (lf 1941731)) (node (lf 3359063) (lf 120958896963632) (lf 3359063) (lf 3359063))) (node (node (lf 10846892702916925472774) (lf 9371756731943835041836) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 7047028805) (lf 138001863180308) (lf 7047028805) (lf 7047028805)) (node (lf 974947) (lf 1044919782924828692) (lf 974947) (lf 974947)) (node (lf 1089564) (lf 140752253861950) (lf 1089564) (lf 1089564)))))) (node (node (node (node (node (lf 155655) (lf 112155286536199) (lf 1044942872669454404) (lf 155655)) (node (lf 783718705347707014) (lf 117659287601196) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270279) (lf 15235514388) (lf 14564270279) (lf 14564270279)) (node (lf 679987) (lf 87966299193364) (lf 679987) (lf 679987))) (node (node (lf 5033287691) (lf 14228168788) (lf 5033287691) (lf 5033287691)) (node (lf 8707709976289488486564) (lf 1035923578652672046) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134419) (lf 124807187660848) (lf 14430134419) (lf 14430134419)) (node (lf 1711436586065756268) (lf 1153025968278323222) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12013723795) (lf 13825064988) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447589) (lf 14227816532) (lf 103916265447589) (lf 103916265447589)) (node (lf 1876195) (lf 1044912086343385100) (lf 1876195) (lf 1876195)) (node (lf 3490077) (lf 12617777184) (lf 3490077) (lf 3490077))) (node (node (lf 18144022454287) (lf 7600869293167915466782) (lf 18144022454287) (lf 18144022454287)) (node (lf 139650796044462) (lf 9298122896727891165262) (lf 139650796044462) (lf 139650796044462)) (node (lf 1958091) (lf 1153003977508569102) (lf 1958091) (lf 1958091)) (node (lf 3227993) (lf 104465416306736) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1335435) (lf 954849988058529797) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 927836087278747692) (lf 11342766245) (lf 11342766245)) (node (lf 13893197963) (lf 1022405086678351898) (lf 13893197963) (lf 13893197963)) (node (lf 9224480056518695862450) (lf 972878680487821332) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 80999653353768227677749252) (lf 1135009369605242938) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318524477583) (lf 7896044232040197341236) (lf 97318524477583) (lf 97318524477583)) (node (lf 1098999269653364932) (lf 15235252304) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1720444884832141374) (lf 87971265249306) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 118208171532435) (lf 112156226453532) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716906541208) (lf 139653278580836) (lf 101716906541208) (lf 101716906541208)) (node (lf 8707908163813707907236) (lf 6789122472035066576908) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3309863) (lf 120957017128992) (lf 3309863) (lf 3309863))) (node (node (lf 87421577519247) (lf 7600896314765679738910) (lf 87421577519247) (lf 87421577519247)) (node (lf 13624729795) (lf 1135024762163773526) (lf 13624729795) (lf 13624729795)) (node (lf 1941709) (lf 792711605111881742) (lf 1941709) (lf 1941709)) (node (lf 3359079) (lf 140750106329144) (lf 3359079) (lf 3359079)))) (node (node (node (lf 319495) (lf 1035922481221517356) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 7896017207143898185774) (lf 11745468587) (lf 11745468587)) (node (lf 990904631520952460) (lf 1022407286104293408) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16443547829) (lf 140750239547412) (lf 16443547829) (lf 16443547829))) (node (node (lf 113811198713999) (lf 1144030862511161428) (lf 113811198713999) (lf 113811198713999)) (node (lf 1450033) (lf 9371900851529957670964) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 124809335324742) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 855768596964950042) (lf 3195139) (lf 3195139))) (node (node (lf 5973155865) (lf 126450683035676) (lf 5973155865) (lf 5973155865)) (node (lf 105015911276699) (lf 7896161328929044070458) (lf 105015911276699) (lf 105015911276699)) (node (lf 8781695141208057757862) (lf 828739302619283468) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506491) (lf 8560118002699601379364) (lf 3506491) (lf 3506491))) (node (node (lf 88521290481808) (lf 8412643126002923978782) (lf 88521290481808) (lf 88521290481808)) (node (lf 125908377247941) (lf 15234859020) (lf 125908377247941) (lf 125908377247941)) (node (lf 2089199) (lf 7969885230639977381902) (lf 2089199) (lf 2089199)) (node (lf 3252619) (lf 118759604551736) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1187973) (lf 12080685108) (lf 1187973) (lf 1187973)) (node (lf 11068532859376786243596) (lf 837765194242801710) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1513254010252525640) (lf 1022421580024102948) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 7047159865) (lf 87970996813846) (lf 7047159865) (lf 7047159865))) (node (node (lf 3288604689) (lf 927836086473162780) (lf 3288604689) (lf 3288604689)) (node (lf 3557187603) (lf 113263388508236) (lf 3557187603) (lf 3557187603)) (node (lf 16980353237) (lf 140753059471464) (lf 16980353237) (lf 16980353237)) (node (lf 3293453) (lf 846773497706709024) (lf 3293453) (lf 3293453))) (node (node (lf 102815008776331) (lf 9297933719155262193694) (lf 102815008776331) (lf 102815008776331)) (node (lf 138551150149804) (lf 954875277229064268) (lf 138551150149804) (lf 138551150149804)) (node (lf 893027) (lf 8560145011103226118156) (lf 893027) (lf 893027)) (node (lf 3490127) (lf 1153025969352065062) (lf 3490127) (lf 3490127))) (node (node (lf 99517413499043) (lf 9298194927933650157598) (lf 99517413499043) (lf 99517413499043)) (node (lf 7896134315035445444742) (lf 140752723230734) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140753462198504) (lf 972859988789870612) (lf 140753462198504) (lf 140753462198504)) (node (lf 3359103) (lf 140751985410136) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 286731) (lf 117656670355484) (lf 17181474884) (lf 286731)) (node (lf 1035923583015338118) (lf 138550008840236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143177) (lf 17181728788) (lf 15638143177) (lf 15638143177)) (node (lf 2007267) (lf 1044923081459761172) (lf 2007267) (lf 2007267))) (node (node (lf 11476770955) (lf 16912449541) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488437388) (lf 9298194936729743179822) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972254741) (lf 15235153968) (lf 48933972254741) (lf 48933972254741)) (node (lf 208915598835820) (lf 118757322850326) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 945853788618670227) (lf 15301640220) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 9002857885867424759972) (lf 139652204838996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1876069) (lf 82472767504396) (lf 1876069) (lf 1876069)) (node (lf 3211553) (lf 7969849211738563002400) (lf 3211553) (lf 3211553))) (node (node (lf 34636831121423) (lf 9371756724247253647390) (lf 34636831121423) (lf 34636831121423)) (node (lf 4228325425) (lf 9371972923417646891086) (lf 4228325425) (lf 4228325425)) (node (lf 2056395) (lf 7305631307199385174030) (lf 2056395) (lf 2056395)) (node (lf 3391835) (lf 108863462883376) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1597603) (lf 1134993975837704197) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 9371900847131911159852) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 1022418280818081818) (lf 44535388872717) (lf 44535388872717)) (node (lf 958549) (lf 104466221613076) (lf 958549) (lf 958549))) (node (node (lf 112711552835723) (lf 963882479369502796) (lf 112711552835723) (lf 112711552835723)) (node (lf 96218744414351) (lf 918833286070501428) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104419557713788950) (lf 2056380) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141304358887615) (lf 846773497304055834) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 963857191877664902) (lf 113255738097692) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 11585104751532957909034) (lf 7600977394952135344186) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 57731273252903) (lf 7969714092754625363980) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522861) (lf 14765260832) (lf 3522861) (lf 3522861))) (node (node (lf 720663361889681550) (lf 8412553054010376405022) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1613893) (lf 1135032458745249882) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 7305739393590442262542) (lf 15906676909) (lf 15906676909)) (node (lf 3506535) (lf 1153025970560024632) (lf 3506535) (lf 3506535)))) (node (node (node (lf 1368199) (lf 11678031918) (lf 1368199) (lf 1368199)) (node (lf 11745452195) (lf 112161863598126) (lf 11745452195) (lf 11745452195)) (node (lf 1062970472097415308) (lf 124807187529760) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1040503) (lf 655380) (lf 1040503) (lf 1040503))) (node (node (lf 7600770206283894702214) (lf 138546787336199) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11215841098488869093392) (lf 1144013269855060020) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441764553) (lf 15235514448) (lf 119311441764553) (lf 119311441764553)) (node (lf 3514795) (lf 990899680496353306) (lf 3514795) (lf 3514795))) (node (node (lf 12416458905) (lf 1135033558256893980) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150620029082) (lf 963872580879171642) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274569) (lf 1153022669072302092) (lf 7047274569) (lf 7047274569)) (node (lf 3408193) (lf 12617809956) (lf 3408193) (lf 3408193))) (node (node (lf 11208532131) (lf 8412670147600688250910) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172895966150788) (lf 1022399588314824718) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040911055) (lf 118756785979406) (lf 16040911055) (lf 16040911055)) (node (lf 3449251) (lf 17181376568) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1253521) (lf 954862082686615559) (lf 1253521) (lf 1253521)) (node (lf 103915460059301) (lf 918829987535618094) (lf 103915460059301) (lf 103915460059301)) (node (lf 1513254010252492816) (lf 15235055652) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 13872483031964266987576) (lf 6789149499130388987926) (lf 13872483031964266987576) (lf 13872483031964266987576))) (node (node (lf 10805715087) (lf 1135001672419213340) (lf 10805715087) (lf 10805715087)) (node (lf 12550840499) (lf 125358016593996) (lf 12550840499) (lf 12550840499)) (node (lf 17248788697) (lf 990869992742436876) (lf 17248788697) (lf 17248788697)) (node (lf 3195157) (lf 1153018272367902752) (lf 3195157) (lf 3195157))) (node (node (lf 102265185853578) (lf 6862972508620426952734) (lf 102265185853578) (lf 102265185853578)) (node (lf 8523341883) (lf 9371909871923351961676) (lf 8523341883) (lf 8523341883)) (node (lf 909387) (lf 140746884251660) (lf 909387) (lf 909387)) (node (lf 3342673) (lf 828759093828583472) (lf 3342673) (lf 3342673))) (node (node (lf 125906229502117) (lf 783720899202629676) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 124805575901204) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140753462165680) (lf 720660604922314772) (lf 140753462165680) (lf 140753462165680)) (node (lf 3473791) (lf 990899682912272446) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138821) (lf 139646432673799) (lf 14496235600) (lf 1138821)) (node (lf 3825541159) (lf 9371783753541599313964) (lf 3825541159) (lf 3825541159)) (node (lf 6107537483) (lf 1022418280549646358) (lf 6107537483) (lf 6107537483)) (node (lf 2023651) (lf 103365233393684) (lf 2023651) (lf 2023651))) (node (node (lf 13624270987) (lf 17046683653) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994319) (lf 113261777895476) (lf 34637904994319) (lf 34637904994319)) (node (lf 119311307530437) (lf 1022425979412856888) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445872513900345131228) (lf 17181098006) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 83417800140907063963435012) (lf 918836583665713180) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098981675520925860) (lf 138552827412566) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 107598678076773038304280612) (lf 846761401736445964) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178789) (lf 1153025968949411872) (lf 3178789) (lf 3178789))) (node (node (lf 34636696838159) (lf 116558836432926) (lf 34636696838159) (lf 34636696838159)) (node (lf 175926021652528) (lf 9298122900026426048596) (lf 175926021652528) (lf 175926021652528)) (node (lf 8389501029) (lf 1153009475066789902) (lf 8389501029) (lf 8389501029)) (node (lf 3539291) (lf 17181311024) (lf 3539291) (lf 3539291)))) (node (node (node (lf 303109) (lf 11543814188) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 1035922479141044268) (lf 15637815465) (lf 15637815465)) (node (lf 121509793849541) (lf 124804905173018) (lf 121509793849541) (lf 121509793849541)) (node (lf 8389566517) (lf 1540116) (lf 8389566517) (lf 8389566517))) (node (node (lf 918828891447050372) (lf 954876376337989637) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 131403384938639) (lf 7896134304032744914996) (lf 131403384938639) (lf 131403384938639)) (node (lf 135804250415255) (lf 16845881406) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153061709118619838) (lf 828746999200677914) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 2214797335) (lf 1026937269984591900) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 9298077849736501100602) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 108203214782563297027211302) (lf 1153009474932572172) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195187) (lf 990883188492779556) (lf 3195187) (lf 3195187))) (node (node (lf 855771350710796430) (lf 918821191442595870) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 55531042086981) (lf 9372081023002843512934) (lf 55531042086981) (lf 55531042086981)) (node (lf 1957999) (lf 972880883135217678) (lf 1957999) (lf 1957999)) (node (lf 3539307) (lf 8560172056890246201400) (lf 3539307) (lf 3539307)))) (node (node (node (lf 598033) (lf 918829990421299246) (lf 598033) (lf 598033)) (node (lf 12550758539) (lf 11677679662) (lf 12550758539) (lf 12550758539)) (node (lf 12322920480632667160590) (lf 138003474546720) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523800663) (lf 1802260) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187857) (lf 10603446300) (lf 1187857) (lf 1187857)) (node (lf 11879702697) (lf 113262180548666) (lf 11879702697) (lf 11879702697)) (node (lf 14564368537) (lf 124809335472216) (lf 14564368537) (lf 14564368537)) (node (lf 3211529) (lf 1153040262198132762) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 6641602572536254922782) (lf 1269787) (lf 1269787)) (node (lf 103916399665325) (lf 1135009369000984634) (lf 103916399665325) (lf 103916399665325)) (node (lf 15638257893) (lf 120958896668684) (lf 15638257893) (lf 15638257893)) (node (lf 3342661) (lf 8560081975002093977638) (lf 3342661) (lf 3342661))) (node (node (lf 8338730055520019054755) (lf 9298122870339612098590) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98530627489893313900199942) (lf 1022408384407977998) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040714415) (lf 127552879132686) (lf 16040714415) (lf 16040714415)) (node (lf 3219847) (lf 972885284268736580) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1646745) (lf 1135006071070359604) (lf 1646745) (lf 1646745)) (node (lf 97318390243469) (lf 7896134300734210031662) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107603027) (lf 1022418281623388198) (lf 6107603027) (lf 6107603027)) (node (lf 1040507) (lf 846777895082197014) (lf 1040507) (lf 1040507))) (node (node (lf 11879587985) (lf 1135002771930857500) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 116562057658446) (lf 12550824083) (lf 12550824083)) (node (lf 17181671640) (lf 828739301008375820) (lf 17181671640) (lf 17181671640)) (node (lf 3326229) (lf 7969822190140798730272) (lf 3326229) (lf 3326229))) (node (node (lf 15944730714125) (lf 7895990176750040891422) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705583) (lf 9371981929517390020684) (lf 69823216705583) (lf 69823216705583)) (node (lf 614443) (lf 140752253452300) (lf 614443) (lf 614443)) (node (lf 3473749) (lf 1153022671488221232) (lf 3473749) (lf 3473749))) (node (node (lf 8412526040113556504708) (lf 7600869300864496861228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7047028807) (lf 15235252244) (lf 7047028807) (lf 7047028807)) (node (lf 958547) (lf 972862187813158932) (lf 958547) (lf 958547)) (node (lf 95666437472284) (lf 118760007204926) (lf 95666437472284) (lf 95666437472284))))) (node (node (node (node (lf 1138823) (lf 10604290078) (lf 2097232) (lf 1138823)) (node (lf 7046766629) (lf 9298077842039919706156) (lf 7046766629) (lf 7046766629)) (node (lf 13893214411) (lf 124809334931478) (lf 13893214411) (lf 13893214411)) (node (lf 2056371) (lf 140749299908628) (lf 2056371) (lf 2056371))) (node (node (lf 1155085) (lf 927843783054671877) (lf 1155085) (lf 1155085)) (node (lf 91277957943850287122137102) (lf 138550545711156) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134705007206597) (lf 15235219512) (lf 134705007206597) (lf 134705007206597)) (node (lf 9335178535360133824700) (lf 7231844337501482516506) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1237015) (lf 1135009369000722460) (lf 1237015) (lf 1237015)) (node (lf 466969) (lf 16912449626) (lf 466969) (lf 466969)) (node (lf 134705812644005) (lf 84671790792716) (lf 134705812644005) (lf 134705812644005)) (node (lf 3162407) (lf 107762877497376) (lf 3162407) (lf 3162407))) (node (node (lf 105014166282395) (lf 126454441230366) (lf 105014166282395) (lf 105014166282395)) (node (lf 4765294659) (lf 9371972926716181774420) (lf 4765294659) (lf 4765294659)) (node (lf 8389500973) (lf 7305658328797149446158) (lf 8389500973) (lf 8389500973)) (node (lf 3391845) (lf 103366441697336) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1613957) (lf 954857687928700972) (lf 1613957) (lf 1613957)) (node (lf 3959791659) (lf 9372080991117006307372) (lf 3959791659) (lf 3959791659)) (node (lf 121509793800333) (lf 15234973722) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980549861) (lf 972881979022753812) (lf 16980549861) (lf 16980549861))) (node (node (lf 43433863667727) (lf 116557158760532) (lf 43433863667727) (lf 43433863667727)) (node (lf 8781442908838841073806) (lf 9371873829932193398836) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 972895731106496662) (lf 1044959921273897028) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17249067261) (lf 1153022670011826202) (lf 17249067261) (lf 17249067261))) (node (node (lf 3825410069) (lf 1026938369496236060) (lf 3825410069) (lf 3825410069)) (node (lf 103916399648939) (lf 927843783860142138) (lf 103916399648939) (lf 103916399648939)) (node (lf 131407143297191) (lf 846773496364531724) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359035) (lf 846777896021721124) (lf 3359035) (lf 3359035))) (node (node (lf 2214830097) (lf 9371864810638310735902) (lf 2214830097) (lf 2214830097)) (node (lf 117111747289283) (lf 124803965648908) (lf 117111747289283) (lf 117111747289283)) (node (lf 8523735119) (lf 104463134605326) (lf 8523735119) (lf 8523735119)) (node (lf 3391859) (lf 120958627741752) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1187975) (lf 95666437832750) (lf 1187975) (lf 1187975)) (node (lf 11068262641749675245580) (lf 139649654702126) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1071970524325265550) (lf 140752723378208) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577781975) (lf 84672461881366) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957263) (lf 1134993975837704220) (lf 5435957263) (lf 5435957263)) (node (lf 797232803100295312) (lf 125356808634426) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1558312547386998810) (lf 1859804) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3326217) (lf 990882088712699936) (lf 3326217) (lf 3326217))) (node (node (lf 50029859659795) (lf 7822194193255813709854) (lf 50029859659795) (lf 50029859659795)) (node (lf 103916332548268) (lf 7822347340931912024140) (lf 103916332548268) (lf 103916332548268)) (node (lf 15638241481) (lf 855760900383555596) (lf 15638241481) (lf 15638241481)) (node (lf 3457357) (lf 972880884745830438) (lf 3457357) (lf 3457357))) (node (node (lf 55528894341157) (lf 1134993975838195742) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 124804099866638) (lf 118211393151171) (lf 118211393151171)) (node (lf 17248919785) (lf 747680004065902612) (lf 17248919785) (lf 17248919785)) (node (lf 3441021) (lf 13289095238) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1006739467) (lf 12483338298) (lf 1006739467) (lf 1006739467)) (node (lf 103915460010125) (lf 9371900848231422787630) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430150867) (lf 124809335062566) (lf 14430150867) (lf 14430150867)) (node (lf 2089211) (lf 972880883672088598) (lf 2089211) (lf 2089211))) (node (node (lf 1812111379) (lf 1026919677798285340) (lf 1812111379) (lf 1812111379)) (node (lf 11363716797751741530132) (lf 126457662455886) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 17181638816) (lf 76971182817292) (lf 17181638816) (lf 17181638816)) (node (lf 3277079) (lf 855787294031331360) (lf 3277079) (lf 3277079))) (node (node (lf 1279038238836817932) (lf 9371729702649489375262) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 140200551866543) (lf 9298113889528636407886) (lf 140200551866543) (lf 140200551866543)) (node (lf 1941707) (lf 9529622542) (lf 1941707) (lf 1941707)) (node (lf 3424599) (lf 12617908272) (lf 3424599) (lf 3424599))) (node (node (lf 10847144904496058220550) (lf 102266124582956) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 5973352521) (lf 124807857881108) (lf 5973352521) (lf 5973352521)) (node (lf 974931) (lf 140747823333396) (lf 974931) (lf 974931)) (node (lf 229383) (lf 17181425726) (lf 229383) (lf 229383)))))))
set_option maxRecDepth 524288 in
private def p29032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144c7dc5173a0be1d323d1c7bb0f4545c633f868105520e2a8b7c5b90a611b663e386d900b545b63b781c10e961c528b5c46f228f451c02d514d80b645340f051698c66165c281831303b2145c34391678f421f3c3ef5165829601ea152c2a50411458e25a81b4a2c31e1437cc7d50df11efe3ee87bf0c111bbe3eb86eea2bf016c053915da2aa1b5a8adc0fd024541ee33f907aa13f053409446e1a13e1b828a8d15116ba0dcc5345151a2a22cb23e0c7cf0f8218223c3c7c70f0d1ba63ea86e8a2b30dbc57147818cb212b43c08530a2af1da48aac7d70dc1454e0a880f700f545461bb8a5ca29f1dc4249514d8e321b5a36dc05b0db61e228a5c05b08e2451e8a386d8a2931e1c8a3c7c70ed5451602582c4a2871bac38dc7c70e351e5681683968d57054c03d416f8cae11e426e87950f361d1c3f883330ae21aaa0b6c16f004a05b28a0c2d5227f172c160506da06618d483644e3866644e4271513d8b3e1a2a89dc2f705ea435a35ac67f0baa1ad289cc7490ea61e5a856c67d21591dfe3e7877e8ecf1e6c3b3506b8cf6057483551378ea61d223d6c7bb0f5944d6165829c8fcf1f9c39f86a58cee1a94300832ea267417c3ec50698cf60db40b09133066215dc834513386da40c2898c6810d32184c1a6512f8caa16e4351512d81e2033a895c2c7073544a61ea8530a19f41bc8675127846a0caa892c0a5076e10d2891c2cb0735448620f8444a23f103403d511d8a96179a380c7d50e01446e36d805aa207133488151198d020dfc35c51178a7a158a88ac5a70bcd444e36986a2a22305d4131510f8b9617b23dac7b50af144362e386b2a217172c15e50b18cba1aca3edc6750cae1a9a365c6cb0fb51b4e33c87e70fd61b4c36587d90f1e42c42b4868aa18719e420b859d218544261288594a20f032c2305105878e1112881c47f098144063098625094543fe340825106fe17541a6861b0d751e363f4878ca19f19e426f84dd0ade433a354c6770d5143f62df86a8a1f7171c35c50f98fb61f743a7506f8cea1f9c3f586d30d961f643c7906ea1ef16942ca503b86e640ea87ac481090600c2879c0c505bd130e11b82de8403080416244bf8986186425f50f18b921172877c5c90b2943b6213842500611a1633b8685216a43ae33b86550b721a9229bc5050a6d43a628485cf07ca197c2a450c5883e4312347c59d0c6a1a3a35ac37f0d69439e11682270a494396284850d04111ec636987b10af11a3634690e38af21f643f487b0a1c316a4847828705aa0822367c6cf0f29437e2ce867721b61a1486ec7d90da61e343f39052a1b710642df86770be617dc351905d09b543663ee878ea1af108c2108030a1ab1a8c82ed05d0f1d434e016816aa1a3189c1d5c09b0756043401847ab8f561fb2867c5ff0d454336285850d0061432e32b86a2a1931f843afc7bb0ebd431e27485b10d3943162da908aa1871fac365878f0fce1b4c3ec86850bee136a860c6770d4942fe283863f0b56149285ecf171c8e05e46b450bb819609441be82c0a173094416050b78a0e16bc84550b5a1521f9a3d5c7cf0f5542ce120829a8f031eb43dd8780a16319e426d85f70d1142be23a84ac8d4719dc35150ad89ce190434b50ab8f1a42a63f487d88e671eec39950a7809e081c2e883d68db71ee436d50a587460fa218bc03d044e073c0fa430d861a184c18b50a3809e08a41528206816700ec13c80b2a1431bbc84fc7d70e1d4276177834ca137172c05c80b30b4e02441298594a133186c31284bc9e430fd41ff8f20a12f14f42049082a12b142429f8594a127073c0f9509186220c3432382330ac5423e1148227050d42362028444a1171a041258594a113173c20f8594a0ff091c83f5083809e420a843c04f045601ea842c3850baa0e22841c20b005e0faa840c14f038d41fe2e882bea0fb0144204807aa0f71a041c4507984fe1d6283bc759016a16d41434759807602ca38cc7d70e310046027801087af089c02781cf0415006e15280048023082c00d807a800b013c114820c80030044002800100b60f5c36a87d50eb141d633a907109be0cc43c685f920e71b4c3ec868ca0e319d439f87470da61b3c3ec879520df137426f85f720db15a4346506b866a41a630384e08d9b077c36650678cfa16ac31f86988acf159c34687d90da61cfc3de832f0aea18222b3c5670ad6182419790658f821f3c3a146cd876e18e405285030a321e84366872b0eba418e8228577086941862eb8464a0bf1fa439f505d8d961faa82dc3df006141162d09044a083140c31d859b208141661778314a0af06c415481ae8a47141c29150558dfa1f1c37550538cee16fc20c86a30bfe136a3a8c23f06651b463688750a0a31a2c2b5832ea09f0f04018504d83de141c1e3852aa09718dc2cf8686a09319dc35386a90be61594343503f866217e481f50478fd61d063ee8740a08b0294132504385c60cba820c1df0a3140fe199856b0d0d40f633b878d0f1e1b4c36587d90fd61a142b286a2a07719dc35387eb0d961e3c20b85a10f66180c26d47b38cee170411e86a5064b15e43f587dd0f650c8e1928075064540e6315859d0d0d40de17a820aa06b18c418d866ca06719e423b84daa06319e40b08332a05f0b2c2e08373072e1a94816c74d20571fa43f35029814a05f2813c3a707dd) (ReplayFast.packedGroup 6 0x13f28f3c7eb21b240ba8f2c59f0d0d1f3e86c86cb0f9d478e3228522a3c318fc29143c789ca0f1c23f84cd0c8a1282882c41f0b5a139488251df8b621a5a8eec093019d476e20f845ca3b3153428a51d78baa42c28eac5d50d71474e28a849123a31de43d251cf8b3a1a1a8e6d0ab0d11472e2d590aca39318ac8e3c59d22de47168558686a38744cc19951bb8ba642c28dcc5b109d61a5a8b7c47922d3105c26d468d8cea090434641f9845e07e28aec41909b5456e248913d8eea1e42894c1050251438620b84dea1370edc28a507784820cda836c5d30d6541ae3bf84aca0a303c40695043847a1e6281fc3a307d540ce2648668a05f105c8194e45809246ea056c03301591fa633a916889c719ec27145678cea159a3eec67520a11f5e02591b88f0314143c047d5882e41aa0b7c67b02dd1f3e33a906c8f9b013c87047c78076426a3e2c03b20ed1f0e33a903e8f7b19dc81747bb8cb244a2299c5050a651ee6340915c8f6f19ec82147b5808a456a3d3c50522dd0a9602782a48f4319dc72247518cf61d423cfc67522790c860a583208403093c10045358a0a14d2199c67b066514562818514822f00d408b45318a0a14c20f1c03703c5078601b81e0877300e41dc43bb80720eea055c0330155029e01980a6815300cc0544123808a048a090c0450241046e01a811a8183010c06040c38086030a0ffc04703fd07f602381fc823b00d408e4119806a0462353c6770d4d1dce3ee87728f371f743cf46dd8fd21b723bec7e90f4d1db63f4877c8eab1ee43aa47258f721c92372c7b90dc91d4e3dc876c8e471f1c39146fd8f8e1bf2378c7c70de11cf63a9873c8e5f1d4c397470b8ea61c2a384c7530e111e0e3cd87828ef31e6c3bc47618f361d82383c79b0e0d1e663dd87b48f171f3c3e6473b8f9e1cea3bac7cf0ee91d5e3e787a08e971d2c3ab476f8e961e2a39bc74b0edd1cd63cc87348e4f1e64393471d8f321c72176c7d705d91b1e3eb86c68d8b1f54362471f8faa1c7a304c7c50c111b7e3e186088dbb1ef430445798f6e15e2176c73705d9016e36f805a8daf1b7402d46d58dae016a364c6d500b5005636480148d8f1b1c00a51c1876e166431c8435013e0a340ec85188e931d243a987f321811e3e1bc81610662181c33b83330aee18042b890c10fd61f743c784e0a1fb19dc87e432f8cf60cba19bc67b066d0cc633d8330866b19ec19a468b8cea1a2a81cc6752071137e33c84de89b719e426d44dd8cf21372270c67909c1145e28185168a33140c28c46cd8b421b328d6c051235946ae02591aaa34b16a48d2519d8a16467284fc04d213d44b6025912ca2eb14248ba51bf8b4e41ca8c6c5a7231945061239140a1f719fc87d510d8cfe443288cc5d5223142c633f90b0a14f089c85340b381ea02ca873c50721cd429602890a4a177175c85d50c78cfa431a8dec5bf21954276340909ca127089c8495097845a425a103c04f040d082602782088417013c105420f809e083a1f5c05107d50fbe02883ee87d301441f443e780a20f9a1f6c05107d9409e02890268d6f19fc35b46b98cfe1ae2359c67f0d651aee33f86ba841b013c10641f3807a07ca81bc04f206d0d5634083548d3719f434d40b7807602da05ac03b0169075e28681d6875b142c1d640d18096034206ac04b01a91526284854882570134095412d809a04b2098c04d026104be026812e81a7012c06940cd80960332067c04b019d02e601d80b88253013409445258a0e1492294c5070a51151e28485468a8b14242a245438a12150a0f8c03d03e107e601e81f883eb00f40fa41f7807a07da1e5c03f07950f2601f83c8879f00fc1e743cd807e0f321e8c03f07a10d36340834c869f1a041a743518d020d421a9c68106a5412e33a904a8a4f141c293452b8a0e14aa34fc67d0d3d1a7633e869c8d3319f434c46978cfa1a5a8d3c675234d46062d49180a1cb013c87246c58d8a00528ddc0eb07e645aa8dcc0cd012a46de04b8594a36b016c08b86ef0dad46ce2c6825704aa189c8d8c485090e00c27c0cf0b1f4e0e547c051af805a009421445338b7214ca8d6c3a707d146ae04b80cea353012c02782bea34f19e433b8bb4a34b0b7483951a39f9e0e5479a4bad8caa195c5d651a1834a13fa7b3cdc1052a3d9a75fce2d02e63afa547c5c10b722a3a8cfc47f09494676203840b075934760b981791a39466e0a98320a33317248cbc41f08c1393672b81791ae935fe7278d7f08a639328cac01f004205aa39fc6750e7d464e120919186ee17046b3c6751acd463e31985970d0f19d4343472d8f761cb28c6c03b007e113a8c5c419206546260bb8c26a30f0dcc42744638b92118a854d02d07311a2633a8688a08709048214eab84d6165269bce111a6e05dc75550738b9217b278ac5c50bd1391623c84dc9acf1a1c3f3d0a90fcd1d963dd876490ab0dcc1b788549a5339146b381791e29345e68b8d2902ee3a6a68bc17302f2345a39fd0730e7d46163f286d1072d1cae0ef872aa3070b8c17e5181807600f416a824705111cae31d85030b360b2c11e851704c21e843e7872aa2ff16242f65065a0ca18228bec1df18c945ee1098c80a2bb0a8c1548354815b016c8ae80aca2f317242f35177807600f42f48589051133f601d803f1a0e144c67e51758b8a15127e8cfd11e92)) (q (ReplayFast.packedGroup 6 0x77c9b7477d8efa14c234ec5a50d394e5e8608571065d123639d878b0f820bfc246866ca72b0c6c8c153938cbe150a9c8c5570b8a179a9c7c1c309a613fa858c5c721614e363338490a7171ec43945389a5d243029c3c1c509fd4e163d187928ec31d843d25383881a0f429c0c40d07954dfe361920aa6fb0dbc11f9312a6f70f543c053798d7a1a5a9bbd173072d4dd611f832ea6e7052c9b8c239065141362da904ca6df145c335879b8f361f2a9b6d02b0d4549de2d79276a6d70bec0f053698212041c3135367811603b43ac80b5263603349b2c41f0bae4cda9b1c24f040a4d862e882bca6bf00ac0d09250a6bb03bc0ce81c68e3f1c7c364535b891e4d6607e811a889f15ec2c38448888f113c2bf84468887110c21d8594a2db03a48b68468a6af0bd412a8352a6ab03a4388876b038211a40c1845126354d4e0a5822b064d1c7e37c871f024207f40c1829101994d460708033008a03f436a86ef26994d3e015802702e14d360bc8118a69703fc0b98118a693158c29593478b46158a9a2c4ef0bd90ee6323852a873f123c1cf83b8a68701240228e8a8e6b173435d42cf8dae1cd4167534186e60dac57240138242004c0fe533f88120fb299ec5d3232d4cee2ea83830d714ce62bd858708954cde2da92948e971d2c37b5335a0be4cce3a68398a663054c194532f820a427a1fbc3f70db14cb62bf8593050d12762d986430d3d125e24b849d0c4d4cae29083cca653042c313532781fa046228fc51f03e94c961138206a64712d4096532181fe05dc08c531f811a02d298ec3df07914c6e04580ed019d1a96815905f0d494c663a7874d0e8240ac35253178cf64c543cc87450fde1a9298ac5fd0c0a4c4e8609311a08e0cba82dd1b1242a12f4093905aa61f08bc0fa41ff8392078c0ff850f0a5a158a88fc03f223d4c361ff80e922d52ff601a803917f94c2e1c380cb071143d632490f509494c262b290c0a60f41943db5305a2ce1452981c601065d4c0606e80db1dd1363604280c288db03a406f8d8c88cf00d401c80371c25015e233805708d94bfe1ff8cd2a5fb03c415491710fad4bee03b807906514bbe03892eea5f301c4037832aa5ef11e423a8b9ca5eb052c19452f38c5e18c45635215a36213023d5c63724291e9e32a90eb0f561e9a978c61b0c4a1302977c06f06514bb6120829ca5d701dc194503f880a40fa974c78b0fd94b9e0e481e084ef09dc0f952e5855203c416f52e3807e00ec224524385de0d4c921834ea5bf092c96f92baa5c3092c1a852df8c260d4a96ed0b50d154b6e85a8688a5b303cc05c52d7829204ba96ac6ef0df54b4e049816aa5a303b405c52cf8b824302966c73b05fd4b2e321835905de1a642c08352a593045417f52c78c561a22962c59925191226171833087530ea424452c3882e10d2960c11509294afe3c68702a57b193c35352bb8b660d6c34c40ab81ca11c48ab80aaa573041409552b78b120d52181c1d906054ad62d98698a567193c94252b18c92189a952c7970d9e44dc3f892a4a55f029421a52ad86320c42955c5cf0cbe0f942a152a983be18ec28b52a78aee0cda952c37925471aa435385710c020cda950c37b253d1f3e23b864f0f9d4a7e2e086a8a53b18d4344529b8c861a6294cc6510f814a5e12382c0a52b091c2ca52938c8a189a948c47709b94a3e2ea837f0d754a361db8518a51707bc18a52898682189a943d0ed0b294a1634390b50d4d1dce3b987eaa50746cc1a9522d883e173c91652818c8e148a93fc08b006105be0ae816ea4fb18dc34344af899212ba93dc4c9092149e61778352a4ef07bc292527585de0d3a837d06f0d4d410e2e19042a4e7095c1a8443d887a1652826c645209949c631b8688a4df1e2c336526d817e170c14e526b8b7a1e62934c3a30949499e0a6812ea1a31c2c3cb46af80e60f2a356c6af0d5a43448455265899a498e23f84a2a4c342ac26f525f829e0ca292ec1590661496e1778310a4b33c1c7898ea724af0cf40b6525586ea43aa929ce8f0316373a928c149025147ee23a91faa49f07bc926c5af0a55492e1718334a493175c2ca524784960d32922c2ef0c4d490e128838ca28f1004112846ba28e11aa920c6cf0fe21a9a913c64f244d48fe3198686a47b025406a523b8496427291cc08f0eb148de3279220a46b079c143523388ee1f3a918c42f0fc648be383817ca45b0f9422e522b86ea43f2914c65b0b9a1aca913c62b244b40f426d85690ade488e343921da16a1a8a3e7c6350f9e40f426d87eb243948861ba86a6a43f40ac26d921d8ade1a8a7dec54b07a6150a73ecfbd095639f290dc0bf1b8148662a584c70cd1485e85a8686a42b045424a86870ef21f8a909c3a307cd4846343920fa2660cc2906c62d08f213248ad520b89d2477a904c47f0941481e89c878ea40b08b41035203891e396a900d0d909b547fe3f591fda1b2462a8fdc4c9095947e62d5863f0d2d1df63be87c8878b16b41e28522a3ef094416251e18b5647828adc3b722b547d604980cc8f5f1b2c3e547a984620ca2346c4150d191e0e0a581288ecf18b42a6866a89631e2c3c84457883211e43d487af21b21d9c3c184e108ae064425851f3895a1dfc3c851f184a20d328f7d1c509bd47b604980d4a347468c7cb51eb8a9a426e2cc909aa2b7456c81751e989d2) (ReplayFast.packedGroup 6 0x503e04580ed0169503698d837d278d502e119907ca813174c35c43f780920fdaa03c019004201eaa02c017003e01eaa01c3a507951da63b587690de2455408b800d0151500611c8562a69704f49a553ff811e02442ca53fd8a420f2a995c40d26554f0611393c0a7f7114c06153d7806a4f5a9fcc03502820ffc9eb53f7835647d26c3c5a91b0d4fd6273869b8c821a6a9f9c0ed0eb14fc601d80f300f54fbe2e986ba8f6f0dac3db53ed86de08fc352449d86ba12729f5c5a322f10ab622c845b0b290a8e15182ad0b29099e07f82fb022d097e12f856b04cd4fa6204853d23594f9e0e487270e3a078416581fca7cb084c0e481e2a7c708e41188524a7c301bc03984d8a143025415180d082330704850811883eb190c31f81f4994b0e4465253df850e0a3407a80b4a7bb12ac6124321846a0c829edc37d02d545ee04990cc97ef2fdc6494c7181b62f7a55ecbed0282314a297c52f15793186630917b18e14f660a2813d18054f5e88d86f302314f56076808b01994f4e01e803b05194f4604080a6990f324c1ca8c86a61f141c286930ea79f03ac06e8bde97ef2fdc17d8c64a5d71424283823925d6158a630c21f043231828a6c1c9229930c65fb817318614f3607080e9177d2fee01a803917f54f2e00f805f01694f2611a832897af010c5eb53c781160342991d08f041531d663a8c91042a320263ac223043231d23a2c7990e8a0cd293bc07700f20caa672c6c319c9474e0a481a3038d45ce198817b0e0e1d1a8b0c12322c2132a370c6e10381445e28385090472158c03b832aa147141c28688c0a1071a446714e45a0be1ce26edc025016930ae6178c2b05f62faa6e8cc9f072a323a6e6c13702452fce1ca8bf299af335c3338c9c9b8b103c2b14dc1818a11826cdc3951915365e283850d046607d266ec599076e474a660ccc1091e33726c3c2dd0bd93606283850b09360f323fdc7f90ff601ea5f4c7eb0e820cc25f3cbc302f2301a466cca1072a3242460c23103e921d66268c4705f62fb2437c2d5070d1dbe6648cd90956308237bc2d50bd11b6e2298e448a3b1af488643bba2e60e6a1d4c64724ed014e2049116800f01140038d8680171b6c26540078016011c6d193531b6601246e680530a7a376c00386671ba1001e0238da317ce2fa40248dcd00a61504003936900a9001e0248dcd008e368c029853d1bb61504005800717d22f9c309864526a60c5c6d98d9b0cce374424b8dc510ea3602185c5af0a45014e0238da3009237345f48be700a6082c01581d5061612e4841812c861701246e680471b46014c105802b00aa374400580070c8a4d4c6d986671bb610242b14055829a4c8a029c0491b9a01e403a80531ba212d41f5802d0259014e02380551b45002e00380471b4601246e68be917ce192400584b5097237440ea805304160156116822b2792376a029c0491b9a002c0238da3096a374429e8ddb00a608ac9e44053809237340238da30a7a376c0058053096a23046e8405397ce2fa40248dcd000e192400584b90292428c6cb400b808e368c0248dcd0016052c0a690831b6623346e8400b8016001c32480471b4601246e68be917ce3702005c0491b9a101c2028077000e1924252847f090604b2003c3a90092373418584b51ba20eec0038dc50eaa191c28e93cb1bb5001e6c080491b9a0c2c25a8dd10952011c6d1848f000e21bc005850f062e366c17d93531b65001e24784a9000e014c02a82f902361bdc3b784caa22f08b488b475587460f321ddc0491b9a0c2c25a8dd10952011c6d183dd081210141eb8ddb1b8a366c289800b091e3602005c00b00a6015426583bb0eaa1e22185c0471b4601246e690971bb64f1c6e8830b00ee01e4460c667065236ca185d3c71ba201246e680471b46425c6ed830b025a052c9e4430b875200b46c093cb0c8e0f346e2848f1182199c2898db30616366a9e5c0471b464d4c9e453c7809237340a6840709b121d617d851310e90ea60238da3009237345f48be70752053425a84071b8304b401693690a820faa466c53d0cce376a1d4c3a91b2e05246e880471b4601246e68be917ce4f1c29e85411bb64da409481a31b82233492f93c98cce36ca9e3c0471b4601246e68be917ce4f1c016802b020e082c25c807907d54f1e0a480471b4601246e68be917ce04b409484b9034607546e0820b119b08a41158dab071e36ca1d4c0471b4601246e68be917ce428c25c88cd0a824da41d48626897312e425d8626a147011c6d193c703aa428c97a8db2a1470e541c88dab214637029e3c229045636ac1ca8db2a78b1c3c3778116919b37440238da30092373481f8dc507ae425c6cd85291bb6144c46084c91199420e03b807521054f0e115820aa783073c0f851b98c8246e29dfc0f50eb10d3617a825506994ef62a492050a854eee29582330a454ee62b085eaa76f03d422453b581de47d29d9c04d009606da937d26f0fd94db69b687c8a7631b0485853af8a12197c2f853ad894a10fc25153ab8b4a4ac61ac929a8be311fc95845ef8be215ec2f753a986ea4a12912c65724491eee28287baa74f42ac27053a58d0e42ac8ae53a38f5e19a29d0c5310cd20f4c26384bca73f3ba4786838f1de94e763d7866ca7370f9432f84bca11314248445203a01e480c81153998d7a1a629b7c59b0636))) (q (q (ReplayFast.packedGroup 6 0x53de36c935488af0f5422b87baa9530924a54428d8afe164c1465377848e53dc2da82470a0e493c0f79376a9ef141c2d7924f29ee54c2a97c41909c50a1601e803b0509522e0ac8161129140c623b8161082e522c81843b9877254bc29244af8ca612baa98d24f075254be20683c8aa5b107c225528b8c8e4a2aa95c2052a4954a67df842f1a95549e2bf85eaaa4b197c8ba5523a5f24202a8fd51f28ad54861b881bd0735547e28394c6aa3b02942d08262aa3701d403782deaa3338d46ab81791e0934fe69f8ee702f2386aa8bc5a10f31545611a82deaa271b043618b2caa230e94214550f89da3eaaa86ce81031636eaa47cefb291e39ea779c24b05de0d5c1a94e239c463eac0bc84f31de548ee1ab923aaa1711dca84c41909c1541e840807124bd5416323904e9a87387475981771a85110621c84410b29540e23b95009bdf056c0de8deea3831e8c3af91c0aa03105c27054ffa7fe02d2a7ed3df011a0a32a7dc41f220d53e61aa81b30b02164c9f98448a9ef0e942ca54f581ea02e2a79c57b0b0e1112a78c3a5079d1a7e34f8352a09f16b4291904f0a4953be0f58030a9a74eeca6983c8a1a700a486954ed874a0f22a75c37d297114a62928529080a0e8c2d683c8a9d301cca73c077038d539632984c90cd90f8e02883e300611df63be866aa9c703dc0e354e19f8a38a42478fb2a9bf0c6c55054dd88ee1382a6dc04d009606d2a6cc559045e1492896c2bd225a0b12a6bc2f5292a0d52a6ac9a306e2297aa69d3bb00f210340f88524a9a3111c225803f21ad2a7e18d8a9ea99f0ca418954cd84560c4aa65c0cb0365413e0f5904ea77714ac9dd81f0a9930b5485d54c78b4e172420f919908ba4fcc3aa8448a20f175c88354c584a20df41aa54c3883e169c8cc93f3089515e620b85790f3244dc3c987d4a403432c23c92010fd5530604680b6a97f0bbc82c81f304620c42a5ec5a90bd948d61249234a9772b641b78b0ea973094484e54b7818a118aa5ac571218152ce16385eea963165c3198516a95f166c88854ad8c9e18ac3a7874d26131b2c81593090d0d444616591112245529e2e582d5294d52ae01e806b00d20ca41865261882e49848c754a983ce075aa53d49f03b2145ca52c54b28d1528e0dc84f8a943056c867549f8b5252761258286a93752549ab4745848216f433d87449c8b077c9ba8e452729521e3ec8571290d526612385a90b29525e0b086a90d4e15c42b785ff09c55256013802b02d547be20b91ee9a73029469c51318b66092c89853e78e5e1f9290bd21721814976171925ca6eb0b8c9ba41ff842607fa941c68125050c9633b8324a6df08749f34119827a04629a8c63b26dd4c360a2930ca3671a048d9424d8c9e093298ac13726a115b62b69314a2b718e48ad5463827e518a133c13f04cd50b606f942ca7f7037c9fd534d827a4d321cfc3f5073d4d6e09d935aa6d708749b55493881e4d1a3b3c6510ecd51d60a69474a85308cca145471881251c2a23c359288d147e119851e813b108c04e540d81da50329fec40d27f950961169424a5cf084c97347bb8b761eea9c8c5a327214b7e1ad92de84ef08bc13b530181be4c02236c0eb08d914ce32a85328f6b04d43da42a584520a92161c6c305854fce04593f2800f010c0034755880a1d529e3c0ed278d36062058d808e6b196c39a524f8c8e493a909c4052425429e0e790a6a14b10148525093807a424aa48c5d701960b12192c505064a43aaa47c18b1b61516e179945aa91b05e4710548b8e8e1b3c27053958c624e529bbd33708720a223dbc36b26ee1edaa44d1370fca1a22a43d05f065d0f162af83c4a90b06f41cc529b86ba4a6aa41c56909bd52061b7815d0e920ccaa3fc47909c551f689c8334a8f7417486054798aca15ac98946ab846a1aaaa3bc22f03e151d625b812ca8e70ffc07586c8a8531034a14528183e24a040f951b780f201cc2e582dea14303c406890a1236d51c629e83e8a8df17242f5946d8afe1182a35c1470db151a62d485eaa8cf03d4a20546581e247d2a31c2fb0239518604d80990b29517e3229438a8bb026c21450e7a1ce082aa2dc2f10061516601781f2a64b073c99254578b92107c2d38594a8ab0b8c3db8e4505fd514e2ce8417086549163409244a8a30c6c8c787af0ecd513e17882f321d951362d3841f2332512e151944981e21f5a161c5a521590aee1618589057517ee2fe85fb0af1511e84e86430d3f160434f543fa87e11120f4c1e903ad511628585070799510e0799441811a1d62126c62b24450276057824d013940466e7901708a64042a1fc5b50eb2111aa1ec5c50bd51e061ea854d0f014c9e09a9326a8770f24a0b83a508b950e62d18524a653168c29341f784b207da086c10d265101fe03f80d9015150de2d68524a86b09c42ca543380ea01c40e3543180720fe488d46e18dc202a2a17c40700f550b604293fa8e27446c38981c08cdf1ebc3374dcd8ed611c2147c4a91b990a161428581051d50ae204853d07d543d60128021003200ac87a54298a42158aa13c5a30a45509629e820aa78b4f140e0542382ee504aa10c40d0799507e20483eaa83b10fc05a541b81e602d2a0cc0f30eb1505e1d1840507915056072842f0151504e04080a8a7df19749f752b983364ae2061c07f01b2030aa08c1050259) (ReplayFast.packedGroup 6 0xc6ca2a5539ab4a0d523e8c47509921f42a99c3430b291efeace87beaa63155c2f5551f86da0cca127c24f0b29544e2d3952caa1f36f4741818b1e21535620f84488fa318bc18d811509261dec3bc873d0fa25352a7cc607092553bea30953ea9ab550433654a78f261e5c3968709226e557a9e2c37f23e14a562d98ce525294e3632e92aca06308fc1b69030a5c700fc01e852a877353bc1dc52ad8baa0e0c35d515b88ee456a94cc4752a653c3eaaf8a109c7f05cc9e244af88ea12ba4bfc36b12fd35866b08f0f02f238fa93dc1cf051144462cf91e5059608f4a9e87e08613544c31a83090d121f64360878d2b32567cad150b7a1360edc9c650918a0a4a62844c4c92066562c24847698eea18d433a850321360edc3e0866309210c26360830916410f162e5838c86131b045728309078a1da264ec3951d691da6a8986350d821a243ec878d0d02122c3b48251193a547c8c58b02993b544c31a86890fb21e348c586c129be0c8c340891516064d94a648c9d134613cc0de8c4c8ed31b04a6f83232a261a0c3b48eb186ce3e923b4d5130c6a1a243ec878d2316092c36094df0646544c31a86890fca1b4434085a7091624543b48b030b92107ca2b908908ba466485b92e30a16143430b8c93193a0144064875509de112482d80b3283e51a23b4d4d5290a268a1e2d5130c6a1b04184868905de1a041e28ef30ed2172c12894c51d622454827c15b13453ac63ec878d08ee169c24584e12a16104c82747699de6544c36084770d061da47589593122a28442cf95910596297a758d5130c6a1a243f286d10fc21cb43608369122a297c508859f22211da677995130c6a1a243ec878d0fbe1dd4177868108ee1b04341848b09c2542c209876906d2535458195930b92530ca63845d0b1a13cc32381b129f212e41d7927b16311da62d395130c6a1a243ec878d08ee138420992e32a163bcc3ef877505de0be434086c10916424458184f30b92531c22e91990a0e191c02893f3055a112412a8257075e0f040188491092a05043b480c51c4640fc2ab85eb29b20b7a711c051236212e40874769a332172421586c1071a51340668ec71d3a346475880d725de015c1ca8e230ed10f16a89863508ee1a243ec878d0d02169c360848b02ae1384a858413255a0f142e58251209f165428394c716050f16360848b2a1e0f140b381650b4e4b8c34086c1212213cca6d90cd1606531c8cc94570c8e4fcc1a1904f20b211242ab9428a123530c58143c585de1a042d38b030b92531c22e91990a0e51341e282ad012603342f5834325de155c84852ad8c6a1a243ec878d08ee055c27084130ad2542c3f286d10fc21e8c1778681091648ec1ab83692a1e172c1be82d529324ddca53860f129a4ab44f2550f871a06ac8cc8b02a7bf08f4165951ca51b4ffc05b4d4b8fb21e34a8184770fbe1dd43f0875f1a950c26a8986c10d06122c18484ed29be0c8ca9843098d822bd4a8986c109161a0c276928d16421b041848ae49a9754e49614309aa2618d434487d90f1a540c0ab84770b3a1f84396875f06d21b0434182ef2476564c1a7823b0b02095c12880b714222454ac880a5059641141c792c31a9607641d783b7061214ac546528daa261b0431a868309164a3419194df09da543c7d1868906c60cf43f28ebb0da20e6448a81732ad14a36a8986c115ca2bd417786350d121f9436887d90f1a1f8439687a309161a0c276859d251a4f7c59089151422540c0ad89a3298a297c888c23d22214f7e0ab94c12a06252c51d80a51aae0cf46b1528d891616a41258ef306ae53f49ef815703b2540c946471384461c4aad2c24b06cd567eacf891516422bd4abd841906d62c0ca7d8a5eab47245459095a188ee0574270559f882e2c82acec5750c0a0cbaacdc16102b2252aacccb2120d2268aacbcf072b2b13cc7f4559386aa0d441778366ab23544c31a86870fbe1dd43f0872d047616042c9951d04c62bd404f8177092a0ebc224558faac63dc2698c1771a61563608a887aa51b4a345d8558b8a960ebc291558984a20df41a852ada55a5212ac3c2ef298956160ab950aa9970df4a6555838322374a346c59d0b861a32ac0c5c30f3155fe0ec8260aafb0574a85557ba0be1e3423b815d2aa141a682f878d20d155e602780510a911c960fe87250dfd55de0ec81d6841301e4104526d86e249b2ab1d5631f0955d60de815b02f555ce0e782088b5f16bc2935571a03613cc79446e1810203840ba86e0aadf0e3c1ca8f10a78b03fc09e93c4aadb00d401c8494aa6f1414a9b556b872205eaab4d4df064638a26edc06f1bb5559e0b0950322721222127c253049e00c28e8d1d10a3155960ae9560aac70e44775556186d6090419943c58c8e0f12aafc23f2a3a02943a8839302f955762e294688ec31d84961555b86d60904aacc15d2a8e555e89c8332aaab1e34a8150338c5e40caaa9d0d90e825546270954f8aee0ccaa72c62f29c9553623a927aaa970b8c9645549811a05c2aa3c15d2a0555160cf81c6aa87175c22e50338ca640caaa0c60105fd54fe0868170aa7b1cb4131417faa064afc0bf547da8fa540aa98caa1122a045471453df83de54c401493deaa7705744f0553982ee1252a9bc6590f8154d62a583a8a9530bc4a5445cd8b9a196c2a255338992124a246c62f0919)) (q (ReplayFast.packedGroup 6 0x59eab43c6a72d0b0dd446b56838c52594c9d4864f2466165c942968186ea266ab3fc3df08b959e632796532cf259f68c787d920560dbc35356798c862684a4b8b1ea75319243218b0d2cf2193cb2986290b2e4ea2b3dc64315c559e632489969ec33df46dc82951ec159de0b6931f04960a2ab3ac4ed09ed096e2bb825aace703d498f5671a1d62b82b37c6572b5159b60ab841329b94c0e35486a70ae24c0ab35c6c1221959a63aa96108e3b158c2f7449588ee0edc24a41ff8e4e1c740ff56678c22182c262521182b2485c3009210accb195c9195585ab0a3bca22bc65908ad598e84d91670d0d598633a85030dbe1f848c753a588ee165c9d256538c92191cb298b08a43318a43089218acbf0c24914565baa0642ac34756558bc21652b29d65b2ca6193cb2a86292b151f9e2e0824106ee1f9c94e56538c8e594c593565b8c8e596c52c565d8b4e4422b2dd65b0c8e2c9c2ea860b164e0c24359565b8c9e5954323923316355966ad490472ac1595e2df86a2acab190c3238b24a8f751ec3d056538c161a84184910c8d6f0e0435b425b84b610d2b28d02f270a4b12b27c5d308b9593618d837521524af2b25c16d1db559260ad8edcac8f37640c58e96ac8b105c9005643863618c4335564188f2489ab1fc4190b7e4802b1ec64f0d4558ee2d286968a4b191429256398fd658de36592c6ac6b40acad456338c9e4352b18c4bf0342118ab17c3d908c558b635f920aa29b118c2308425283d1c8e1ba89208dfb084c8a640138dfa1c8c009562b84f2519a88dc047223558a607894490b92034ab13c40b007e012c07886aaac4b0bdc1aa562387263eba7a4c5a70bd51d8684d83b70ec13d0e7a486911e851f4e39e87d329c9588605b94c104ae0d4ab0fc5dd27fd44ee2d394c50c4644ec884561d8b924452924c2512491148e05285a30c8e155c2918525075e0764831515d88f24572b0dd4b122ce463a001d1610006002ab0cc6c32535585e2d385ecac2b03f49eb4799882e1e62a4bc379292d44263409108a9af0954a6b55318b4654c2aefc6572bbd4b1631c92c48a6f195429b56138cba1adab08c5a729a9426e31c909aa553166c954513186b644c2b07d07d00f6012c231471f808e1c7a356c6810d591e6e2cd854d25521e6c3b34e4d9c9a3cba9bbc5cb05aa4dda50eca1d25362abaa2ac60b0a394ce608a94548f83112c22393390842508488a45758f221e5c3e091370aea0cd28efc64323bd421635990850d6d58360e9820eac17190c905560988ee11d45d452e38b564b8a293c5570a4d41860659060ac0f0904197520fa41e1a22b02ca3b25362b3ab01c2d528d158061d183caa54f1d0486c92a68617191418546f78a9616a42e586f6abff0c8c7e740c5818a03e2a98c5c52a614c263e593090f914a1e2e49286a2c304ec8b055fd8c92128a953d2a709c157ee3c58742a52b19f494a55f9870e06ca8f3d1e721815666acc95dea92708e4a49529b8b664a6aa4bc78f208e525aafbc2470b960b5415e55f5a26e1fcc3a386cf08f24304af9c56f09c157c6260865f214957be2e582beabdb11fc26684bf0982182c32f95eba14a1292af1c47f2bc557a616a95e78b4a1b0c83955e58d8617a2af1c4cd27354abe20b85a1255d57860ae9500abbf16fc860522f848e0afa2e8d22f0e8d151632f85d10a8957762e28546abb7156c32f85c507ba150a4bdc4c709fd16b64b993bd12f50f062d690d7078200c205fc0bf1b7d0f061e08444a11318bc84451c38d1205648e155d984960b7a1dcc5a30c8e0ee27d8c4c91f61575ea3c9216a52b175c94a53938ba24e4a85ad0b5231d575634083530c46515aae9c5a90bd1574639f832e9f7b17147de559182b6564435152998c5e4a62966d2cd0fbd573e2d185e6ab9b052c096506584824192a8bc67b047e1054a8b51eb8c5e47aaae5c22d041957262e087a120ba432aae3d46102e157162648ed4a11311d4844541b811a506aa59c7a30e5a426ca8e854b2965453e329914ea6270ddc2e082412625453e317847509921b748a755c38b82435289ec493227a136aac0c0cb0bae441c2c982c0a0cb170c20a87b08dbf1064ac0457388ee045431782e302ba1b7c27085770ae6419419a55c1819606d2835d06b0fd956fe2d48288ab7b4f1c0d95397a056417c9cb45338a9a14ca90cd2ab24324e6aaddc5a9051514de2dc8536a32308fc2cf9190ab7347148c555b7a3861a2236fc2e30c5e1e443cb86cf0eea1cec89b849305fe0cd433285750dbd3ef632984c908ea1dfc3c584ad1f7a40ca3a2c5050e8956d6a7a85ecab674fb4394951ca6f316949bc55af8b420dbcad755b18636193c3de55af847e56aa1dcd2e3077156b68158728ab5716fc20a9316a77b0f9432f85cf277956a61b992cea443479c91050d5a1aa40baad3c0cb05750bae17582e90d8a1c5c0f052a582c24a9426e556786da559aad2d3830bcd352e1db8d4aab4708d492f559f8b9217aa304c6770c111efe33d87410f7d38763488e1cab3341748ae448d86de193c33b831b05c615b424687438e865662304c56d0c121f0489b95998fda4e5a2b6c5750ad9564682e9290ab1717041b992db218144262e59108aad3167c90b54998b965262242d44d237d093e26084bf0c3a1884243848500a2093aaa0c4c91c4d54fe08a8e58aa7b) (ReplayFast.packedGroup 6 0x123c7f153a986de4dd29d2c1152ae94e862e08d66864b16e411f85a106494c46aa987eaa59318f496453058d9649c295fc1791aa14a9e0c38dbe866f11e4afa92a7066e1faca5a528b8fb21e34a80526d88f254223a1c73b0e8549862fc86868c1311d432b8608a08f4dd482395de88cb109c0648464a4970dbc32b847902ba1384afa954ea1c70574925473f8a06165c871918e866b1cfc19a45678c0617d42fe86050acd497628485070ac549061b78d679ace49042fc9310a48343042f98d66a47f0db492e52258b3248fa911c6cf0fe21e5c89b836f2605486611981f2a3ff0bd412a8354a3fb4ffc059519d8fd645d6365879ea16b105c85a50f988425972865c0bd062a0c44118925ea1871e3481584df09ba15bc2ff90c0a16b137c95f9028a0ef40ac3c684792be6432a832c4792449410e20c84dea01b18f408a83009a97167493e4bb386ae0bbc9454b93811a00c25bbd24109bd1d2630385ff06ee1d2483b48d38c0e17fc2fb878186de51e4aeb94870d0d1da605e803d06251d9605e806b007a01a4a674227844e5332390d1332c0d19262dd87808c87011c37e460d8b8e44522a1c60709c114d68f290f9224502f605e83dd8c1659aa05ec0bd0a850bb620483e8839b140ca57415f8cf6419205ed0c30cea183432483dd017a594c17c86290c22182c8c787e10fbe1f643d187ad0f161e3484d94b1206626fc85a8b7316de2ddc23b86510ece42443348765039a131c25e83d30a6214d42b785bd03fa1384390816102be0bb2306c3dd017a594c32186290c1a2ed42cb88d3017a1da42c985890b4e0ebc184919d0bd928f62cb88d3a60a463a306c8d3147a1da42c48649017a183c30683090909234e3b496530c524e9405e86430c9227a42c485a72ca60c242f68b9311a647f43984b938b4e162432180bd061217b48d3859304762e4c3c9918a9727169c1ee80bd2ca6140c32186290f461b7c28a8a93075e0b648ba4a3d817a2c0a46ac6512741234e163856b0b3628fc16a926d15251da686180bd1642594c05e85970c1e1834a2b86292b722c0a347c26d277d192605e8643165a02f41848769017a594c2cb86490d1e486433a85030c52184c34487d90f1a1f84581957d0832542c57281571de65314508904314bd1da605e8b208d1f02f448a4649aca6165c1ee80bd0c52598c57a46478d8a028c3644543817a192458743ddaca6430c2a183dd0c52192405e8647216a2c3c34787d90f1a40ba323c5550a9a154c17c8b7711aa234c5d083b708ee165c347965b0fc21f7c6a587a30ebe1dd43b4945325861254248810301ca05048da4543aca6153405e8bb30a860f7480690b48a8702f43248b9c87bb594c2a6854b017a19241ee8b9d176617148ff43dd8b4e594c2a6854b017a191c324860b147a2e842e285430eaa17ac1ee8b81083e46721eec4190b4e152cb29854d017a192451e8ba10b8a17ac861918f0fc21f643c6915d17320f744e984df02b624f2548c593088928f6b2990c30a9a02f491185c90b8a172c5c98a910b2e463cb3087d9047a09043c68a3d2b0a2b82911c54b017a47fe1849114a33b4edc8ba4f3d9f1a144c79e51758c1e18342ca844927fe09b43ac43dd817a1924463860b0a9645d411485c52af2150cb2990c30b2e19d428192ab07ba2e0420c91fb00f60b6416e919ca3f7184430584d3024a13028ceca2f208629fa8a5c65323f5430e05e864316594036b2983b7017a190c184842b0c8e192430884ed201a53c41e783d1233a13da85ac0bd15ea19245749229017a0c227dec30920d906ee0dd80a302f929d6072846e94c713b427e489381960f94231488f86e6294a22ac1bd205102f632796530c8e192431493a9218602f42cb84552cf6463c91187d90b7e170481586a706d2223ca7d8af6911f298c53a923b298d1d962aa821d2961115632780bd08aa1a8c2e085bf2466430c9d48afb29f6295a22ad653216a02f632193a92186498405e8a5d0c9e53ec58f8b01053f47fcb2b40bda4c2193cb2986430c52184430595a906e61fb43c580bd165215343d3866920660f4c26384bd162d02f632795a90fd643643f6878b0fde1d9439986432ca60dcc2e0888f11264984861842b0c521844305852d0b8a3ef4b3486690cda152c2a98555063e4aac8ba8f490a862c040fd82c707a60a6c14f8577017a452c22a5669898e4e6c580918b163d4986321864916193ef65948fbd162d487e3c6921ea433169c32386490c1e183420f907328ae1724a63845d04da59a286ad05d2cad430e86186430c922c34861864f2ca6190c5798b1f205e483486a8791162e16e42df878b1652486458050c3a752193cb2986490c2659e4b3e968315d2498486181572b5253145295683acfa1924583567dacf2193c9198aed0c9e48cc31496530b2e1a3c94287e10fb20da43af902b24761a8c2b78a09224a2432b3cd6532cf6165c32786490c5259e49198adcacf7193cb3e56798c9e1a84a5d9284a95f166c82153a9ad064ea4b2986430c1e5a2423b96792cf61fbc3f587f30e5a43643689291205e136c0ab857708263bccb458967137a169c88488df12fa0dcca57568bacf25a249d4967b0fd6436494881571de6462c81796830c8e190c324815b126a531c49456898c865a0c58f567bad06193c353864306ea2682b3cd6832cf2)))) (q (q (q (ReplayFast.packedGroup 6 0x1c7c61394232b364c8238fd0e5189203c4025850d0a16024c8bd8031182603ec38f559b891610ac1e749339266503aaa2d68f2c6a313aa35c43f281d4c3e283850d04b24864b4c4cc9997a332462a52b98a0e142c206968328414766286850b0096022c01886210c4606840ce810e999310345c24c6f880a5a0c3aa4b858b0615f45c24c558b0615f42f348f591ea4c3c65e4b85ad4a17b247acb8518de23d2499c43f18a923d605d8cbd0b06162c2848cc90b16160c05d845f0a0e32f4499840d0a12158c05d85830b1a08dc1168c8918f60afc14a88f4926702ec2c1858b2572117c66585070a1224cc2a68930a31304d4b0a43f587ea51aa637cb8507a602ec2c5858308be141c4988ce5126a18cc2cb850912661a1c3f087a323b130fe31085070a16183c1e783cb0816128a5c2ccbd170a30fc637918918a94fde2cb86330d094eb605d92b8a313160c283850b1b0210fc8be83cb00e6313c05c827928d131be8c48bba987f2e146378c3f181605dc5e352b98b06162c2848cc899b357cc2be858b0a0e142c95c4c8f80ee0544647944498df02ec65e85830b1614246378cc988c24292647c6210c1e128a637ccbd01e633246688cad181600d466f8d81087e336405c814104fe09e46378c8f04361b6a987c50908a2429493f4b8598b22e1465e86af19bd2e1665e858b0a0e15f42858b852be64ae622583ca970b02ec65e85830b16142423090a5170a49fe668845319912e1665e8d810a1242943108617097a46d43b78b84947b18cc51e4b85997a13ccb578b84a36b052495c4b858b06141c2be8b85170e165c31986870fc21e8c88e85148d5f141c285808d087e1abca0e4b93809a04145c9517d8c42141c285860f081a4eb4a105145809649fa893c28906cd2e4e286850b00762e4a872c229054e4392841c2a927ed339e0a7912699c7053caa24cbb81de4202652c14f29c5324602382190da92fe6311860f2c6a0c449874bf381fa46d244ec27f27e5226e04580b2912f329464947af83162f42393d59b03fb06140c38bce837f33940df81fd14be1ebc16a8a112d461c9c2838b270f5e188c30790828e4f5a8c311860f2d6106fe2848b2b0a0e2c9c0df87af0e4e1534650838f19211c9e0df83690b06163467382bd14be07f644c889d037e0da42c6862326820dc41aa96ad134506fe0df81fd0daf160c2be85ec83fb06fc659917d037e14245958507164e575c0df854b0a0e2c9c31985972c6a4514163889711361ebc65d8ca318e6320c8c78cd5043a07243f087e50f461b4428a839b07f2050c07486d70e4e07f41488387067a2454622817522222f2c13c8a10837f06fc2f289150a0e2c9c6728b2d037e152c671918f0fc21e8ca5881d90fca1b443d786230c1e1fa4550836317f20cf46158bf329be0e625f9c17317e62fd2671c1bf19c645f66728b2ca1070c3c8be4ce38a96141c593961b03b21794b5941bf8a122cac2838b270a9a06fc8418b2c837f141c593918f0fc21e8ca58891519c61ebc650821d0fb21e3444b889b0612598c2798cdb18ba334c97f8147037e2c84986915d00155ace2838b270f5e1634311857d0c1e0a1c1878a1122fb45f455056b186260d9a8a2c5090a1a08a41054cbf997e013c2c1858d06fa451465fc623197d566e609819117a554ee19e836291c3566ca9d88e0aba308fcae8569d835a043a673c5090a1a08b410547af8f5e339c97d944499cf0c8c97587af0c42141c2858ce72d3a0ca403b83cb09ca57f2b57c5070afa142c30790ad24160f3ab3ec45121494bfe97f84030802333297fd2ff19b54f0e284850d27851ebeb5787af0c42183cb588309094a59f2b58d6af0f5e188430784a5198259f628385092cfa2e7ab57d2eb19cf054c2c1857d19cd1ebe97585830afa1ebc0a98ce7a79217aa65fd6ad29891ebe9758ce519b6339c65f83190c42183c60684a5091e1ebc5d15083a10632c2b56c16502ce4332b55c44909d95aa68df940cad4f103cb525189a31205e40ba8beaad4b08dc92e56a38a0e1434afa56a186361edab4fc6cb231d5a762c185070a1601e411a8f4907955a6e283850904725a6a9d6d3ad07951ebe283850906121ebab4dc40d0ac51ebe5cf8ba10f5e463a660ccc1181d1ebe3d78766ad332eec625825d188d51463289450ad2f1ccc89a569598222f440c58c26a31346245f6569380d6019c16f56918bca32ca64ac3091745319e1d784a497f3319c64a82fb17f15a3e2c1857d0bd55a36284850b096a0faab45c149038d5a2631085070a16183c893927702a61294251968389ca0f2ab3ec54d174159e68c2918eacd30bec635566389de338a176c5090a160bb2b30c40b2889594e6438c4eac6b141c28682752beb08bc0f955f38b161884283857d0a16183c205844b09460f3a8bdc10522f5575e2a68ce69e9b0bec7a6558dab1a2052ac2cad312a604545d1554f81ee5452a9cc62b2b153fbe2478feea8db54e41a7457b8af651b2a84c40d287552beb1a87c8a59b4b34343501b8c161844a575013a036374c2299012a9e3407c80a84531bb1533e2e480510096107c22f54cd8b7e58f2879d10721e552d6203845ca81700f4a055135847a44d296ec59f06e64b7496754af809a0144262548789563a5aa3cc0b5017216a49ff542f80a250ba2e8c0a50ba21d427eccfd91c6a) (ReplayFast.packedGroup 6 0x3d465e807d00025984245840b023600fc2c1858b0c42188c08e804b0116433407d810f02325a340c1845d019d0476020962b01ea14342838277197a01f400096610916102c08d803f023a1aac0fb81fd054a3044286850704ee32f400080f5007e102c35580412c5630ac61b86230c1e0c4c2c1858b0a120534b46807b08be08dc1148c2d186a310c229852e854b03fc0c3811883fb046c09e8cbd00025984245840b17b62f445ef8bd5179e0874b468bdd00920fcc46641f7997a0004b30848b0236047c0fe411d823604f465e80012cc2122c026805103ee04740fec0fd023207f43d7411d997a00046c08c3f0856046c60c8bcf18220fcc37e404181ea14342838277197a01f4000840b007e02b408e962700821aaa0fbccbd03ee0002020c051009e0104026811b10ea32f40008d81198e329c65e80012cc2122c6c083f318da307c63f8213231107de6c08cce823b046c08e80e9194d047665e80012cc2122c056807d023604f4286850704ee2fdc08e86ef0de2142444b82a5194e5a4408d8cb1197a000437a8d81187e10ac2008c910e3e4d545eb40ad997a00046c08c0680fb32f40008d8102362f9c03e962b197a00046c08ca880fb32f40008d81184e046a000ccbd188e4ae4000807d043202b49e18c7527863184b1a8c7880fb0004056807d21460c1c658407f81e2420a03ed3c318c1000600081f7198a02b4454811b197a311c66680e919b64bfc283850b27b2300c01a83f70daa1b8c377807d09160f3c215843f00fe2f0203ec0011806046c9ec80ad03ee22a465e8c47199a03a497f88cd187201f43578bc080fb000408d92ff27b2300c66680e9015a07dc45480350daa1bbc66d8cc507ee1c440bc9315269a070460e80fb03061e0a000c0ad197a4bfc0fb811b0a0e142c000842b079e0fd403e8c0b1152051445586d50dde051445b8179178d22de24585830afa04742f582f92d1101f66238cbd25fe02b40fb850b0a0e000421583cf09160fd466883cb00ee01cc454811b028a1abca0780b5004a01f445b8035119a1b640058c3517a21bac25484ab27f630440c1812a916f2ffc5f58bcd08a62fb437684a38e6e11ba1fac11b10ea503c9e64001997a311c08d83f5188e4bfc05681f7000222a408d8145094622dc455805b0e6e11c460048b7997a10fc6008bff08a6503c5e644a3a5fe02b40fb88a90236051401a805b0e6e11c4668407f815a046c65e8179015200349a6811709160be493b9444800322a408d8145197a00fc283850b0946122ca2283cf00ca10fc9e688ab0daa016c8aa873708d2330c5df88b7180230dc0bc80a900fe00045ef84ab22f6306a45bc175282522ae01a8033177122a69e189328947046c2518cd108d21cdc0a285830b16117445484e5116e22e498648a9915222ac02d48cd82e63132251ccbd02360fd606b8875279a022ca0e41f7997a07dc62340ad997a311c97f811b0a0e142c47a83f5015a233466d8cd3179203a421f8c0d079e0f2c01a848b080a332c024800b0daa128c3778b932696310a466ccbd188e0fd4056811b11ea4bfc283850b119a122c5f08c9b19322ef45fa80e9087e00d41e58405192e012400586d509561bbc60b934b172630ba5f0c8cd17f20fd4056811b11ea4bfc5f08c48989b03fc9eb4c49988e122c08d8c4901d221d4272940f177d2fe62c1857d0dea2fe42f54be1997a311c1fa80ad0086199c5e0946b17c13126623811b197a1b54377866718062f049a586af1871233665e8c4707ea02b4283850b079e10fc5e0866717790fd62c685070afa1424286821107ea088c112821f043232146318c7703e658d499143f5842214242868ca1042e082c64040ad8236038401988f525fe142428680ad19b6334c6508c4907ea122c6068391119a0c6c65c811d054a1bcc88d8c8087eb328408d80e1006632f4283850b079e1d542158ccb00920fd46e64c49823605e460640ad993e02b43338c02815b046c47a8cbd188e4bfc0fb8667015a33120fbc5070a1631ba056c225023605e40708033197a141c286804907ee1b5437186ef015a122c9a6811d28c6003417c8c6b03ee029a056c0330daa1bbc283850d0a1651141e78079085602a4056800d04b2045c0f99668988f528c08d4c3b81d2333a37ec1870df9309e61d8173180d309664b83951911304e6cd8c9897db061ca1649338092011c63d48f5828a050c64d487581d231c238fc5090a1a1b546308897054a321a37ec45322d91bd601a803717dd128e66d93dd1995046e65e8cc90236128c37e871f1952323c07786170b161884283857d0a12142c0e381a50342067427a84c125fe40fc3b7968f1136112c1e793c90916335c66d8cb918861bd4612471f823613cc66446fd91ea332408d84f317c51bd6080819322c1128e664811b09ea32f4664811b0a0e142ca1086210c1e13cc25141c9a8520a2208dccc911ea32f45e981c90bca5a6c65e88f517a60724206925d189a312c6288bed027e142c2839421091610341e5804b007e162c2be850d045a08cc6248c4710ea1bf46298d810896022c01880fb02364dbc37a46fd808e312c0758bed006a131c1ff917d261e1bf20e4cc5d18a210045f6893317760394b4781c9027e0504626962718a50726aa28c4721ca31240e4804718ba087c01b803f0a0e142c36a91550dde)) (q (ReplayFast.packedGroup 6 0x1a1420582b700ba2134419886103be0adc4198683007600f43fb83671a7101763428837002e223411e85c1081619dc034806700d601b48c7873f0fc21e8c02e80a5085a41043fd405da31e1f84396840b047a167413281df10cd005e15b884f0d0a102c2158017103e16742e0805d108a229411e883a80bb1a14205842b002e207c2ce863300ba464c41c405d8c66464443f401780ba006400b801d08be0ee240fc2b7109e0bbc3b483190816207c42288110f7a02942f99110903f0dcc2e082ef0ed20c64340840b0b3a1bf431993f72cf2485c1658657107e211c9d788408d0b00f434280bd103e0d5c82c481f90fe102c2ce82b710aa20f442746858dfa207c34285c11086102c2ce864f242d207e3198637103d1a16421840b0b3a1bf415b884d10b618dc22f8861231e1a143ec88632056193c86085bf10b2217c8e395e310b9210e15b918688171bf4441840b110d20f612093a090770ddc6b3481f90da117c43945278b46149a3fec54b19fa33ca293c03d007e149a3d7c805022a21aa392c84904ba211238fc03f1f161a447bc4361a096459c82043078b42449215bc361110e0adc18386fd8c9e48cc4454307860e1c7c392806b00d20cac18d86fd0d863f3a392d18110691c7e37e830729560d761ae88368dfb0c1c8c08848860f224437e830700d601a438f82f90656077c01e872506363cfa392c03d06363d0a38fc88310ce02f49bf471184ba223237ec89104ba22348c088370dfa0adc38886f510fe1ff41b7823f2ab2222a388c3b700d601a41948867007a00fc0ef86af1e811bf61b088868de3123c80543618e3e1c4405e86fd0de20964161806900d60cac1b086af007600fc7ce8d45085e3e7a38fc711017a184c378825905860d9c1288019002e47c49ed83528e230adc388871f11165904444471f85862242388c03f08fe133425246f185861bf415b87112302117c01f8849108a18ac86f91cf107a5904420847f099a578c2528847017a15343784711a302210a37ec40b11051bd617787648de31f843d188372552219a297c1df2c35102e272918c856f0adc205889888bf00f401f86450a55102e205881f007e4cec956860b0c32117c297452b8b4614aa371c60b09491ad67048d2f02ee3a8a2f0c59d23dd102e2f086b50306102c37146ed8322399a371d4ab23020d922f0c4e70bc11ad62f08183081621fc433836d05c618c42738891241e05643fe45e180d601a419485e1030614bc2ea86b308161afc1b18fa50d5f0c6c43345e1807e02f43b48625094d14fea868f068817102c947852f807e182c30c84a688bf13bc252440b86fe00fc205861308be1894252445f8c3613bc35a440b84a2006400b816b06a90fde7058d311d490ade15b889887eb33e470181751be50fce0a18e26856f0adc1f98019002e05c21f9c6c1110e01a403691d709b200ec44484c91dae39546b981770ff90f3e452825d114d0c1e446825d11210ade44c837f23aa1af48c0928f21fe186c3b28366855f167cae842a58c72337212ec63f25c5025604a85a7012a4d0c2d182a51d1a011c73982b7012a168c8498e6d055e343c217883b116609742898e750bc23a5215bc5a901290abe04a85a900864fcc6c242a59d1208262029600812b010c6c280471ce64d0c6118c21012a03c410482af056e031c15242098086361404a80f100e2011c7399343041a14fc29e85ea812b010c6c280471ce64d0c6118c21060e025415681d3040e4d0c0238e73041214f461180431b0a0c1c04a845b045217aa104d343008e39cc1838c230086361404a8c212c1a0ab204ac0d10052009c04a8097212a08241f44307808636140238e732686308c61082af054e0adc15682a58b2a4fa42f5421382ca0bdca6241f786ea0db4535411d8cfa1a041b1411b84da48e208cd1fd2c2d035e8028453200101f608c807d01ae07dc08e814f023600ec8ec908082374f2408d41f780020ebc2c5857d088a503c66780df17c5047608c8001075e1884307811d09e2129208ec11d19ca13b208ec11900fa00041d786170b06188431185070a1a183c08e8277062613a427884f309821acc0df81fd17ee33040fb41fd84f20d9a0fbcac315825904562411d823201f401d80d70236022c8ec931b019a185c2c1858b0afa142428584f1049e1174a7383ea82374f3c5ec80df1915046603e805918a2037c0758bd31896226c62740ad80761434285914480fb01f40728cd080fb01645dd8bcb09e62f0a02cd3cd00fa03a443a889b194d010639281208003160c2be80410bd632f4b4d8119023602b409e8035197a00046c0840b0a0e14242b18211045a01648528933023a1b640fb83f3199d07de65e80011b02331a08ec1190236010465e80011b0230fc215876b023a11c41f98c24823b046c0208c128233010408d807d81d2039c64540598b16160c22e8cbd0002598428484cd207d010665e80011b02336465e80011b02046c61d80412c5632f403e80011b0230fc215811b023230045f5811d179a061c0fb86ed0dd21cdc38681c100b211a49d6845317fd07de08d8187197a14245f68d8d2cfa2ffa08ec50d0a0e09dc65e800102322fbc60080412c561bd403e8d81187e10ac205811b007e1884311804b01164394b1390cd17e22fd408780470426050cb468bff07e653da08cc0412c56) (ReplayFast.packedGroup 6 0x5ca2d46ab802e1aaa424c01720b5211e00b9282908b005c90a4843802e46c2356c0170d59210600b91b28757005c1d5483f802e454a41ec01721d920ee00b90d69073005c8664837802e421a41ac01720f900c600b803080f7005c03d48138d0205b23dcc5c110250f162e383c48bd3005c30f82f705ea092c943440b84a21a0489682c5057a024c04b85e30f72188c2f440118b92102c88380cb0b260b04162846305ae0b641ec8011038604940da41f583ea1a62419c15d20e9207e31a91c285d700dc175473f8cea1cfa19bc657066d190e01b8642902b18d4adc425b8ad6096a409c65728f5089e05e822690231a04924480f8c6e460a3a4c5c10e91202e317954c900b107c6e047fd8d42597a24ac6390929115e2dd84568ec316643b047fb8c7a552a08bc135022d1fe628590f88fef02f492d47e9817a4912187c0bd061d0c5605e8314862302f4188464b817a192a04ac04501291f060ce93b48a3f02f428f47b78c7252ca175c2e305d51ece31690b68f5f02f4a5f47958b4e1f023c0c5c928991da605e87e8817f0dec05f45738cf215ca36fc6790dbd1d96ab795628e4b005c207823722a5045e07e81168e3f1b2c3a082e324fa15ac19747118cae1e0237ec145028619b237ac96512ba0f544b046e79f1e3c8c1ca8fba8d5f40bc9c2909a8d0b0b549f945e9854658a2242d61d237e08dc2e4841f08ba1214204925c8af30d941b38341062702f418945498aba3c52293c0f123ea033c20f82a282470614091446587f200e407481430da9117e07080e91add113634082ef275d10b606585d706fa47da205c0170bae197c1f2854920c2119410290ed2362049c26243cf852e0a547b242cd9b5236841498dbc856f120c0b5428d9c7605e46ae4285805200b40b8425d84ba3c5c1c78efc84bb0e54b1141ff827604e47e2412d8e8e44dc36787e509c215a4345406d874e507a035c017009a459201fc635238a537200cc55b0bcd005e15b884f002e00fc43f4017802e00641b5862b0eca0b84a44960680d31cb43f0868a807f1bd400c403d8b26112200cc01910cd00ee2d4908a80330f3c0358069065601ac03680190a1e04b400c831b007a00fc3608fd0803300f401f80192652006418d85c7007600fc36091151f72353c458842f1f85006618d806b00da1b049d88019025b158c00ec65b2cd50066716803f1f7201a400c801d00da117c29384d907d63f24247812d1cfa22f200bc0171121035e34b85b306bd02a606b8dc2802f1c4405482b7002e219442f862d03fe0b0c9d8885710b6217428e84770992196c66e854d10c502a63618017056e01a4035806d050a5a4c0ff82c325360cac12e88b5115a21ac05493b106361364aa088ae84bb01ac03486c3056e0a14b49929b06560b0c00b803f00da097440a880b0ff24ec41db831b09b23ec4407425d8d860adc142969319ca0b0c2d28017007600f4166825d118e228c2e3835b051a422a12ec06b00d24a6c195825d007e01b41db83cf0a3a182c32d92bb0ac62b84357854d1f6d0f3e00b8898859b166436182b7050a5a4c94d82c30c5a140c034803f00da0dac16688bf076e0f3c9d8887109b2232c08a84c91c910f3e00b887b2b1a54f2166c241002e55641dc88c70b7a48a446142858d860974035806d050a0b2c2d282cd0ac617142f643b98cf215e21aec31b26710b3600b85e922ee171c425429b8d8648a2142c6c304ba01ac036828509ce13a414d85a5059a171c2f492290ac50b3600b88b5076e231a14dc6c3007e3e32142c6c300d200fc03585a503fe0b0c34b80bd06563e2c7b8831b10d60edc43641ff89d24632054c7af1159021e05e905880cf0b8c9894017802e22441dc83730b820a1432795a90fde1ccc89a87f30da21fac3a082cd04b20adcb4982cb002e00ec12e806710e652ac1ac8811079e0e6ca90835d0ea2036c71f8cf480cf0ee41b985c1050a193cad487ef0e6644d4281859b0f66021c2d2823d05960a6c3f986d10e5a0b3412c82b72d2601a4033806b00da0e6c131826101b602a470d94ab02f21fea054c03d007e01ac036835d08163e3479e842d1f3202a40ff86e68817104c01d803f0d221134402842d0e3d0d760bc8e1d1c3d0b3614295b107710a161dc8017059a0d742d294ab0d0a102c14293d3058e092c41b440b859a005c1dc835d2956169415b8725106a18b4327969308151a1616683b929561a143fb88348d0b0b3414294ab103e0b1c1dc82cd29561abc3db435d90920a142d482c727a652ac12588772d42229a166c01706ba21242d483b9002e00ec01e864f059a229c1258357051221dc1b995a9058e0c6c3ca42cd8c9e0ee42e08017007600f401f837704824c4c3529319259e17e417082e30f921fac43b8741249e1da419988d110260c640ac8397073219ac16681751c7e1ff21aec35d0d0a1b0c1ad83b90dfa0b1c419883790d2193c18d83730f2a4b3a419c3b90fee207e1dc82410b8220ca37ec5a50772170401d803d051245dc11d854b0dfa207c419c7f90c9e5204438481f87721fde171864f26251bf61dc8017079e21a4327862d063652bc335468587720adcb4980170e4a0d7441a863b0b4a193c205c31b2b521fb43c5866b0ece152c42385c52bc90ee615b884e84cb045494c405d86ee20f200bc6fd002e117c4434017802e))) (q (q (ReplayFast.packedGroup 6 0x38c06c428d851a3c2a0a9c7a902a60c423d4c3110f520c52601c1a518b9190669b8c03185637fa06bc0d70c820d8a06bc0d706c533c61c086b70d72186c95b4c99993205d40b98cf699d73b6c72c81771aed30b66168f2902f233aa676c84b062933ae686818b19d933a607280eb01be33aa667cccf1e19112e22385b123f2112c21083cc99bb16d4139859499b73bbc1c88f768e4f1c9cb4a428b8b6a0a2a615c1791a4511b62368c2a8273037409c4cd985524142067c025019d326e30d810e98ff09e4a7a43f799360fda1e7ce591e6205cc76d42cd879e0b3463f8f8499af564c1b24cd39db206147484c5382d620f46294cd19cca065c6c94ccf9abe05e471e4c37a7e6174c230933d084e02da612cc251bad04e609c800c807b160401e443dacc210f2339d39f0ce630da0eac3d703aa0c4a11cc2392661325e64b8f08992332446fe81791a41332e12b80d0981b0e3c77348ab869a22ac6064cc9867a0d9263fc2991ea9313e33f810d18fe53ba618cc31189d331e425831098d7174ca5a8c6a997f01e465f4cc585e20c4a65fc07509b132f671281791a8d32e61c98faa994f09ec7554c9b9a3a37e40ba8d02993334540bc8df0992f356c0bc8e38992305cc0ba8d06991f386c1ca8e20991708dc5e443cf879e0b32644c0af016250fa643c08d056d3216086833d2b8d09f6136827d0b2931fe1c0816a98f750fc05a4c799c1e34d40bb8ea898eb101c1f64673872a0e4c7d446718ce217cc3394c71a82206d2637cc6f071e0e547894c6f9f0e0e447764c6d93220dbc4d14281850250d2466c13d1199318e02480470086367a070c0e118c50836108820d183131ae1f5964e81c3039c0704c6381c203ac0718d2c98c306347214c5d88c6101c6264c5381261182548c581152131362e98c4988c2311e231842507d511b6073846c985730ac2364c43830a06347654c2b81d630aa61fc21d044a3cea1f9cbe107e52f260258bc881b303640728da6987708bc11a830c81c330ec07080e91a8130ee69280e51dd130e661c8c3b01ca037c6744c3b9a5a03646c84c3981c203a406d8cec986f3dbc1c88f82986b012c076807a88db4c042368da6985f08bc11a8312985b381c6f2818b1af5308e09e8c22985703746c84c2780a2101403d4c2583163a52611c141026a398a377c137028a379a232c6ef08c930862d39120983f1ed496a9326983b15f42c584489833306460e8223042a3d7260ecc191ea608647ba4c19842e08941108f56982f053442e4c13854e30461148206981b49cc018437b93260dec5274c0b814a4b0a1facd1707e9003614a800c980705d40b98d088ddb2ffc37681851b092ffe75386ed1b292fe6b0c8bf917fe0bc417982e10c260b0c361920b1002239448289090b4a08fc197890d0e8e40c436788d72316241caf385c922f220f46e0845d220e546c11b883497ff0bbc4818bff0c36300c956836b11e516ee2dd937a980f0e8c84c4c0386de24525ffcbf906da235a5fcc2ef12050eb641d83ad00612fd623c91f322b92fc611f859f24c20cba5f7c63d25812fb61ad90c697d711e426e44cf88fe133c2524be78d7a4a6a138c27117c707440f84be1828205140a38e008133024c04c82c097bf1484a2c93fc8e230b8c31b871097b70edc5054bd9a446492a376c1870dd92eae5d586cd16dd0cde0ae833697af37d474e81791a312f567888e4102e63b22465c8cb13fd07560ea820a97a73fbc7204bd18afa1a5a5e7c8e113652c5632a86571629073620a81cc979b52dc42c4bcb82ee05d47024bc981e201ea5e3cbc719fe03a46784bc781ca03847034bc39aea3b640bb8e56809f013c116807a9783396c0b98f34977f18e431e8ad0917b22f477f4bbd9ab238dc0bc8f0697773f6c71b848f1fc92ee6520837b1301232e4658a10958b00140eb4a6b82ba410a47ad405280e05c2468ce5f0316362a1dcc23f0b420ee2465c37713d51a7e05e82ef06b21a7a463c1bd2c99230e3279642917f3d2c7cd82fb1c5d22f695f8e2e9173152cb2148b7a1260c4a45ac36f21d522ce90f877091630ebc00048af8d864eaa456c375274a056c861870291570bdc0b2834e915318b43ab878b0a2e19ac0ec8319061d229e71b82fb1e9d0a9626482a48c1318f41718608914b08fc92048a3846608e418946eb8b721f722fdc557284d07a612481e8818316942e386bd0bcd0106074866d0cd21bf48a34013847a105c9ef85a10e5e17ea007d2c9022a55aa006c21500261bac060800d001e010244dc377259d2266117830e912f05743a843318c0e0cc2448d5572a1522368cc93d52a25222e0ae95b69113105c9d391ce910f057443f48838cfa171487b487fa0e2558243dd055018514ee29d83d680d31674034904490ef1684396875f014a418a3ccc6790f3121d621083ac90e700cc01b8039006a3854679843f1c2521ae2ce886a8fbb0dbc86087eb0e821b2c34485f90fb9218e01b803510c521c61c090fa90db070c0e2807a90d700cc01c92c290d300dc01c863b0a31219e1be801090cb1a2c855915c90c71dd439d956d0c0e0c02430c20d041e01e401783e8802f005c65f485f802e5ab242ec017285d216e00b913a90b3005cb074857802e4a1a1e0c0170781215600b8e22849f005c12743e3802e0f8a427c0172a09213600b944e9097) (ReplayFast.packedGroup 6 0x18ac33446a996422bd40ae847925161a2a302c37314990cce0ae8888825b11e40ae812d0665180e30186c1267643ec3028ae3162e0da452e82411dcd181636090fb06d24cec3028adb0d1b2954315824111162c42302c6c121f60da4b35861724524cec2e3867f0c0a1a345708ad722ba1e4c36787ad0fc61eec8c78adf0a96573a346c47902ba1a3420c88330ad6138a346c15d10fe2942302cadd15f618ac52b868d15da169cb0b911521424cfca7846038c062cb45718b1f02ba2f645c385bf0a87106491185430d51180e75586050c063bbcb1f8ad69d573aac5908ed70f870574469836f025a1f0c85583309daf2bec76b8b108c0b2d645a98ee11689180e7748b3e8bfb180c2fe86050aea1382777cd7b16791f6e36987da9ddb19ec171863d260d3ba6b1c94cc9daf195c76b4ecb85c63b2a773cb1f160211e40ae952e9dc3457476dc6cf0fc64b1a0afd05f06d656740af4eab8c563aaa76bc5bf0fb93a7623c815d1d3a3a62765c115229d3abeb08903f0d593aae8e6833486630cc4aa8433582ba520c34387d90f1a057426f84dd0aee181c19a4ea9858e36123dfc4750f7d3a7617186310aeb19ec2ba4e9982ba49b269fc4792bc1349e2a5961c99331704120948091633264693444181721d6422184410b4e024422244eb8b4a19f463f80b304f213ac8dc80911c7222c42224c9d993a1902346c5670d19303612895d8917b34fc60688bc9d2b18ac749c47911113a36102883c9d130dac27147bf8c7a1efa742c36319fd3a0e2e582d5297932761fb869107e9323e64781731939004e009903a9ce70d6c9704be9819639ca101c20326c1003e171800f09111aa61b78be90d5139f6ad495ad27bd39d616d88f49ce7175c16892969cdb0dbcacc4d7d85b6367c5e48d7c97af519c07a931f299e367a453c8a71f492f2e5eb8bcb1a5605cc67d4e4f843e45aa724c36306ca0bc40f3831297832f0476e4e019c923c1a693ce011a4e05dc74c4d6d9ada393c0bc8f28981b0e4c6064c7198e206ca733cdbb1f4a3a047bf81391ec5161e2bf85870bcd362e2c784609aa33b0471781771aa130fe731913e844730fc1118f4704363dd2621cd8b18863c4a724cfa5072a3dfa692cd251f81319e2d292fc8c1f1bbc6118e08862f183c3108c670001088e1118316983b00041d78c1c99f300d40198cf89bc315842af807a9b7f15fc2c385ea9b17310c724418f9db23a440c98ffa828f04ec0a081471bc106260c78189254d063e765818f1b15310e6df8c431cbd398e2c085890bd5363e02480431b1d303677f8c0d1de1327664e8eae9b7f06240c28e849b073ffc0c68e96831736fc742818b1e2533466c18cd12a1d39669a781f29cab09f49f94e499d4e064c7334d999b3239b40c58ee097c74f045f194909c830824a98903e9c7b195c4854e39ac3e4efa712c62b2565388e327936d0cd5387e316866a9c3b4e042f547bf85c61efa70dc48d1591384e4d489af076e2692452c59f11492fc63a086cb17e1383eb4b87ee9c0f08bc9404e05a8ae544c2c4826d297937f60b294fd03ce215a6fdc5a921dd37e62bf85870bd937d69f980b7012211826f5ce5b1af205e479a4de79dba35e40bb8e5a9ac7390476481771ac534161b990a92b5132e665c8e0d1a6605dc7534cb9997237ec0ba8d04997305e40b98d1e8ecb1d9465c8ef88e3b373438e4de58c9e0dbc17195fb2069375e2e394bc9bab3a44ac18ed89b7b0824a9890a499731d9465c958e9b07360c0c6818b1b79360e741818f1b0531866308dea9b9b103c2f74a9786362a5a227c5a7089d370e025805108c537066cf83669b5311dc89e489182ba22426d3c4170649368e16b82d900f536861b28d9f85b60b7403d4d9b8702584a40ac597102925be1b7837312dd364e2e4952708b936460da833d035d36162d3959e889f113c2f64d8187be1ab26bec04d035d35ee86d90dd0d1135be6b78e2c9aef0f7c0184d738846034214bc2a105561652149cf6705260a5c6d14d699c8e35a40bb8ecc9adf05e46a74bff82e63892468c83d2a851bb637688d117fd359e20f91aa862f087c1128c19062e3ce2091c101024534be8b1846298b734bc62d4d5fac8e3cd22f4c6230bd10fce09e83f28ddb055c3764d5b8d423ef26a0c09b02e134e62e48dc090c718f44314123826e048a69bc13526b130fe1108c3e8ddf04f43774bdf84662f7a441c50911051ab62e491da8a4716842914347868e1ab2001c13b0005215601588549a6b0de49084d318c6e4b32697ccb703123102169cc0905a6315a696cd1902d934961ca8f9283ef0dc40fb4cdda7fe3372391c36d0e45345e07380e91f212f463078bd099b7396c68b8fce90f735dc72c8dd51d2621ec3da425d84ba336c7c44d238a7a21822c5c58b0b061182690c40707d1347625b81b49a331a049444d1785f63d4268ac6170c2a337666e87589a1f107ca1f4d0d8b26075c41e4d079ffe3f3c1c78f969a070dcc5274c6f84fe41e403881f2857331bc7b98fad07263bea158c3af00020ae4158844085a705cc61e42d185a60b4403d4cff9c6a3c140b98ec299fb3b6472b81731e5d2f160bc8bc499df35f467781771b1133d601381d30f89334e6698f2e99e73cd476e81851d2d3366a7888da98570d941b1827f062530966128f328f5333648ea905081b3)) (q (ReplayFast.packedGroup 6 0x1db438486fb095e060409b8120895b169423b8b2f241a45a45a0868d0f2111d608c8b472c7e2cea08ccb4f167e193c33e8b4908ea169436184ad09d2431c8fc8bd10f2a2d54264864915c2171408c44ad88ea2ccc31784c9237a1fb43ba878b092219a41d783b70a9647845aa44198832105c597400f80ba003c35f933b058612b42ba84e302ba11dcabe8797226e147487d864d06d20cdc44b8891048229045f389ea89c71afc914851d0c1658b433d8a57163a138c57682410b8614145f38415141216842fad38b27bd15d6583815d21f60da420c8a53160a0904a3f44ad8d7e4cec57b8afb095a1474305937e89c719ec54e8b1d0e922c42256ca512ab62b9a007c05d0a86003c25686c32536582c2718b0f16420574abe87930f2e1cb438491371e1e2bd2271cb89171a28a45b1815d294e34fa256c00f09c62c1457c86c32536582c32784ad146256bc5b544e3801e195c271857508ea39b4361929b0b7e02f41b795df0fde1fb43f587750f161d04ace85f52a2e1694405908917b517d6361960b15d915d62df82f90d86582c1b795df0fde1fac86c87411d325674301951716cd138e1b784e2895b11dc73640698b4a1b0c34b400f80d24bcc0078b8917322ea456596090ae655f408a87910eea1cec24986650ff5003e35484ad0aea0574abe87910f2e1cec3849137001e2a822bacacf05c61ec2034c0690bea15d470d957d0f7f1b3c3f894cc8d3b1e5c89b87090f221cec00745758b7e1a7219bc2e30c7a15d2034c65700d20cdc23a8a9d1cda1efa19bcab51586057e2df815e80d301a424683368def30148a7433785c61f4c36183370b7e0dbc18d8631208e388c37b8a2c8fa70cdc5be47bf97b22ae23d8c31b0fa64b223a4c5051d951aa65638b9d092e2e0234ec15f172917d65bd8ab70d522e0a2a1c2c300b9057e0ae854280d30b0c034815f14fa2a2c53f86c32afa05743c987910f2e1cb439d8709226e003c525929b2c1627ccaaf8a7282bf294c0af85f52446462a2fecbd9148d17d61b785f482bf2a0453c836f0d86195c2df95df0fde1fac3a087bf2b3a2924b05929b14de545c4f7406985860904034869d0d86057c27491df095a0dac44887b1159d12b65c487491719057e361869d0bfa12b4aad87b102be58123d8c1150c7a54f22fec5fd16c51d2655f86530ae51a765c08b99173a3a643cb91372aca2e72034c2c300d213a4361869d23be47e41af879504f2585c2f785c529e610342b18cbf09ed1aa6327857280d30b0c3618377048201a435488910e922dac24695ab1592168494d8a3082bf4f7c2d0815f0e511d261bb86572bbe05bc03387eb0e8256741bb95df0fde17045769517153a4a6c50446a980d20ddc12086a909c705bc57d406986ee090403487b116ca2e5420a815d0e92138a3d8c3770cae05bc0338b671cfa180a354cb832ab22d82034c37716fa01a45bd468d8eea1e2c31f90888c072b0c94d8a2c8bfb2e34aad8b808beb29dc0b78a78895b09045b18b7316de057423c84191d11125e3298e9c825b17d42fe405d8c06017434684ad0ba619fc350812d16960c246ad87fd092d12b602e868d0c062d7425694fb166e2d445ab847922d21b3c3f89159257912b602e868d16a22d7432b860314d212b45a584750d521ab41e984c920d656a2354ca6916ba0dcc5a884ad1696170459b8b570cae479a256cb510cae2d5c23c84ad2b521fac86c9169166e139435444ad96ae11e432b85cf06e656a43f687eb0efe43648b48b3709ca465c8ed83d3095a131c27c81a51ff51a363d886030ba619fc3ed801d0d8259ac24bc68d0c2e125c27647db8c061ec4096c5d3003a1b04a04812d034a1184231806d0b0d04b636094091b8604b42e984ff09aa135c62e940f03560fd41b28da129791ec602e87b08f771724a3c940f1b151ee6a0582888f632cb458f915902de2c5a19bc36f066d1cd61eb922e8d531ab481f8c2080d305743dc405d8c06017433f85d30d8259ac99d90fb2452193430b84970d1a13b4034862b0d121f843ef878b0d511c4626381b909fd1aa63968ae10a0a370c5268add15aa16f49ef859d0f3227fc11d85a90f7637ec8bc91a100da118a346c6c10acf48a487d84f7180613f224bc6ad083e4664a2b91bf207e395401e40698d8243ecb35864d24524cec2e9812d06d21a341b48dc30cea01a42ce90390ace1f843ef87d90e5a1e2c3c68d3f14ae2c7412093df0b7a28243d887bb08264684230412d8ba619fc99e84e5100a476c6e180c91a1e0ebc1df903f0002196c39a81a5035613e424b884b1d0901a6527824106d604b4576405d80ba01a45724523a4d61f82034c05d00d2180a199c3091a4e40ca034c06929f62c6457a859d0d5101a6590888714bd017602e8adb2c822b7202ec6031b8601a402e8333170e2952199c36f02de295c3f38b0680bb370c02e8069819653ec883846300d22bac469862b06662c42034c65706de1c443ed84130b921f745768a9d0ae215942dc9039109a2c743f087df0ebe1cb443f8365141202940348523086a2c6c28988a890ff0b54a34922f2a62014a02ec87f06de3aac0b791051636165c02e8a569d570dbc3ed8a5700ba16745764b87848217043f3864f29022e5243fc8330f862a02419c24106ee170435287d9258d1eee26384d509ae1eec6cf94a48f77) (ReplayFast.packedGroup 6 0x2eac5654027816e02e463f95b50052009c03980710bde1714a69856286671b0c20e40d981b233a46a3430394762b3c5b983031739046602e841d0d8604841998119038a130e2d285c92bce130c2f3411980ba1074361833300ba107409086c30b4a172416195e70bce13fc08c951b046e103c42c41218d860d6c89892df17da4fd40cf8119024117f66a2948d1de117d61848b9c883b005c20e853780ba106e1c083eb8d8250221f0d1a7147e2ed45db8b7915260f6e20b823d8b42141411e85bd0be9005e02e841d0076005c05e8dc308360f6c596853714ba084c06590bb085a0b5c8838463084a20f410283eb00ee4f240ea43db88e6172420f85a70d5a530c7579611183a0f8427283db079a54c4a6c86088a6f170429b864f1cfa2bca29bca391466591450f44738b924fcc8cc8df4837f02945b940178076107402e8017037e193c6e1841b066611cc29b8a572c82295229bd5a925ba1facb4f8a0a88e7172428393eb0b464e442b0855f20e61824a8d8c8b188d06fe00b841d00ba06fc199c0cb085a441c23190970b0d06fe02e841d0076370c20d860316324a743ef878b0fc21cb419984e2802f017401d82ef083a06fc6e1841b0bfa005c10980cb085a5314883846303f6055c209883d07a6081433087e908e61924504879f0fc21eb429b8b1c8bfb017420e803b037e193c2fe8dc30836295c32792dd1411106e779885f083506fe02e803b05de10740df83091b86180c109842d298a441c0ab8413107a081433087e908e62c84324d3a7258d180e02e81bf1b86106c508879f0fc21cb42718649161d106e2e4868104960d5c77985a9218a37f201dc41b083a0174346864f0c062c5c54f832314ba327c54f85c906462c7c23c95a90fd643647d284db06ce104c01d468d88362cb2324c5c90b4e466427290c527e654b2301cdc3042610b430186488cf70c6c54e460988c2422c87945fba516352a20dc5fb083a0174324860908362c542fed6410bf9106e54e8649083619961b98a5688372c7420d90ea8c930df4a6490bb085a0d9c16b903723e1182602e841d0bf606fc3048b210b922c64550847929be19d431b92710fbe19241b48b2b2a6e0b84a368af50cb3055c4444649a4e21f9436887df0f161f843968397058e2cac32c84e3294a590a304c5c923323abc86293f28bf7107402e8dc30bf6084c21686039d1a441a2fdc05d083a17ec3018b188bfb18ac2fe46038c56193c2fed58b14a917ee2fd96412c7259bc52b45fb8646370ca6f8b211d6211e4a6f85cf0a121a0412590c50b5217a46fd8af50c56194c96388890fbe1f940ab878b0da251b433583690a960e5c1638dbe8b8715d402e441d80ba10742bac3810a871b0487d453da1aa410a29cc4e509f9138e5088a5f27be2bd2257c2d50b96585a20ec4af09c6107228ec3732245138e25784e316063b8458c44e3895e35ecb208af8895f2c7c5908ee915f510765968b012c7e2c5a20dd3050fd50ee61848b8080bb0174007801b066f12bc02e800f066e107433e83b90586106c06585d71bea1694af3917908c6370c883858b05b20b5c036840910da14e427f84fd182e415ca7786931779106e2d2841a895f1b0c02e441d8b6610745a9864f0d864a6c55395e914ca56a43f691790f1622e220ec5b30d864a6c856841d15521f445a6441d8b6642b408c95e90b664a6c32790ad19ca19f48bc84af0b9251e4a84901f1af21074217900e883b2cc45518a610992340c96792e920690cde007805d066e006e00d86bf26761694161841babce45e408c84c280371afc2e986b30c16185c30c861b0d7248a433e85b3256a579c8bc8dc3003609d4653806d1a1a118c0d5969c866f003c02e841b066e1b0c16195e7058e10745cc84e3077228d42448b6e89c718bc94d82d515960d74541441d8d86579c163841b083a0ee457a84891421107636195e7037e19f416a841d095f13a4702441da536106c20e86530ae612b6559955b1495122611f951d0e5211d63c6905f0fa910762d990ad25362b1c20d815d16d234fc3cb91372976122219bc05d001e106c0ae841d091611dc2d286c32bce45e411b8119066e11d41dc82df220e104c27087930f2e2bac3968709226e557c5034475abce1b0c3278573193211d219bc48b0d861694af3811922f208dc6e1847702ba195c3d087910d9e0cdc3bf87f1113611d416f80cb08c60f4c20490af10da25ea23ad29b05aa17f220ec05d001e106c1618bd916090ee6b05835f218d04b620b812d0771106e590841b091619f42d285c90d86579c8bc8dc3046e107408c82df019653ec88384630b1637d42c9806d07b614e429e886d292213f414686410d26321220ec6c30b4a45e42a595e725360b5470d865706de1824524862f099219a412085c10d4a1f2220dc2c3160d0c0e3668bb082434c7c1464119a7c24e1a007c05d001e046435f922915c22b741618ad915ae2b6c32c83d509922fd208cc00f00ba150c08c8b4516a62d343618b5923161e443ba877f2532202c8a58115075e0f545548ae1017a582c2fd8b39241a2d6a08cc543001e017408c847502422cf4173c7bf23150b9631f83030a55048602e800f0a86046423a81832c7e19dc450889f0d8618bc26484ad09d2582c8fc8aa50f2a045404f8da925321bdc20e841b0ee21dec17282e70d8e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18543bd4009864605542048051011a169c215825901620a0443f940b00f6013c14287c5042215747bf824707d211443fe832302760d2c7cf873d00110d2e1c394df0c0a0e5477f4271887e169c039807100be497422182710cbe0d2ca77424f89e632e427784f309ca1b0c1f9843b087e17642d38693004e093c026812708d204741b386f1015e20e2234c32306660bb65dd80d8849f06bc0d8804b01164fcc076824f0502422ca068d150a1a2122127c4bf070e4c2c123824f05da226a138c27126910fce27984691b0a169c01383f30d8613bc7a48e630b96171433986ef0b5e12fc0d4889f214e449a339c42b087e4f1c1fe8323214e2184236813f041a21cc25f88450352016c39b84710ce50d2e1a5884087e711a42d383f30d863d2473190a7224e0fd22d7cd850b4e50f485243f39b0a169c2f585cb278e11b42e2843f08d210ac27781af07fa4d4c992886110e6083409f88450db21dac2388d2507e511a627984690b5e1fee0d4874986460ae2325c3231c0116be2d388a119721a4c3618f490b06161423480270646398c2728127009a361421f93c70eda06cc3a4836704fe0ce405785af03ae00c4421864b0ff511a62d384691143172c2f5446989e6009ca928d85030611a436184ef097e429437793c7036a0c8ca9d8e6688d3169c6c28027035e4f1c23484ef097d227e19188bc913718542ca4887910e398ca3487c5211e1714ab942818d020a04a4e42bb857657dc9f940dd81ba03ac6da4887a40a4c9467a42819b2e0a0243fcbfb10e62ff414048759a76385c0bc8ee290b31a04a9946ef8b4e36fc224413b8dde04ea3d8c6b70cce17f2378c27305061652308c48705ee043a01dce351f463d3401d460f9b8635dc23143df9f463df41108fd91c6a3df46dc8fe31fc200d40a080eb00861822064c3df01920ab41248804869f0d3c60388aa8ab3182c30884c084cb355c1328ec2888f395c378902083ff111c41d8c88827339746c48eb302723ab2080ce791f7e3aec7148fc5008a07fc3da8101006a0ffc8b086f929c242943aa8c2729b20844a398f708a7b1a4c33d94df152e0b9c06cc31b1531000ea708e7901b23f140228002878319eca6f853d152d07960289417080a0e8c61390a5079a0f042ac81e5286d04ee611860f0276377238dc1272a910ff638d87b120320ff480143f387e63bd2422c049008619246e386671b951b8e23f86e32205202e68881791bd91f9e3f38d0102ea37da3f3c17902e6346a3e9c7d31e4a0fec78c47d387fe0fe478d471b87fe1f4a235ceb717fe3bd21f9cf250cce3caa09fc3f317c204fa234d0a50fce112403991ac801311a4235876b008e0114004871b1cd6377c9b58e6e900b210c4248c9b00611ff607580e71e011bee37d8e608ff712e443a47e7a9aa35cc22447db81ea0aaca7f477b811a1dea09fc13f1ded050e5628288827f04fc0a18e088fa70fe420090088fa34c9485390b88f630fec20190068d8f1b1c7bd477f806a00e472546b78d6e3c0a3bdd34f108a049c0b847779dfe3b040b98e2e8ee70c24587476da78e57e23a4cc8f2b2d04f609e8e0302823c0a39ec3ff07f23f5a09ec145027a38ca37dcde302f2342a363cfa11cfe36dc09c8f5e83e308cc0f8460586de181235bce3302f23552349d3b1004d192602480431b5d18f677b8e2702f23522304c3ff0015180e02380431b391076266910086673ad471081731de100ee7ec8f611489009e01d802710e20172181cfe509563a02172cec51c6e05dc6ac411b81ea046c221426582ee38d2090c60b0d6d0466678805c8077009c35f841c804f00ec1998027218e4fd419b81190242419c13282e506050996199802727ea431c83383370232048413285a50d32184cb1086030c122adc5568ac10b7e58ca304d63f15562ad49068aba8c071a4c6ae42658666009c9fa90c720ce0cdc08c81210b4a1a6430996210c0609943048d5d014a2d841738b648c132dac31e8b0684cb195c132963f08f21b1c57b42658cae2c1c32485bf04ca1dcc35146038c12180a20ac41504791bde18d864f1a091a6e327831b05c60dbc9cb93328a3b0dcc28e902d259d035e06b869a8d530764a2f46a5a99e172412590c510be307413c95d48d2b18ac9d14693955e02944fd468d9f2e3db47e78dd902723a5a0dfc1bf1475009e199802720491826304868c8c7b1b345d2460393f6289c5168a310c7a193c264831b24de5332172c2e50d262c3c35486028d2728d45178a21241a282a172cb8f157e2d8c51486cd1701009e20e805d0666046409084e909ce1a5434980270d4a0b9437b963f299a1fac86c918b160918262df963f0c111bde37d873d0e922dac37b8ac88e93195c26491bd0fde1fb43af87750f16422481a8aaf159a1054183473d96ce02946bc46fb93f628b43e88a3085cb1a941728b0f16321aa68ae87910eea4a6408a8aa085cb4bcc51d8acf17522dcc5ce83030992045418d92f7082a02942d084930eee1dec3af873d086a0ebc17246a59606192434686a50d522d8455b86f7814a045468446a988ee195c3548aab0d8f045445992988d53195c20b902f0f261e443af87750f160c1c2649089206a2aea352cab516be029418d83231a9d1a3650c8a2313ee289420b8631099204546d4464995722df43e88b828c13286cb198a2a8c07) (ReplayFast.packedGroup 6 0x12fc14983670506000c0c194bd0bde0bd483985cb1a461a321cac0031fd50d3e125923885333f9c71d8fdd091e0362149c0031fd9075e6b78efc80ab0a4c02a953b0006097202ac299004e000c149836306ce33f465c82f503660ce413f82f503660df42d48127009a092c27f811d099a12cc02a81d709da10fc04e83ac85330a4c1b18d910362000c14c8cb885eb4fcca0784af237e4f1a176cebf1df90a66b54940e8527000c7c042819c62354c0bc8f0084d711fc2ac9269097d088e309847f2bd64262107c7e70d6907c66488c7883cb170414e41d385263e247ac82991b55072626684fe818b585c2e28143018900ee01d8206828716048bf411d8bda17bc2e295ca818b17bc2d481c9089d00ee2a4820e80070c8c0138003007613d40e9819b097e01442f185dd03ca031408e816502ce0d0442f834310b20e9c01886c30bc60d9c0e182d504ea3704aed8142823b1b0c1b140c5804e000c01d84f503a6066c08e81e5018a12fc2ee8fa30a7a0364a8983d928763f620f2c027000600ec27a81d303360474062819d01ee519c98f8279233214f47d1411d89e600ee01d81d30006009c08e95190d8613e4a9d84d109a6536c6e0411d8076074c001946704f23fa201dc02703e20494093804d09de1b0c01d81d30006178c2f285dd03ca04741b18dc106ce09d413581670682217caed82d52116050c42b8031107654441d3841083e313bc01384bf0d86074c00185e30bba05540f28051023a0d8c6e083671b22217c1ec82d521410796277803b000617943d88c968077074c00185e30bba009c27781e5009a2e4c140803a83cb074c00180f5004e1a4c2ee946705b6178c277827902ae12fc0288155050201ec01d83d90696324a0e9c1d303ca2f0a0e9c00303e207942f186930446068c36181fd05da32b40e942ed85aa4b847d180dd1fa5088e013800303ca07c427a80f70d86070c0fe82ed1956088a176c4bf018a0b6c61382ed1f45088e2f18ca91c7107c667e81e589e632e40018693004e0404026812503ca06cc05793f3281e367c1ec86ac83cb000c2f185dd0d860794340803b03fa30c20f2c0030bc61a4c1c3836305aa30c40e9ccaf1c7100ee07a803a8203415c0d881af015e4fcca0786a5070d037630294de815f1a149e3403b823653fa006c1d324f5000e3618002801310e4a8840038012009c254818300760034080819f033a066c057836706c60d0c2d4828902ca059c3e884f50386071419180c5097e1564a05946f183214f40f283fd000502be01d810103360034004802709ea0c8c06284bf1f4614f406c951307b24c747ec400d80760024013808d020206740cd9443283603cc8cc84f5038657b425f855900a200341b18341068609fc0b280af03ca00bc0eb94f328e23d22006c03b0202510c2d4802703360674a0d919901e602340cf9141110e0c8caf684f503063dfc29e86c71eb603746d68e77028e0032080c03b0012192ca9d83230ec903162ac9262809f4814aae820e8077002401380c500760d9c2d481f109ea070c0e2804f009a049c0d1946d23fe184c20e85e921322f0c1b380af1b7a0c8c22380d91f9502be05781e503fd013e0048bc3004e031401d836703e213d40e181c50c2212fc02885a904fe04042e485e907b251a4a36804f034a3434230410180760d9c013800903e213d42ac81c3038a498c25f83230b5212a40c1853d020107c60048cfc80770314004802709520c8c67f84f5007601340d081a3069e0f7a01dd3572b12009c25f855900a2088c30d86190cbe51b41a9820f034a16242c9824b1cc611840f890a5094200ea111c4c10ab21894423413982723aea062c3631fd2002636182230012009c27684f309de0c8c1ca84290b92370caf180c50876049c09281a7035251bc23084632b02502cae58d41107a0bd4686443b897e1b8c0aa8c270412168c9dc4429804e0024111832309e613b4af681a905710fce01a803319ed0f061ff84cb229211ba1cac4ed08fe13bc27994c12796503c98f828100e601c40378317072a1724a3795e3179a11842b18645094a50a49968363068212e46c843958ff657b21a5d4df0c9e0f02111c4f319720fcc3488363004e1a4c004811d281e13cc0d9837d0672364409384ef06ce09fc14193cb09da0c5c11185d927fe1bc41a595e32b9634321a5c31708fe0d2c21483a70979088e00483f30d2213b4245802706c61a4c19184f309de503c09f81b306fa11b41b3827f050612a4a3794690a4a171411183951b7a21841fe84670876180c0058468887719eca6f8a971af62a7a1cac02707e61a44349800906460d9c13f828309da1494111940f28de11fc24584f309de12a425e864d087601240218d8f0c920e546d2443b864604fc236843b088611aa234cef71d7205cc71344439ee636c47dd8f45006e1b6a21dc323027e2a5c1e08d7f202200d40b98f2100150fce279864a8697182c30a84a5251a4ffca88908b29320e1a127c6052682297a004c24f00121a44a9d84f30e91002600484f31779002612783f30bb2169c013843b087e13942778009024e2e4c191954910b209c61768fa4801313bc01386c30876093c1f985d90b4e156425f8051050209c4004836310be3372004c24f004e0fcc2ec84ef0ab212fc028828104e25104279843f08761a4c00442818d02)) (q (ReplayFast.packedGroup 6 0x631086170982188c284850b021e02b42c583ef0ede10e418b8001075e33045bd4043a7920c3a01cc46b00b2188c283850d00722e4c61880430092179413b831506422fdc23288fe8093594c2c1857d08dd010e3118b931862141c28686d704ee0c5462a8b850812010c88b821c8073111c02c8467000200e42c685070afa1424286807d064e012413385e504ee59cca33842b04b20e545fb93230852085c02d873708e231f43218c68872b188c283850d04ee0c54191426780b25a3c97596528093160c283857d0a1a1b5c13b94670bce0964311831500fa111c233858d0a12143413387cd17ee0122193c0590c2e188431185090a1630c408780ad0e4e13042c581af07de11a2133cb8500ee08dc193405988d6188c02c96352c5609e41b383f1087501661338059088e13fc23386170b061884283857d0a12142c2508b93098212bc21585eb0d82500488b941f00e60be462c8395288211c41ab873702da1c540c18017038112be977931e8943160c2be843b08df4dcc2f5443b8c46188430b85090a16043c26080ad035e1bb42c583ef0ede10ec46e446b983a0c5c2764465800231942898cb0842f085c112821918ed085e65082171901099e6e88c58843b000462f8cd518e6303c6228ca3043a1194133404380864394499405980b231440758c4a88d31dbc46e404998e6190c64140438092010c5ee446780020fe41fd8ccc888f4f6455e443b8a1614242c583ef087210ec62c444386ea31b221dc1bd138510e693f8be48853011c0228c14872b000460d8cc3199a0e54600411b81ea046ca3c44278b4a4e6220ec449285217aa208d5311c39101e03d95db04150fc661792f506250f7e11b80c0879f4c946628206875b171c101439f86ca335c17794c519950e569ad874b073d0d4620b8b76869f02f4b1d42f5a5aa34da176c5db2ca90b9665e8ef4856b2f7c0f842ab8c3e042cae342998c9e54e2149c31b13010a3632789a2850736fc28f828884f717642ef885884e316a42e38d8729fd09769f1919a84233c5c72381731d99080e2f793470bd908062f781fd8b8a158a0ebd08d07d107264558167006106de32793890cd905e64058e6881bf390c0bc8f1280070c8c00140c989a212fa02ad5e70b4a45e49c78dc3046e01540e28725106a58c202ad5e70b4a45e411b8dc3271e46ec27f84d117922f346d18d2f096a0f941c385631b22419a013c69d2a15001e2e58da32689000e02a8003004e12a40c180070192071406f81570336067c0ce94432c263f3c1a5845110f613c46e184630af615641ec869910da0d7c0b281670c1e130c2eb820081bf000c6f380c900060154003820325b103260e48007000601540648dea81bb12e423140c9a3d25302003c0550006009c2d982712c2644c40eb81c303fa001c0cd80dd0d2e406c2ac84d117d203247e640dd833a070c2d990ad2262584c27484f11b86118c1ec941717d206dc7e7400780aa000c138913103fa075c0e280272c26339433e80071f9a032494a936519d6109c05a40c981ba3ff2003d3b3038616cc85691312c26339433e84a909d213c406481a1000e118c1ec941710da2fa410881b71c5a36cc7dc8fc31f9200d40a080df05e906de06c80dd1c8e3fe42478ff281934ecc0db80c9097d07f60018055004e09c4b0991311f9e19ec1a5815d03fa2a52101c4e92049075e013800300aa16cc13891312c26339433e825d040609ec09395492b8e42f42eb81d684f70154001820323d209c401391312c2606d4ae0940f03ae42f2101c00300aa09c4898825d050a009c6f5871b036a03b4a0793c7218e482c123827923f6599c2ac840710ba080c1f4425d836619041e784e9281d075e06e81d704b909c60018027216201540018271038a06940cf81a30306379c81292df070e33942d9867d09d21f6ca7f82b50d1909c602a800304e22fb41ad92df051a59cc7c042718006009c858838700aa16cc0018ce50cfa468c1558fed23fa37aa0fec31b1f9d04061be8251227d02be2f785ed081217141f44055800602bc02a8271033604040fe8de68203040405782710346066c02a80f706a20d3c1724271815e040401380031b3601540e481570352069c27f8d2f050507260018bc08203000c07ec3631fd902be02a8003004e02bc0e180f701fa0d9c16d827b020245e46e188350e4a12fa080c05501fa0d9c13d82db004e02bc0fe80f7000657b481281c309e212fc61388350b0e5aaa07ec39500aa02bc013800309e212fc02880fd07b221b411b961d27d6082437184ec81fb009c05784f1097e57b408083f1080a009c00184a903060a647d08e771c423e7407e848f22c1040601380af09e257b425f80510ab201544368237045e14a43aa8270815f009c02a8003039202bc080816705260d9c6c882d505ba03443528a6285272ef408080270006015427f84d1271e055c8588bd705070d2c0eb4101804e000c02a90b1020232e2057c363004e000c02a80af271e13fc2688bbd01ea39d4a3340af86c6009c00181c9035e3a141fa80af011613b49c793bf0d5a0f646be41d785da075cb158fa680ab0154001902480ab0a4c1b18367004e000c02a828307be066c0e181c5049613c41d643df8506000c6f343ad897e16a43dc85ee8507015414181a30006341a17ac48f0c110a0e013805509e2) (ReplayFast.packedGroup 6 0x1b0427f428382b6522c5ab4229a9820a0a005c00b122613b4114800b0976120a233c9030dd6119a284c9050c56193c284890d21be241a284d1cf0fb240acad4886711e512ee23f84af920a128631591cf0fb240aca66912f08cd120e00589148453002c489800b04522454235c90d244e234c2354229881624540e4c4831c7a18ac23791cf0fb240acad488f3220e10b4a64821306fa42ec212883d2b8208a40e482052b9a07541b3440b881611bc2ce96851c49120e3158483299a1fac36591cf08df11bc4934483925e24b48e489228017002c00184ed017a467c00b444b8b7e112a21ecadd1af62b5a21ccd7b0872234caf0443995c22b5c875836900210ff6ad48a5c83930d340e440998c9e31b421e400b8016268404c800b08720ff4232c9951af6266a21ed0c10b7e26521fed2c70fb240ac327862b2b1613b423f85c927360ff4223836918da10f4128896c888f43ac4cf443d888e0d5221cc00b13450876328831d0aa219aa005c00b013213b410e81bd06ea2c7c0ad9258843b4b1c1ba847f0fb21e3481594a12456015e875844a80172c84276809902b6015c0058b79037a3a9c78f8f29043a05ac217808d1a65002e0ad81bd0fa6002c5b18edb2085002e0de815b091612a481c87e10fbe1f643f1875f0e761e2c3c6870710d65404821957502fa17dc2ff86071176028c8cf80bd0c8a2afc5c7831b206a044c17e81dd0015015e000815b013213b423f85c927360ff402b8b79037a30a474d8ea11d3e10bc0be8d130e06503c3dd8c7f20d2118c0c486ed28de01cc0388b5d067212ec949856280af11440ad848b095206f43e98ea31d423a7c21c8057258e1dac3f187870e0e132c0a09574887348c481c43fd843a14921f8d2c7066b1f6481592368617193c315903d2941026604c84ec8507503c05b80b90dda0094037812a837f193ca9c897682f326ac3e189d482eb27644f489e1137e11e4315843b111104be344958b0fb225dc83b89788133026427f817502f202fe097843d095e193c3158ee9207a02fc4e24179800216a40b690d31026517484594990bb21774000816d21a6517484585b702f210f4327839522263ba44e24179a3da055c0bc8c87011a4c7c252816b00e201bc05e810506560d2ca474179861605b41259495177a0a2492b835711820ae20bac09909fe05e40df8001025e10f4327850b05060d8cb1c959702ea1a9c1c887bb25f23e92141c25905f20cd44d6967b087104be0978cb8837f00042e485a9015a092c845835506a6109465c940f18fe51bc1f8838c82f31724292848321ea0414252864521a606fc0bc940f2ce64c7c231946f25f2014ca0f907f071a0ae20bcc0010c5217242d4816d2116092ca4a8157177a0a0c0bc925705aa037c1b9897d12e217844bc41bf887a05e4a079673263e14fc97c9257057105e6000809502761dfc2e485a902da422c1258813292a11445de8d6d0506495c13a82d50bca51240bc83fd1872393c6cc409989fe02640b683652b2e3b140b98e36813313fc04c84a1037e11943f586cb258e32e4a0780b701720094037812b0dda12be4e485bf0729119665c80b704ae564c1b492bc837f10f40df92c70fb21e342328b20894313fc04c81cd88e632e20dfc4a10879026634094c10a52026205fd0652942270a04cc4af2982147c0b5800102ae469c0df81cd28c2178c29e80991392275cb1f89de8133024c0ab8bbd24ae02642848b8b017e2a2229ec157258e1f643c6902b219e14f44e291bd13a914f69508bbd24ae026453c91bd150107362db85cb0b8a14f41ca8bad0a121a8c5b88b8b175e28e454481cd0fdd14f696387d9205658f2257c5a3095e17648f145298b92147c292d49518a5147e87a8367177906fe0df84a113d106fe96387d90fc61e3438381bf13ca27844df89d90c5a3a4a0dfc1bd02fa06fc5f58a3520522dba257c001292a168c32293bb28c212ba21ec43d13d114364ef89d72b9225f2285c9df13ae2f644d843358c9e18acb20903d066a26aa284c4b90a0f1b3c3f89236894312845bc443d887a278225cc4df0f42105c5b644afa1ea05aa250cbb5147e06f40ad90b488e327044e3895d0d9a261a237c92b2c822492235c91b2c822482234d1cd17d5119e483939b122111960ad8beb2086137c20b8b6088972bec9cd8b1c843b041410e44478c26467a21ec9bf2392276221dc15b179d10e64c58963249e276a214c949125259144a0440b92a624ac4a1894b238e45bc31b86330d9e24044a687e3249e1e7c47843f18bae503c63f846328560afa1f7c36f13590e564ef89d72c8a26f20c6d2531e5905e66948179031a3cca193c389064d05d6762959702ea3562193c3f5281e0622190cc611c19062619081891d4e06546ca432183123c4a18bc6050ee50c26391836f11b1037e06f8d64825f503c09786ec84ef0c244e9412f825e376c098404987f20122133c31b153500ee608803a809f3044027421d899a1b8a10bcdc311a1016e21b805a815b16a42f440098122002203ec5cb0815016e24d843c80b346e42254049885e0394a0a915708e1000666f800109de160c2be80492d4e179a024c5830afa4d12000cce5000100e636184fe800311ac000803909e632ca000c03901e613cc2c68001172601240a481c70346335a024c2790dad0006000962b0dad))) (q (q (ReplayFast.packedGroup 6 0x1f843af83af2586027c572815d2aca1f541988a5f04760da416a85cb057a0a24a34800d284a14ec25e406b9422302c590404f9342013c0b683af258e1f843ec875f205601ac4d18c6d010e0264875939b13b9021e1c48c6d13262f2c2ce809f258501ae96387d9205605d43278179237a59044e295a912f2091c16a8e410159013e1d7804f13be26f44b389b1014a168411f92c308ea1d6a027c16d075e013c1b283f508e602dc05c94f51b7a0094037806b025257b2035c12b02f20c0c7ef40478016122c004804700d6000c00b82ef1de648ec1ab831502ca059c0d481e704d600c2035c9a100d60ebc96387e10fbe1d7c3c5808709520a341918293027e268c315866b0cda100c26587890ea6264c4cd8d7b0b3a514c53a92c2810f4b1c3ec902b0fbe1e2c1468293134618ac335854b010e026e2e59602810f06fcb2095a912f101ae1778ef317660d5c18890d325f60f2a023c009008e0d9c001832305260ccca6085fc808f0004005849f093200243f4864d00d6005c22683af008e561c04d80bf01c22a3c8608a0f0fde2bcc396875f0b424f7c6058a88808f13fc00b844d0952122c1d794c1008e3324043809b017e0374070c37314b903765478d61199e43043f78a0f15e61cb43af80a50b4221dc67d8d2b181600dc12d814101d22a24467951d0592182205fd2c70fc21f643af902b017e0374332859f181656a452740ddab5227aa05fc7d920561f843af92cf21d6430454389f114e21594605409b87c24b1c3f0872d09c5021e000834302ce113417785cb002257b4a8881a710b2178c07c407f878607ca035c0010fd2122c03f844d0c9a0ebc03589a1009e4b1c3f087d90ebe40ac22383692b26094403e899b255e0dea035c3af09fe013c25494c1008e33244d080010686434ca4a864d0d020ebc96387e10fb21d7c815806b080a08241f485a308a2172487382ad10b20b14209807506f6167421a80a500fb56a44aa4075a59e43ac2d6406b8002434c32682ef075e12fc082912902d61e0c03b80750126026c18983cb03aa118c0ec85a300fa21642db90c113360dec6bd887712b9011e09e80870fee0a0467c86b717be08c41eb92fb25de0ffc2658c9710ea01ac3c2804704321bec37c86090f6a2f1a03fc0010fd2193434083af00fe013c65c8473016e02e4a7a92130052095c039807100de0f2cac985a32a620da4194928d0d4e1b9c2db87eb0dea45d41ca404f937e27a44f092c712d21674027407f800213fc3f4949521a653045de8cc90002055c03f83430c9a1a0433085c5017e101472083e70a82178c15682c50a1a033e315812e817f171417780bf27020f2c2a392fb116d02fe00085c50b46155ca9888590a8e304c231945c80ff26fc4f489e11d2a2762027c0a521924b0a004c4ed0306002c004816d009e01fc16a85cb28d202fca078389031102fe000840d00fe0b5412385a903060fd4144836303de500c1c48c5b293102b62e494690b52118c22e940f084a033a03fc183071607dc25d404f83060d9419340098002002c24f84990d02013c03f85a9049602b405f85cb05aa5264a3483a50012033e9fe8288817f092c0c180bf071a06241aa90511b7a426205fc183017d02b60008ef3049616a434081830b9202b46fd862728da10941c682d528d23874a9893fd0cc20a24099940f01b901fe000868109fe060c07085cb039a01fcaf680cf016e02e4946802900e60632067c2512b260fd41b38339089a052c067831302760ad2067d2ef019e1e0a09dc13b041d052e10785cb01f2179416b81f125ea04ee33388b081f303e415f83d706264bec0a588368267000437684bf0412168c15640e1830607341c68189247a564a03fc183045232e2027c00b093e12640c190d300fe16a4125804f0b960b54a3493fd05120a1ca0792570581013e000800b0932127c03f85a90306434ca4a8157091613fc070945d23da422c2ec85dd0b8a36f4236813b095212fc027838d020a44a4631923b02d61e0c099834b011a083431e82e507e6182209dc0010b52060c869945d2116171424f84990002055c1c6866124763464191834b1f490386000824b0306434ca4a86810b921494056810d020a0e34070923b248e04ec191827f281e523ca6f818b0642366417d8bb881c3013c1c6866124760c8c0aa80e12bba155c9c040e1880a367c720407f8002060c86986810916530403f80e10b96094409d95ed28ba44a48848077031b168c1e5413b800212a40c184510a4a041425f813b0412168c1568c3903190386245807f030613fc1c680e12bda041489487832a360ae2070c00109525304340818308a217242928105097e04ec294820901c2168c5de8343055a06360c683c1185901fe000818321a613fc03f945d2426081c88485a30bbe0f2c039807723ba44a40c68c2525f6147a103c18321a65174a608001030652545de834106ce34b413d86612bba4c94103822b062501fe00081830d0213fc2e48525021a041428582510a7a19842bf85c90306434c20885e500fe152422c82a72bb915262e484630a820b1203fc18324ae01fc29f453d8002172422e85950bc63902285c1830b92149408290d309fe142c2bf8661082214a60c185e52a36519461293c9031a147e333948e8a17172422e846128ca390225dc189281e2f2a005c00b0907) (ReplayFast.packedGroup 6 0x37aa1a5c0390d0605b426a84d706a2084491490fb070a3a0c6d1834b000d08461c488d718da08421a8c16d24ce310c3768389078a0e1415492291bae4d141a5c5ef06ca524c7c0409781a60334014809718d50a261448cf2868f37341d643418b923122199c3d517e90c9e10685ec80eb16a403a4043aa3657d402143258b4637842f34321907a59fc0184217890e081410b43179fee3fc42478e4286070dbc56e42fb812e015a176c3290fed09c62e382712b690b9635f9118859340c447842b5837a0ad2160c507013d00e601c8008857f434ca4a94d28557056c0de95030f2e1c2481482aa857b245c817891885730b8c08a9172856b0db42e841f586b607d2156c35929360ab20fad49b0b66092c96f94fd03ea01c41179676855b419c3d742aba74a27f2151c15b02ba26a214eced11cbe12ac76a4297a1a65172144d1f51abd046e0ad815d13610006000811a85030004176427f80020aaa138c00104e109f600087ba84f70004220426b8002319a118c0011c7108a6000827c843300046fd420f80023952106c001052d081e0008cdc83f7000468c41f1800253fa0e6c001251907260008c4e837f0004a7741a78002149a0c6c0011021062e000965c831300048fe41798002512a0bac0012c51057e000885682ab0004884414b8002518209fc00126c904f600094988277000485041338002515a097c0010f0104b600087e8825700049ff412980020a8a086c001021903e600082ac81d300042f840e180024da206ec00126cd032e00093368177000497e40ad80020d1a04cc0010fad01f600087c680eb000484540578002165201ec0010c4d002601e890d090600f400484e500ae254c49d8075123e0dbc03e89352316417487e407d92a611dc95288df06de53ec47b82410b82193c2e491990d5a56a405d83d30fde1fb439987ad0f160a741638f490a9640cc2988941245a253a03ac4e51276254c327807505ce24d203ac0010b4e107c2e491991022431405d88f311de17041b98e0f2b51015e004803d01321f3c2728908807b120c01e40419db62faa01ec03d163e00f404c80410012139402b84ff00fa02b4074864f00e902b691680ad29f6193c1fe87eb0e822974ab28ae2815b27444d880e108ee05741b7931080fb03e4065864f00fa1fac86c80dc80fb0004ad49657015a29ec5c8821306fa597403e883a8197032c3df89c881f300043408d8128ae095412b803113420594093880480af13940c1815b037a015c0b68ea680af06f41ba815b01f2141c02b40f980021a047538f130692515a074c7eb21b21d0407c815d01d103e65a5918b168503a61b7833081c326c445a89e681bb2c048c58b0c819727448c589c8815b195403ad6571601015e821929116fd00f604c803d00ae01d43278afb0b7e1f7421e40758002002404c80570c5601041f8864f258e562c3f087a30f5a266c00182ef09fe295c1be821304a2597441d843700ea2c6c056807d163902b6299854d03f655dca58407daa5617949b14075817a07ac29540578012026401e84e500ae1f0c21e4057861618ac23292db0002193cb2b92c72b521f643c68a5115ee216cb36965c807b02640208009245a00f4315864f00ae4b1c3ec902b015a562c03a94fb13ba22d44d6407594ce1bac5434057800217242d3841f08a21a04b2e859504aa095c96388430fb240ac3328056807b010404c800909ca58e491684ff007a01d4a7d83170f8659c203ac30b0f86264201ec0010d5a36042e485a7083e48b4340859504aa095c01882f7007a032c001403d800236042d3841f0b921a042ca825704aa00c417b90c508e600f41d7965d0c9e0c2c8cc84510f021f5c4cb807d00ea107497784770b3e1eac1898bb8819702f40b28854817f0de440f86350ad615c469a40ada4aa2c7204fc15b09b9026600484e50ee613fa043d0691699010600484e5002e13fc043809f00822e6c5d389df099206f47964041885602644e8864f106220bc4eb8477099218bcb1f921f202e0104796409f813e0fc44cd409f8616193cb2092331399021e00b8277192a4b1c3ec878d010e17d2020c7c9008102660ad8099172e141c94840998a0e2faa043c15b25222fac5cc404782b6263a004c483001213b2005c37311e50026004800b0932011c043891512262414486864f21be119a043c0470012245423589291292250448f847906de45a4027d05d2579011e00584990012011c0278913095e2452027c9151c7a013c4948949128210a423c963f0b8245a449a88f30d9e532c3f89686809f245471e804f0fd60724b4340478012055c0238087122a14244894087810e072448940879286254c4958e951295011e0ab800b0932002402389150c9e5a14043892906a22522043d68520de12844934047808e38f404387eb2d0d021e02390d9009e12e44a4404f8d9640e423740479286254c49591c9129500362c085890bcd002624184ed0012002c24c8047009e000c00b800d15e62c7c20b8b2d22b22b8c0ae815f0c9e59645808a5d2736032c5948463064a0f4c1048a0f2a6a1e9a035c15d0259003600b800d00d6193c96387d920562b741b787dd21d6112a035c0170f8618ac32786890fb21e34815905315aa562c5268ad7273610e2006c3af258e1f843af8af50b3a01ac59085a90b3a4b1c3ec905f0f1a)) (q (ReplayFast.packedGroup 6 0x2b600f815e80f7007c4274065803e212a031c01f0d55018600f93f080bf007c88f4051803e210a026c01f0159012e00f83aa8087007c41f403b803e20ea018c01f0061008e00f807a80431b0401083570b8e169c2f685e7046e008c07b911905bd008e858802300420d5c87d85c70b4e179c20785ed06fe546c29c84d88047007c9d58008804300842e3961680430bbc9e285c70b4e00849ab8ef306a600eca8d80430b264f24074830f045e0b7c9db94290bcd008687d801f0cfe171c2d3834900ae10840a582ef278a008416d82dd198e4cc467184048043546c9e48310803f008c030805f038e008c010801f0d062004028804b009a005c25f846309ea53c4442402380464654011880100c2017c025804d00c6019400188f51b220bb2011c291004500864008051009601349d886c108c643ec00780211abe208a011c04b009a1bb4411402190024ec4028804b08c61b0487d820f001f0e04007401f912a008400f816b047605a401182c309d22204400805f00c2071c0c4882d105620940ae84772a02556c3c9879710361cb438491370432557c40c4189809601343764023804205ac00f823b02d2017c03081c70cfa200401180650d860b0c8fc83cd07ee06249e5423b9002000c05e823b00d10a46026804b035d08ee025805f00c2018c0b5806511ea01340d7880100a2013408c416b900205ac457800282d708ec1ac80bd084e008400f816b08c108ee8ca823b00c2200402f81c7003e39cc3ac8c9c84770f1402f801f0d860e9405a919500c60184195880100be071c025804d11621bb4149422da046521c80a42299d1e06446e74219848e0b542e591a8841f018402f81c6821f16fc45240c78cbe173c87492ab2af208b420784d300f659ac231845d296e031c07780f10afe4d14998838d0ec903a62ab85cc81774ec410786c124523aba00ec219003a02ec3609199083e174c33f961d0d7246fc8dd823725ca08a475740bb803a174c33f966b0c16186c30c865d01764de435e85a50d720e042739179021e0174486854b121e242c484890508ee0a9205dc0bb083659ac32e805d122502ee34180bb0432106c074837a84331b0499d41e9863618ac329871f0e9e1f2c18f83970732590c81a80e708061c4a074c68301764e3452b938d0d0602ec20d8a4d01d2294c94e87d927de0da4abd88f281d34e3431593ef06d2214c32e867f091611fc52b92c70fc21f7c3ec87e50f5a1cec3c5878d20be1b4419881e901d20b84426832f055e08ec10c89ea83d34fbc1b488510cba120c520832f06364e542b88397073207a417f80e70436296c466854f11a907a6955939b0a96131c33840bb8522106c33f86c1245241b487d91bb0c16186c30c853703d2121c08780ba890f19d4272890d120a240c488859d082e090496385050a4509a61348e1e84db15343b3826986321da20f4d1bb0acd02ee8dd90fb2452174c05d91a109ee466427640bba7c232fc38e80bb0ac60b7c2d49178821f370c2d193eb20e615842af95cb068206ac0d692e503d2043c0af883d04da09a48788eaf282e14aa241c2e3148109262da824900ad11d625f855908fe57c4904446f86ea0db459c446d8b8a11ae36183a488cf0dd457241859d020614783446186b2490a070c0e1096e499a22cc7210d0d0f6e33c83da88af0be400144538cca2c82228c105033649421d3c029074e31ea225d40f01964fca223cdb11f82114c7dd421184223f1a220d455084d10f62d281548873172c6d185ec886b2e7404389d28853236c4e089a72ab625ca212ccb924ae2ef20c4c5a729e633fc0c4961680130024280441d9b923a2c0c88ed0815302a46bf848f202110465708b47169226a422b8b3a881b0f3401493be86ef0ddc48a440b91c22d6208cc00309e613c425f805d02324b2c00b40e181c2427a202c03909f50ff65f681f4863f1bf418f839887e70d6c36190c703e90bd617a87b487e3167c8f293e704c10fa61ac8002866f0cdc00b43e797c64f0411795a687c322bc02e43cb807213e21e1c3710a690f06209821885f7067c77940d5a47a0bec06a43ad85864dfc27496170c7e1e54a7985ef0b8a508420680290ac601c43ac43a58586169433e937f218e13a4b0b863f03121e521cac24f1aa10e0e09e8386836f0c6c0db433780061a7c19b420f883e025c2e485a70cfe1b04107907286f701744794351800623ca1a5c15d1d850a266e98f2f030e3b62068c1af03620e0c068421189563eea067c8e1124210ec5ac40bb881e161ca5a40978b92118202dc039012e033c2e3867f197e48a41a380012cd6182c87d82110d0613b42d384850c1a02ec63a840f0ac6336434184ed0cfe32fc99893e10512446460682df00b62ecc926829304ea17f2144c16d197108462e38cbf24520d1c87d92670d0613b42d380bb1abd033e06788d7019e00e404b8cbf26624f841088deb1f9e2f04a20829306ae1fda108c16d0421033e01c809727c2499c34184ed19e6357c144816d1ace062a04bc34b007213541a880cf2452446404b8c5d18ea53c44ca40cf86a200e424d84e50d060a34205837b13462f040ab828d019d0dee26a84d7098e368c2f792c70a961a521a8c34b00721354933835121f6446404b86ed24ae14fa04bd229012e01c407883ac86a300e424d84e524ce1a0c2058d5f281e) (ReplayFast.packedGroup 6 0xbc03f41138cbe136202fc23700bd044619a879e8163062412385b505160a1c05881ed004500de01b8b9e81eb04b41c440ab98fe16c40598423005203d413c9239050213ac22290bf0799011e023894c814f4aec09083fc8113463c3ec905f2ac21f7c3c587e10f4618cc1b5859708b209042de854d043a1cfc51e94b101120e8417540478012252a013c2d5048e56fa004c009122a000c0b6843b002a009c1b18c331d86072424280471be5009e0048915000605b421d801509d21b0c1d285c90b96009c1c581f71d91028e32883771dd9002648a80150a1e002405184e90d860e943ca83ad236e1034a7940a38a1e005400494c706ce028c71d8047806e0454ac28815157d00263408015049604cc12c80370006143c5df842b07e6028c59685970d0e1f643c68009008e542c55f40098b2e1a1c3f187070fbe1dd423b81150f56124c1da84c7001206e40c0817b010202ac72840a3806e325440a83b8810f0804b0b4083871e098201bcac7006e2d3449e80030656274a01bc037158e0054041868100b22e8c49e8a2f0b2e49f40ad83610a5e1f641d7854b0f1a410c5c085a72c223614118961c810701645d185970d022b1c00a824b127a000c93e89d30fb2056c3c6904302662e0201bc32713a500565878083076e11dc00a81cb006e24840018bef019e55543b8403781060edc20b81df0396092c05187930f221b3c3ba87e3006e48940438952814740bc04140a180062452043c35b0b664702041c477002a077c0e58b390d02092c4958003137e056c041918b09c20f045b140838f2e1c249d24015810e072c088851302261dc400a8b69125600de23b8bee802b044c3b8875b010e044428981cb03ba076c288803705c6077c12c863b082e005423b92c317de0504248843301ca100c40b86d522aa4f44053808328f9005620b88c9127a000c0ae92c30146274c21980a1080248fc3a386cf2bc2410c23d847d09460052089cb0f0396044c3c695471229044e82f878d16d224ac87185772b41044610f857702221e340898b692b4224aa089c111043e15ac0e582e3010e18ec58785030cf211dc1db86dd0cc60de2088c21f048609142b581cb05c6021c31d879d0e061ce412d851910d24b141d983b1127a2324001815d13a60c0417e81130222089436281bb0d91087e0e5821f08ee2ba449e815d21c61d1c36790e0843f087c0e5879d04b64b1449e95e12272438a12dc73905c62da4806892a843f072c82f90e31256072c82f90e32ca224f20efcaf5161e072c10f81df2ca1087e0e58b0f11e2000c36682ab12d107d6063939a810f072c31d81f515d216640438ba30d0e1f7c3c5893d0006274c0ad85fb0bfe590a043c1f515d2072c02c893d0006274c5a6815d05c6166446288c90c76021c0de836d0f3a1c0c8b985150a2e05f4089811107660ec40ed81dd0142191a0fac1cb043e24ac00189bf04b62de436193a50e0a1c0c83487a316724aa40fa8a2084b7045431d85970d0e0c6c3ef8d310f161804b21421f8396426c3d28779076e11dc5f789148397072c55940478006011a0a0c477076e12540a084908397166456383b7082e21e443e8503205e1abc8ad96510f261e44367854b043e100c3af87750fc610cc961849501ca050436a871903961e642db81e1231e2b4a0f0c6c30b4a179a0e5c1cb04b607820a2c31b11c5036618d88f880b322bc009c013000623ec18d86c32bfd004e48484110b4a101c58386c307e60c8c06c80130b9610f41d295b515d201648bc8fc12a1235342178fb480b33534715829702ee3af2009c6c3071a004c57483a5075a46dc02c4013883605142e080128837291446389748823101c5838ac7063624f400189d3037a10447d292f921023c1a208c93d0006274c0ad81bd158e0d6c51790b516d21b0c90583a508da18fc2e58ba1173e29fc2a6872a880f110435e832301b2242443885a50cfa171c1d2827106b6446487d833d116217b4202d51b29c50c9e001893c831b107c0c6406d8d824cec036840684d7169413585ec80db169420d84050952175433f842b09ce05b44c8842709e248a48ea80c10bda0c9c2a582a929c601b42318077082253b40548ad6884f175401c9267268a475415486ec883717549bc860b0d65101e5718add239210168eb8ada879718ac9ce91e487775394258902e8757000c146899b132e26042b98990804f272c4f089d3131e009c4d9437b865a07dc4bf43798c7247442484349a522137c20b8ae8864b2cd42468ab0859f06f40ac951f06da0eea0a2c9f911d2231c001895e8033171400c40678c5a193c1b782e306361a6c6f28e4500ce4e5c19281450e9a1f240ee83972c86039c2a982ce86570c6c1b681bd266a48fa065c5c701950c96171836f0e86460a190c5f90be64df2187c32d03060de40ac816d1d99016627486c326fe0e941d680590c261624a338354818f0f9406342ff91ae11c44da41c989e613bc17640cba4763bcc05e867f0b52052c0e4403b8076032a00fc01f0809002600f800885db007c1e542dd803e10e2168c01f06410abe00f8324800f007c003405b803e016a01cc01f00710a9600f840683ff007c0ff4291803e21b211dc01f1bc1086600f8da2841f007c6cf4189803e0b420b5c01f29a105a600f8cc682bf007c6764011803e0042074c01f0e49)))) (q (q (q (ReplayFast.packedGroup 6 0xd6c15884050b4a10f48568059000650cca74804329da480a158c35b29ea37aa157c37507dd0ab60e48f9685570d5c7f642a987fa0ab2153c66f0d0d0a5e25b812c851f360c79a428b849e42f2143c451265e007a0f3c2f103ce0c52141c00301b108461088e7a85030bbc865427b8dda06bc46b427389b200e20acc15902ba266a138cf3525b235e2137c0510979096e5ad8b9f15a20db40ac82b8848b2d6c5cf8b7502ba556c23b95e1151a1e4c3cb8e830e5a1c2489b955f1415090612d8b27048a08264878209164a000c05e937f04dd08261048271048209cc1048b27163609c40a08b131af6004457e427384122c9c14c8a58841309c40a08b130b8e19749c686bb04122962122c245133909c64ce825b048a2c9a12dc14127622c4a0a0c25b133a12a458d890f0006050402e8021115e005a12dc245164e09c45928b1b2cd6182cb16825a84e318ac4878b1b02b611a2137c1411635096e487814182822bba124c15b06ea2dda0a0c249164a0b0c2d286c31612096c59393b1088259ac14d90fb162605043268b2324ae13244ce833302b62bf4ae29179197e371212dc249164a0b0c58486c305ce091457e899d000601541f042498c5609249d88b27061635ec14c899d15fa296412080108493471c58942458492091459242499636092457e85c905862c24327846b24422bba124cb1b05862c2432785bf2b22243a122cb1b0616243a120cb270c9e18ac487824115be1f0c58d424186fa562c52c420986d218ac1c08adf0482243c4458b1a818f0f9406393bd08c612fc9af82ec826b082409990a4806b04d401a407f80fe00c2121c1eb006108d611a8c0c80ff01fc9404235846a22620c5c5cb0d860aba0aac3651fd901162d286991d060d7a005c00b122900d6022803517e504be09781550b9211aa0aac12f09d2193c00182c30d86046c14f953f130d04be00189a1025e000c232412f8006107c09781550f86590414c89ab031625da0aac0030c9e26344eb831b17b226c420f85c90b4e055403a897d0f7a259a097c0030c9e1a849168243131a279c18d86310b721ab41e9877d0a9615346c289e3025e0f1c34083aa8487107c00187c3258e0a641218983031625aa121c7e50da21f7c3c5864f063640d4b2184c70a960bb40dc8ea9073908ce96c821a84630e1435c41cb829e072a117c48503922232112c00311f1087e17a8457183d086e10d8d7482eb45c40ba92e4843713cc6bc4175855216a40ba42158006495c0b69131057d06460c88dd8840f48a48dd8c4c840313cc7f641ff89e6379a0e5c003039507f633d8463088e2bea0fcc3bf09ca129a0fbc5a7089107c63fb816c83b727d41658a430b4a443a00ac01516e906b61ea841c834f056c14e417383ba3ab20afc20f2ba505061f4805c826f016c27e412584ca506467f412387ca031c23184bf03a200e2055c46b03f246dc055411b869e000c0098b070546592a05cd4f5017256d42f7807300e207f207cd3830bdd03b633f827081d71a8418440e9807633ba073c6390281003e29b800e81a30dd44b740bb840e07c2058c093034d022e91c827a80cb03a427b403b978600ec67080dc80772f0c9f980b104f201940e880e70076315c1c98c8c80772f0c05d80ed03b62f0c9f980b10006019405d80e724761274045940f024a049c01d80eb0c4a0344028403b893a186c32e824f01a2172c01d40eb978602c4001806501764fcc0e88279017a00f4182876481cf01940e880bb17a90346a548227065230aa032c0d1017606c45e193f3016209e40e18065065208ac15d4065978603b40458003017602c40ed8065113a0c4a032c61b0c4a019406484c481a302ec5e193f3000648ec07693c701ce03440ed40e7817606c45e193f3016209cca0785b501da32d407c80e681930e8c1d340b1978602c465580dc81632f0c9f980bb25c233fc05880eb019219fc1278cb481d72f0c67f80b1278e07449f980bb25c203b422d85d3049e039e0ed84bf09ea3ff2064d40f278e107c9f985b5011603b4124912123b6076c1d180c905a102c62e58bc3281e4fcc05d80ed03a2039c2c781c30161039e9f9940f0b6a000c073808b089600ec21080c980060bcc0af831103da497a058c0030b6a02c484680c903b5039e91a82a7295103469f7824e81772f0c9f9940f011603b408d8003034a06b477980bb070e2f0c08d81a519fe2f0c068811b034a503c0d681ff05620aa415993f304b2227407380eb1cca05cc6f440eb80060be40918eeb1e3a3c9c76f83f901d6190c09a8e0a824705cc00182f902464b9c70a41238e2e1be409140e79e6e3d547388ee51ed23dac10d80e7008a04dca1886ff024707dc254812283ff2f0c08d81a505a5046e83d80dc81f70a0c08d40d19786022c076940f187a03740d281ad01f602ee05d80d081f72f0c61e80dd034a3a940d68e5d026e01149f980031de6060ca07838720ae0acc1588eb31a2e3ab4a548ecf03fe3b4c10a80fb286207dc37f828e83ef08040fb421d899a11d2100c537066d07de007833683bf185430e84c08237046c4ef41dd9a7a05dc70c41db8006076c93a805c83b7000c02e8337288e3bcc29b839e83a303bc0d0968a80c7103c03141cba5f2071a0ddc51b243106260e8826f243106062158bde82f708cc290945926550486117804280ff) (ReplayFast.packedGroup 6 0x33c1578e4680ab01544a5406589fa37e40328586810b54a47d94045964201144578003121901160228003058601560b188fc808b01142df85c10b7216dc361834f0b4a17b4486805d163a4e3c00c8123043229e2022c6c300aa0d3c2738b072c16586417c804506de060c01e864f0c5e43043f787ed0fd61fcc3d187750f161d0436885a50172021433484c7007206e41cd82c70bda17142e5809f047e14744798a850f6e29ba042c62f0d86152c00685870bde220c163839b072e117c3338085013f282c50e91eb146d021611f8751065e38fca7c4055808a0b0c583848d0449011602280031239011601e86c3069e5864b0584e7123a285459980a5160e2d541db86c30b4a02e46b595a507a246dc07c403d8d8616ac02292b1013e2b7405186c30b560114958805508861b0c8fc80850b56172c33e80452c3213a40e692b100aa05b401e83890d8635a2042c6c323f216ac02292b100aa05b4042847701464e4404f8ae10caa00f4b0c84e901a22934acc80c32bce11cc20286408187570c5974055810a11dc05186c323f24e442d580452562027c57086550cee00f4b0c84e900ba4e3c0a2860500aa2934acc8419142608f4597409f8186028c3619391010a00f402285ab256258641b7816f08ee0574aa987eb013e05f402e80551406193cacc409fa40e027a0bed0eb12c905be06180452c322822061c0a30cee1b0c9c8803d008a16ac95880c300d605bc02e938f028a295c02a8b1d082a2bea0b7c06b047e05f40b785b9059e27720bec2c7059617b42e5838b061e25e20b7c23f2b65030e05186c323f2021401e80452c320be42748aed06de08fc36191f9272213a4287847702ba05bc44b957b1122554c57587470e521cc43f586cf013e56842b484130ade030c0be90eb137505f636191f909d24e3c0a28a6d1a72130a061c36f047e0b2c0f290b304c60984061914327c9028e36191f909d22bd4361803d0b56011495880a300ba4e3c0a2961914224e440be806b164105f65ac8ae107b629320a2c5ab0d86172c0c582d90bd9028e36191f9010a00f402285ab2562586417c84e90146581450b8a2112d20db4834955b037a1d344f985cb225617b2051c6c30b56011495880cf010a00f405180f181e22d6415a89e081e311dca80806b0f2e26cc384845481471b0c8fc85ab008a4ac40678085007a13a431f91cb137e2ce45b9846f047e41a444887510e522d8c3a395e722f2172436782c72a12568429585692afd021601e86c3008a16ac958961923f213a48e58ae9160e02145a6806b145d02165029391082e19e40358ae10b72195411e8a4d049248042e589a9168e17b42f3938f05b208ea035c48900d60b1c2db85ec807b1b0c02285ab256258648fc84e9239600f449e8ae912322c1c474836f2722369c49c403d8d8601142d592b12c3247e431f867d010a235c5fc80a311e623941c382cb055a546c09481c501e2007c63881b5096612dc01e4129985e0b7a051c6c3008a021446b85ab256218fc33e93910b96179c2b0855f0b96080c14882dd003e4e3c0a68661037e415a042c6c3008a16ac958961923f213a40428921014224aa042c6c323f213a402296190b564ac40428917292e249a042c1830d8603ac2d5867d014623b448e93910b4208fc4a385b9262e0214ad7841311e624bc04b81292bcd028e81787970d9e44dc3f8878f21d64e4457040a18592252a022c0a301421b0c31f814511f2011447983730b8218c437b8711036d058e583848d12390516361863f0006028c050804501a20e2c7ff40a381421b0c8fc84e920ce472c2d5805906b6028c001814502c6193c1588f970bda172c0be922113f60b2c524417d92ae0b2c4b54163828a000c463864f02c61b0c8e591f900b20454833835b09d218fc2d5831b046638b412e801e82c71b0c833835b239647e402c84e90b5602944b182b1053e41cc4ae414580061b0c8fc91cb00b213a40a28aaf136e045418d81bd1c5a072c70841458d8647e483384e90b560514158910e828b1b0c833835b239647e402c84e90b56193c158829f20e63e5c50c82cb14d9028e36191f909d2241448686c32396016423b84170146235c28384da81471b0c833835b2396016432780a3028a0eec14f88eb00aa239a051c6c323f2419c1ad864f11f2472c02c84e90c7e0c6cad883bb053e23cc21e837d1bf2161c16c855f031653b49c7852b07ce24b2050c1630d86472c97991f909d218fc2d59391014201140518b07159e2d644a5835d1515028e0be8003044a24f4490895111e611dc28280a282fb05b4067838b02fe24f45748ac7086a2e845a68a7f13a6105c381837b05c606f40be8ec708621d120bfc17f11f212b4554417f863605fc490892b2ace235a0bfc1151be24f8c8cd81cb0071028636191f909d218fc83391cb0b5601641ad89fd147623c4050831b042a04540bf896882c71b0c8fc906709d218fc8e585ab04b20d7c02c80a115420c6c5908259057e245408a8163137e05fe0ad8def2a4637c20b1c0a5209e05fa081c36f0565036e2a29393040a0f8a042c64f21821fac3a0832f05d21d4408193a90fde1ccc98c93ed0f920c8418f87290ada0b2c97687bd0a3a021418e80db030e0704386870f0dd21c0438c8d8d02c656bc36f86e10b36078c12f42b386ea260a158c3590006)) (q (ReplayFast.packedGroup 6 0x2822034c0090c56283a033c00900822844507862b0c9e019c500921d239d019e00480411422193c5078a0900c6169c3ee89ff031a35ec5014063801201045088a0f053227aa020c8e500ba15d44ac80091412283c0ad93b10082281a02ec6c1009d016645185ea80ab13441ec962f034212fa027c00902a901362e486c11d0608c2024c00901f9011e76a8e5302ee35c2022c08d28824bbc0b4403d98da0db423340278b8a008c2ae815e803702f491d804d1de5005657892ab15cd002600493b1003601e403b8073004e005400486c30b4a171c87d85ed03c2103c41a8039038e474c99d803d25360b7a00dc0090d8601142e99409003609ac103401b80360022022c0470c7e1b0c83385ab0012009c14d83ed09ce13a400a867d0b8e43ec02285ed11ae09ac92b804912160e1410691af29da04c4295827b0242241c0d680a91271012601384e700121b0c05382e50091011e004802709ce1b0c2d285c721f617b40228047070a029c024c4052a3609ca023c00905361b0c2e385a50bda0b5c2b180c0808b002436180270b4a171c2f6829b07da139c00a867d267604ec48380452536546c26c803907be0a42022c2830646111a01ec28306460844485402780120f740344015802a000c2d286c30012171c23580ed21f60a6c220826b24ae009c05382e50bda101465c402786be0e1401382d50e6900562d286c30012171c23580ed27620b0c1a7929b115e01740b690fb05360da41358385006e0054022899515f2056c01e90d10691011602e8015008a2ba415190e11a3e1e5c052870b12be00f4515404580ba0114575899900da40c4503404580ba45743cb870b226e00f44c9806d112e256201ec15b037a0664753811f29d213c41f6829c806f45348bc401595da266c0de806d02b21744504401386be3fb2004c049008a002400a8013006e23e436190c7007a1234481835b014500de23b82c1025d004e00a84e905860024024803d0d86004c08d8046802b00543618fec802b0b0c0048049008a00f400a803715d2011c00184170c9e092441489891352209c03389ce808f23e448c8937101220340334037802a00dc02488f9001212344814037808a00dc024801506be0b0c00486c3000605b43279221053e3a0c1c58605085235a48d2827c806f00540048049007a0c9401b80490006002402280471546525c4c2404780120114456848d009d00de47c89171006201c0334015802a241400a8045058601641ad8009009200f4361800305ce0ac47cb81db115a00da00ac045058601641ad8009009200f436180150006193c91082e7056200deaf382fe802b0114161805906b60024024803d11f20054505864f063656c491082e7077623cc46b8931127e0df4008401580920b0c47c804500b2105c1ad80090b320edc00a87930f221e8c3af877510c6410484d84332586039c3fa84010aaa0394173916a802b0b0c022902f00b100260248045007a1b0c00a800909ce035a004c009008e000c4f281bd04b500560248045007a1b0c1618009006e011c568800307fa27940ad93a50e06028c3c695030029013e0248003008a04bc4d240498d860d3c273960b2c3202f401e804f0b4a22bc34c806b17f201542e585e70bda56d4ad282d905ae018c01c81c3013e20d4485900f1af2407c1168049236a020476e406385ae0b642788063081e001c0a683131cb2415a02ac055115e181436180a080d71b0c05e85a50d3222bc02a804f069e00f402e806b0072027c30280a1870e3ffa04fd38f0b96179c2f6821905ae006420484bf2132068c0e893c9062607540c482c480d71b0c1a785a52c1600f42789619017237aa02ac915009e1b0c1a784e72c165864022803d00aa01ac20b85a5115e091405c805d142e2d34183938f014a11dc3ae87610eae1dd42a587b30bde4f246a7406b80aa1b0cb0593ab16710156361960b15ea011436196190b4a01ac508404f808a1b0c1a784e7055205b4b059619007a169402a804f013e59244ad89af1c2626944d480a5255e1d843ad87630a961e3439785e722f2462c9ef85cb12e5027e02286c32c160d3c27382a92c32169402a804f0cfa0dbc0ae80a1015629ac0618ae9013e26d2061c06b2a8e257a055c04502ba1e5c36791370fe24a8a050c78f22720d22027c8d701d6013c15e816106910156361834f09ce0aa4b05961900aa235c490892b014224f202ac6c32c320d3c273804505521694b05803d048a01545178a2112d2285caad906913e61e742e5911d2135015602286c3069e139c15480cf0b4a582c33e805516722ba44df823f06da225c448874716c61b3c04fd5e70b9256842098179012d015603580f116990116361804500aa027c1a7960b09ce2c1c15485a5015628ec4a58b73081603c2055c6c3013e169402a960b007a0114154890d055e02e40b683891ad1027e02a8045007a1b0c1618b070146027c0558fec813f027c4a540a385861b0c33e80a28157193c2d286c306be03440558a0b128a56c40618a8481a30d7c2d286c311fa27ec4c581bd0a3a2924061c5cb08d60ac42f640ab94120c6c32795b126a21e6c2a585e70b8a172c54340a3a18e13a41d680ab0f29027e5d88acf16e61b3451d40558d863a0c361929b0b6642b4583804507fa096402a838b013e0454b0281031ffd027e1c5816d1bfe) (ReplayFast.packedGroup 6 0x235a01fc8d7002b1a8400a8017133659044cc4015817e005431586890fca1b443ef878b0c9e00fc336866b098e152c028839903720bb2028c62b0d121f7c14c867706d25a046bd899712da265423b82512556267c84882e1018e0d5432c8992807f02fc00a862b0d121f64815829905260bbc4cd899712da35ec1288995007e0da41aa81572cb6031c4c9403fa1d601cc4cf40158c561a243ec902b0532193c00a90eb218216fc01f8a5100e6296a01fc0032b0e055ca758357295a0bbc327862b258e010498487d92ad21e342b8856f0b7e00fc18c831303b20fc416390bb15f6537457b403f873219b40dc84c705d9005600186a10c9e18ac96387df0f16005422995870426059c01f866b00f6152c06d8b1c807f000cac3816702ae084c1b4923b258e1f8c38387df0f1601041778319072240a45768313007e2c7432f80db025a152c028826903d62c6a01fc2ef04da2c6c3fc8242802b193c6bd80152466223a00ac00306d248ec96387e30e0e1f7c3c5804105de18acac3821302ae059c07d803f0cd6152c06d8aff161653ecb2d8014807f167c0018319071e0e44814831303b20fc42bb803f15ee53ec57440fb8006561c0b3815704260da491d92c70fc61c1c3ef878b00820bbc315852d00f60c641c8902904da0c4c10483d703d610b401887f915cd01ee001958702ce084c336866b0ece131c2a5820900f603ec25f819b05d903ee05e9417284d02fe05f814b01f635ec3e18299149a05341b4801115ad053631586890fb240ac14c87c3149a35ec8758ae111262b5a07dc0bf0296193c583929d0fb240ac18190eb218216fc07d414b8d42005a07dcafb00e62c7205fc01f029603ec0a6804f02b20c2c05f8adc82b305543e1899a82ab0a647418a4c81f7052c00f80fb02da3b720a6cb070f860c2c4d4414b8d4207240b6801f071200f40a58b0705463b220a5c01f02da1a840e48389007a052c94e87d91d9200ec7e9902b02b2039494f91411499052e07d8ec8817302e458789a30c564a743ec814b15ca41a4590414b922a02e4587929d0fca1b443f18707134606f41ab80410786297c0a6839b058e172cb0b8af5029640a20a6c0b9122a4a743f187070fca1b441ab89a3037a01041e18a5f029a0c64128859f05de0da41c780f102ae0c4c0ec83f10aee00fc590414d84a2010448a89a3037a52141ce8369058e03c40ab85cb2052585c57a414b82b62c820a2c11f05d9050e476964111d505062f782c702820e72007c5430d824ec4438800f003d0506b1b874e82770394096806a826f00dc8864131806e59aa097c003003d035e01b906c811317bc0dd85ec80bb005c00fc0d1003b007402e801f1d061b0448a401f92060dbc327862b0fba1594942401d81ae4ec4485808900ba035c3608fed01520ea42a592290a86171c6c3823b070a244448681c3003a11e400f8907098e16ea044c0d701124ec4485408981ae1b04479805d04b2240c91481410ffe022448840d7922a240c41988f280bb01744728903122a0dbc5f887eb2579020e82587e10fbe1f64396873b20be020c9ba40d58e3e1fac98191332091034e1c28542813302f40704071867a3fb201bc54307021b0432e8099026e034432d86c10a860dfc1c0865d013219fc3588071006e30dc7f6833d197101c62a183810d82197404c8137003e0dfc32d80710a860e0432e86c10132007c9338fed067a1bb404640718f52034c03883468133150c1c0837f0d621b0404c865b0cba186c96b943329d2035c92f80d5067a1f041a083ed29e208448658a9681af150c1c0865d06fe1ac436080990cb650cca7480d524be4b5c1018175080a0d0477983ed0422036414981a703f90356021820281331b0488c865d0d8204bc1c080990cfe1ac432d80d7140e16a406a8075204e53c457c40998cfe197432d86c1025e1ac41c080d7140e00de2d48d87013200da097c6c101ae197430d83eb0aea04c4097813b13da258490d8a2482771b0432e923b0646099c7d7413193320dc452a412f822a47b41aa40d78cba04bc36088711332035c4858a550c5606f41e1412f8d824462091c06b1fd904868f282cb2309031e34085a7031a08ba039c073018d020e11f859f0106203a08fc2fb2475046e76e81911d2d0456128923c82230614762400980122c3207dc00901f5005e00480168207002472440fd8012454207cc009185503c60048cd681db002466440eb801215e2073c0092ce90396004836481af002458b40d18012244a061c00914b903060048b008173002459640b3801213b2055c0e322bd02a60048362814f2f4c7fa40a3801213b42668038811f00240598279011e335a050c65d0d82421204fc143011e1a3a046c009134101e676e81c91db101de00489d3160e35ec4e8406b80120d9a034c5dd0bc6052a033c009153d018e004804100c6133403381c9007213943cf804f1fda06e43ec8367205611340208271225e24440528af080cf0104031859f00ce09342dc85bf1222578c48340678082018c03484cd00cd01a60318111133635ec3698995225e578c4cf4067800602f4931406380121a84031890b002e04444cc40638012195c350879f2c821f6481586a7121a005cb404041801201045088a0f00c601a403385b90b7e2834501807300d6281a039c1f521d20f9410b406ba0ca))) (q (q (ReplayFast.packedGroup 6 0x15742ad8022804f009c7fd84f31ffd00760288033029253a4a198061006a0144019801d006e010c0e894330292538c96b9251071a00ac083810904a257bc00d83530416197c09d4043803e0096028803329d20524a19806100690076028806d004a007406e8034803b014403c80130086065400e8ffa808701e400980511ba60076279801c804b010c028803300f2004c00f80250039010e2a1803300f2014400981c91ff606546e98047002500ce0098033031e00cc009807900a213cc74b81931ffd00ce019801300e6046a019c05100da0374019803583fe2f0a019c05100da037403c821b286605d465d804300b601d48128147012a06e47e58f951d22088472b80e3010200cc01a825901560ffcab8403581ca01ac19c82f90626045c01a86f308060fec1ff86e5203a40140c0942280eb01e4028806d01ba086c04080431976051c04a84f3055a17bc72d8e9701fe3f3c11080e30066131c80f8e5b07fe4fe40558035091609640ac405b80a208047f44047804a1c8a021c051286653a402d86c1245200dc0238043068d011e03c806d00a201d4023405b80b6408c0e4902080eb50cca74801300c203740a4822880b701440a881c701de13d403c806d0026007408d805b071101ce0e48dd4806f1b0409b801e804b0094128803680db41ec340867f002632dc6208375019d014600980510d0219fc1c48c5a80a301b4028801300720a22036c051002601b4277828880db004c02886ed0132008400980510dda016e04c801b0245014606e805100b600e41fb801e80b7016c02880210132009c9d8838880a3016c00d807305da026403684b500d601441a9407380260bb467984ef19a5016e009807300ea016c0884075a4ce0bb202dc05b004101ce03984f900e602f400980e119a501ce0e4801319e6026401c406d8c26038202dc01b00d501462c4859308ba0452026c01b004100de228962524a1006e01b81c900360c8c0338fca806f006c19180671f9d006e12586811de60d5c84e82ab0b520144add949f246a006c02680dd00b601d4a34804b006e03d429d95ee80b7092c1ab83c5213901361ab8051293e07b4026405186ae0b6c16a8037009b051499887f6806f092c1ab909d006e0e32024cca50fed009e62181b1002500662d48019004d00fe7fd8dd3032e3a4201ecfd51d02065c6dd4021825e05b40548fed0042007c0e48cfe804301240549594803b3ffc0ca8dd8802700844c0801302620072009c9a30c9e004c046862b0d12562c3ef878b1186152c04d896c802700fc009803d011a01043cf87d920560a3402689952cae00f44d1404d811a1e7c3ef878b051a590c2a592ab1332268c00e808d13361a0431595b1238e25b44c98251026500fe0108980807b010400e8021011a18ac01f854306d20dfc01e896a807f01042a1831b011a0074315836906fe04844b6403d80ce0482010c021003b00744c84021826200f40108fe8807b0d5c46b803d1346018c046403d811a00544d14021807a007404680210392013c9d881551365008601f803d011a00e405184cd004202fa01fc03d011a4ec42798fed06ae00fc03189a2807f13cc0468fed007a4ec401f80b8807b007404681c9007a26ac4d6804f2c8226cc0268ad50b3a01b443280d31329013600e808d2c8226cc33f84e513524a743ec878d22ba265409f80d2807b02340e48fed0d020d5c020879f0fb21e3401e84e5004212144cd8995231601da01ec08d0082167c0e4805b0372235c01e80a504e100f604689b715d62194b208995019a26fa00ec051065a02344c0801d007a03544d1401d865a00740508998803b01444c0881d1042023400e89950a860da44cd849703d1007600e804d00810146039801d0082023402886890fb21e344cd80831332457402689948107014419680a080a3014405f808c80a30074020805111ae4134046899320721f643c6905f13361f0c04189a280a301440468241231e1f643c6905f0107266c46b815d06620da42a1405193460234028899a80e718ac046401d803a1b04041401d811a00744ca810f13450076046879f0fb2417c12c832d13460dbc3a88157003a039402784730392544c039408384b20cb40274013933e010417c808500261b04046904b0fbe1e2c32896430a9651443ec905f0186020c9d48990810702344d9808313c9030e061808c81071aa404140858ca20234020904b0fb240ac04289950262595c4d140858b921a04046804120961f7c3c586512c86152c18d83cb098e51443f286d105f2031c19182ed03720e740a082c7039217ac6c9946f1cc6168c09a92d1010a26e2061c03f02d1019e03386c11fda04c4054406780ce537c141829301b20c2c33d40ad8aea297c47980c30306005406180630d4223cc00180c303061a0412581770b520aac7798357039205940d481e7015a005c10e801482ef48ec1a8404d819a01320b7c1c90bd9032e0ce816c806f00dc06541698d8209da069c0cd01a5023eb15808e82c712040fc41618306087a0afc8bf061a23e20adc5c52c2d035e1eb81cf0cbe0f8c137402581de068401240cd8d82035a012d251004a03320acd20302f6336a07dd4f101f505367ff8dd9032e3a5a0a5c29109a2005a07dc1d314a1036e27985ec817f00fc4d1407b84ea0c4a039cd57069602944db40518f86) (ReplayFast.packedGroup 6 0x4d74228802109ea13c40198065050a0714020814b012e00dc30d8625098a348400c804e800f00040028451004202f400381c90066032c00b8183033e070c0e284bf25e2498c865800901ca450412780a70eaa309c0f785612871001e000800508a200840198017033e070c0e2819d25e2432c07280192282093c00b84a9097e391c7fc8e8702c2122c2478ffd1fe602cc21b8097214900160078001000a07240038013050e0034147401580d60c8c021400d800e00044099257001a0374212400d800a001c0e48001050e14fc0094007800a0724000800d00e2003400280410146169c0e4938f007213440038386801b001402080a3001a169c0e4938f007213440038003000234740da8105096604b4aa4828a801b001402080a30b4e07249c7803909a2001c00180bd0002131c0d58093001a05c40858037186a2f24062816f0bde021c22785850a96148408683130c9a0c6400a88cb01fa18ac2cf82a6802b00040028039012607240018041271e028c26881ab001a05c40858037186a037a006c00124760bbc7f693f3006e4cc45e480eb0bde056ca14844e800b0014000801b001a4bbca208e4c801b3934002801b001a1fdc00080ed017a4fcca20806f002a004c8948cd0802b00040208165036a13e4a3a84b303f50036191806700d63e8a002c00102da0004142800d004202f4020926509f213442698004801b008400080e5008a5462002c001004216a4107800d0bd609fc00282390622315c60480f9178900362e5824f070e3fea002c20f0b52008405e80010bd609fc0df82391146044c18981ef1b89000600685a9001e00540238ef3000200140e48cff07ee01642e5809b004a010401e84f9024e08e408182d3025600c2002c00d0b5200142e582d502de4092002c047001a0004779800f0b52008c024838720e656f400e4001801a011c7798015001e007402081c3038a00040e484f100323a0c01381d1024e00a4002820f279252a402a80350062088c04e80b28053003c00680471de600040e48e83004e07441c380150b5241cc08e80af01f5000600e8041001a011c77980bd001e0004932803b00520e1c0d1886f2bde3a0c27a81df097e026c9bb8052805300340238ef3001e00ec8a0824f1ff50056006804d001e00347798015003a010401481c901463a0c6c0805a805333f400ac01d001a3bcc014800f038a005405a802d03923a0c12783871ad100b600a81c5005202d45e14015838a01040c1800d017a00bc016800f0b52058c6c0805d02d6032401d901316060054060405d838600340e4805d087e0ef410780c480bb00340e48e831de6003c1c3824f09e2060c05e8163062e002202dc76d00450166127838717a90126006886f0046093c0478776801b0034000805900d60394078868105de003c02e92d901e65064024808b00fa04cc8e98129005202442e2805b0b4e075c02084bf09ea00dc0a5405d801a039403582ef000203c402c801d030653140d181a5038a02b4094805b1a8603a414a805d044e05ca02ed25f079e077409c405b838607142798119006e20d42f7405999724fcc006806b01ca00746c882ed008212cc14b400d803a01040078001008e49e40068cff07ea072401c80a327e64e3c26885a7000e57e2006c001008e49e400e800f038a432c30f800d00fa0e1c1278fd4801b011c00e90cb05e2070c0e2800124f20104007800d04ca172c27892f10346074489f82c518760a92024c68101e60f14045404780060072011c387049e2f2a006c387072900062c98591008e0004024805b001a071400e400d801a01ac072833f04a204a412a805b0b12160400e81c300b2497c0118e630626157c90c400d80b601742c4858104ca003407b80da801b007402d80032196189430d85890b0207240b7804109e2070c61d800d106a12f202ec0f32471016e023805b00ba0fd49f981b30039017602d80470b120394035833f04aa095c02e8313197202dc0478c6f1e92027c29081c91521017602d80e504a2164c2c485910b024bbca8a80bb02de0fda02dc0470002164c2c88049803604f4007824e808f003c023804900b609441a2838d00060a0467f81530071016e00780470b1216041c38253054205bc09240498b26164400d8382808f0cec1c3824701c900062c985890b22160400081c917aa3f4c00e81c50176358a000c01d00023f4c5ea85930b1216442c081c5017633aa000c5930b1216442c0816f0002003400e8bcb046e000c02081c3038a0a4405e805f099e07dc0594027870e093c01340418b86005a004cb0f002a002201ec03b035d007e3e0814c802303440208011003e00f400d814280830964008803d121a242c03196651211004600f801b007a01042cf80470c9e1a2c3ec902b2b52595c479837d0022241a023c03d0c9e007c00d8041007a4674b43403d801e2452005c04919ce011c02480210016114417b805b00264b4c01e405b80920084023834d00b6006ca3b405b914e0892005c021069a47c4923954f080a51dc00780030016057a024c04701ee012417782352139012602481c327920124023854300ba016c27a8fec80b701240cd92f106210126024816c808f03dc671819f03e2011a028c0671f45011e07b8ce30087019c7d24037985e228c2f7403580f6432a007c00f026200ce0b6801c8057)) (q (ReplayFast.packedGroup 4 0x22005c01b000d00260008003033e001ca83833d024613cc0284003800603dc0068009000e0004007801b00160bbc3fb8129062600dc1a185cb0026059c0b2819d0082052c06b82c48027001c000800d0036002c3fb834300120bbc01b8313000603dc09480bd29c605442e5800700361a0400094d703e6168c9c890e700ae179ca1482c5009612946b380e68017000c000806b0015000e0018013001200340008451000e535c00d801505de0c4c04485cb003d000e00485ef001a000422880070006070c0e2804105de00ac11d8313006e3714a0584be801b002400381cb05de00dc92f40098012568c2ee8001000e1a0403484f501ee0034001811f02ca06742ba82ef0fee04a41898343058a035c00b400d801a178c2f2800108a2001c340801329c653a400d81c92a36005486994b929ae03ac70383c9016200fa006c5e30bba0004003868100d2179427a800d00360adc0e495fd0029003607b80070002000c08f8165033a0bbc3fb8129062630bc1a182c5039e01fa004c00900021144003800d002650cc00d81c9002a02f417787f729ae0c4c1a181f30b4654c4873910b0f8200fa006c0070002000c0ce8101015a0bbc0e483130fa20b32004c0070002053c9b8935d187e541c05681c9059a08ac92f4007801e0014003800102a2) (ReplayFast.packedGroup 0 0x11000a001c0008003033e0cf4a83800b0fee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29032 : (runProg 6 (evenMask 217) (s29032,get4 s29032 0) p29032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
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
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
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
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h27 h30 h32 h46 h47 h60 h64 h74 h78 h91 h96 h104 h109 h111 h112 h120 h124
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s29032 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z3992 u27 27) u78 78) u91 91),(R (R Z7800 u47 47) u111 111),(R u1 Z4 1)⟩,⟨Z944,(R (R Z5090 u27 27) u91 91),Z944,Z944⟩,⟨(R u4 Z1837 4),(R (R Z6146 u74 74) u104 104),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u57 Z2922 57),(R Z7071 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4316 u27 27) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1121,(R Z5277 u109 109),Z1121,Z1121⟩,⟨(R u121 Z2117 121),Z6442,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7254 u30 30) u47 47) u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4798 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1313 u30 30),(R (R Z5462 u27 27) u91 91),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u112 (R Z2506 u104 104) 112),(R Z6743 u74 74),(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,⟨Z3441,(R (R Z7447 u30 30) u104 104),Z3441,Z3441⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4937 u27 27) u91 91),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1595,Z5716,Z1595,Z1595⟩,⟨(R u117 Z2741 117),(R (R Z6900 u64 64) u74 74),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3721,(R (R Z7651 u30 30) u64 64),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4063 u27 27) u91 91),(R (R (R Z7843 u46 46) u47 47) u111 111),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z5137,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1903 117),(R (R Z6222 u47 47) u111 111),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2942 121),(R (R Z7118 u30 30) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z237,Z4379,Z237,Z237⟩,⟨Z1157,(R (R Z5326 u27 27) u91 91),Z1157,Z1157⟩,⟨Z2183,Z6526,Z2183,Z2183⟩,⟨Z3211,(R Z7301 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z514 u27 27),(R Z4825 u78 78),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5487 u27 27) u91 91) u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2602,Z6777,Z2602,Z2602⟩,⟨Z3500,(R Z7468 u104 104),Z3500,Z3500⟩⟩,⟨⟨Z736,(R (R Z4964 u27 27) u91 91),Z736,Z736⟩,⟨(R u1 Z1666 1),Z5782,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u53 Z2763 53),(R Z6967 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3778,(R Z7692 u30 30),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z88,Z4154,Z88,Z88⟩,⟨(R u53 Z1038 53),(R (R Z5193 u27 27) u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1969,(R (R Z6284 u47 47) u111 111),Z1969,Z1969⟩,⟨(R u121 Z2978 121),(R (R Z7141 u46 46) u74 74),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z302,Z4567,Z302,Z302⟩,⟨Z1179,Z5373,Z1179,Z1179⟩,⟨(R Z2238 u111 111),(R Z6626 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u120 (R u112 Z3298 112) 120),(R Z7353 u30 30),(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4874 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1479,Z5536,Z1479,Z1479⟩,⟨Z2659,(R Z6823 u104 104),Z2659,Z2659⟩,⟨Z3591,Z7514,Z3591,Z3591⟩⟩,⟨⟨(R Z780 u48 48),Z5002,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1744,Z6010,Z1744,Z1744⟩,⟨(R u53 Z2821 53),(R Z7008 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3837,(R (R (R Z7720 u47 47) u104 104) u111 111),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4230,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1098 u30 30),Z5223,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2027 u104 104) u111 111),Z6350,(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R (R Z3050 u91 91) u124 124),(R Z7192 u30 30),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4750 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1235,(R (R Z5426 u27 27) u91 91),Z1235,Z1235⟩,⟨(R Z2320 u46 46),(R (R (R Z6692 u46 46) u47 47) u111 111),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3373,(R (R Z7408 u47 47) u111 111),Z3373,Z3373⟩⟩,⟨⟨Z615,Z4912,Z615,Z615⟩,⟨(R Z1548 u96 96),Z5654,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u120 Z2705 120),Z6851,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3677,(R (R Z7593 u30 30) u46 46),Z3677,Z3677⟩⟩,⟨⟨Z885,(R Z5035 u109 109),Z885,Z885⟩,⟨Z1803,Z6082,Z1803,Z1803⟩,⟨(R u120 Z2898 120),(R Z7042 u74 74),(R u120 Z2898 120),(R u120 Z2898 120)⟩,⟨Z3877,(R (R (R Z7755 u30 30) u46 46) u104 104),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4009 u78 78),Z7810,(R u1 Z10 1)⟩,⟨Z966,(R (R (R Z5094 u27 27) u91 91) u109 109),Z966,Z966⟩,⟨(R u68 Z1854 68),(R (R Z6156 u46 46) u74 74),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u57 Z2929 57),(R Z7077 u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u1 Z193 1),(R (R Z4334 u27 27) u91 91),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1125,(R Z5290 u109 109),Z1125,Z1125⟩,⟨(R Z2131 u109 109),Z6466,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7269 u47 47) u111 111),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4803 u27 27) u78 78) u91 91),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1327,(R (R Z5467 u27 27) u91 91),Z1327,Z1327⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6747 u64 64) u74 74),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3458,(R Z7451 u30 30),Z3458,Z3458⟩⟩,⟨⟨Z708,Z4942,Z708,Z708⟩,⟨(R (R Z1602 u91 91) u96 96),Z5724,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u117 Z2745 117),(R Z6928 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3729,(R Z7659 u64 64),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4083,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),Z5147,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1919 u109 109),Z6236,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2946,(R (R Z7124 u46 46) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z250,Z4469,Z250,Z250⟩,⟨Z1163,Z5339,Z1163,Z1163⟩,⟨Z2189,(R (R Z6554 u30 30) u46 46),Z2189,Z2189⟩,⟨(R (R Z3235 u47 47) u64 64),Z7305,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4847 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R Z5501 u27 27) u91 91),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2610,(R Z6783 u30 30),Z2610,Z2610⟩,⟨Z3527,(R (R (R Z7476 u47 47) u104 104) u111 111),Z3527,Z3527⟩⟩,⟨⟨Z743,Z4969,Z743,Z743⟩,⟨(R u65 Z1700 65),(R Z5795 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6978 u46 46),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩,⟨Z3786,(R Z7699 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4182,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1056 117),(R Z5200 u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1973 u104 104),Z6298,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2982 121),(R Z7147 u74 74),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z322,Z4587,Z322,Z322⟩,⟨Z1183,(R Z5382 u109 109),Z1183,Z1183⟩,⟨(R u60 Z2245 60),(R (R Z6642 u47 47) u111 111),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3327,(R Z7366 u46 46),Z3327,Z3327⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4881 u78 78) u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1487,(R Z5543 u109 109),Z1487,Z1487⟩,⟨Z2665,Z6834,Z2665,Z2665⟩,⟨Z3596,(R Z7521 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z814 1),Z5010,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,Z6022,Z1760,Z1760⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z7019 u47 47) u111 111),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,⟨Z3858,(R Z7726 u64 64),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4258,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1103,Z5233,Z1103,Z1103⟩,⟨(R Z2052 u48 48),(R Z6378 u104 104),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R u60 Z3073 60) u64 64),Z7200,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4758 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1253 57),(R (R Z5444 u27 27) u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 Z2388 112),Z6716,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3382,(R Z7428 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z646 u78 78),Z4920,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1553,Z5671,Z1553,Z1553⟩,⟨(R u53 Z2724 53),(R Z6855 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3690,(R Z7608 u46 46),Z3690,Z3690⟩⟩,⟨⟨Z897,Z5056,Z897,Z897⟩,⟨Z1814,(R Z6100 u64 64),Z1814,Z1814⟩,⟨(R u120 Z2907 120),(R (R Z7049 u46 46) u74 74),(R u120 Z2907 120),(R u120 Z2907 120)⟩,⟨Z3881,(R (R (R (R Z7763 u30 30) u46 46) u47 47) u111 111),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4026 u78 78),(R (R Z7824 u47 47) u111 111),(R u1 Z14 1)⟩,⟨Z970,(R (R Z5101 u27 27) u91 91),Z970,Z970⟩,⟨(R Z1865 u104 104),Z6170,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u121 Z2933 121),(R (R Z7081 u64 64) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4362 u27 27) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1129,Z5306,Z1129,Z1129⟩,⟨(R Z2157 u46 46),Z6486,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3200,(R (R (R Z7287 u46 46) u47 47) u111 111),Z3200,Z3200⟩⟩,⟨⟨Z446,(R (R (R Z4808 u27 27) u78 78) u91 91),Z446,Z446⟩,⟨(R Z1337 u74 74),(R (R (R Z5473 u27 27) u91 91) u109 109),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2573,Z6762,Z2573,Z2573⟩,⟨Z3471,(R Z7457 u46 46),Z3471,Z3471⟩⟩,⟨⟨Z716,(R (R Z4952 u27 27) u91 91),Z716,Z716⟩,⟨(R u32 Z1612 32),Z5745,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u117 Z2750 117),(R Z6940 u104 104),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3737,(R (R Z7674 u46 46) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4115,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),(R Z5157 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1940,(R Z6254 u30 30),Z1940,Z1940⟩,⟨(R u60 (R u57 Z2950 57) 60),(R (R (R Z7131 u30 30) u74 74) u104 104),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨Z270,Z4490,Z270,Z270⟩,⟨Z1169,Z5357,Z1169,Z1169⟩,⟨(R Z2215 u47 47),(R Z6562 u30 30),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3255,Z7334,Z3255,Z3255⟩⟩,⟨⟨(R Z545 u91 91),(R Z4853 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1470 u30 30),Z5522,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2634,(R Z6789 u46 46),Z2634,Z2634⟩,⟨Z3538,(R (R Z7485 u46 46) u64 64),Z3538,Z3538⟩⟩,⟨⟨(R Z754 u111 111),Z4977,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1718,(R Z5827 u109 109),Z1718,Z1718⟩,⟨(R u117 Z2787 117),(R (R Z6989 u47 47) u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3801,Z7707,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4195 u27 27) u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5211 u27 27) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1977,(R Z6326 u104 104),Z1977,Z1977⟩,⟨(R u60 (R u57 Z3001 57) 60),(R (R (R Z7162 u64 64) u74 74) u104 104),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z330,Z4686,Z330,Z330⟩,⟨Z1209,Z5407,Z1209,Z1209⟩,⟨(R u112 Z2273 112),(R (R (R Z6662 u47 47) u104 104) u111 111),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3339,(R (R Z7380 u47 47) u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z590 68),(R Z4897 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1497,Z5557,Z1497,Z1497⟩,⟨(R u60 Z2675 60),(R Z6839 u30 30),(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3619,(R (R (R Z7565 u47 47) u64 64) u111 111),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z843 65),Z5019,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1764,Z6038,Z1764,Z1764⟩,⟨(R u117 Z2845 117),(R Z7030 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3863,(R Z7732 u64 64),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4282 u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1108,Z5253,Z1108,Z1108⟩,⟨(R (R Z2056 u48 48) u56 56),Z6394,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7223 u46 46),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4767 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R (R Z5449 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2493 112),(R Z6733 u74 74),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3415,(R Z7434 u30 30),Z3415,Z3415⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4925,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1561 32),(R Z5685 u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u53 Z2729 53),(R (R Z6875 u47 47) u111 111),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3707,(R Z7639 u46 46),Z3707,Z3707⟩⟩,⟨⟨Z911,Z5068,Z911,Z911⟩,⟨Z1818,(R Z6118 u74 74),Z1818,Z1818⟩,⟨(R u120 (R Z2911 u104 104) 120),(R Z7057 u74 74),(R u120 (R Z2911 u104 104) 120),(R u120 (R Z2911 u104 104) 120)⟩,⟨Z3885,(R (R Z7773 u47 47) u111 111),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4052,(R Z7835 u104 104),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z5127,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1885 53),Z6206,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2937 121),(R (R Z7103 u46 46) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4366 u27 27) u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1146,(R (R Z5317 u27 27) u91 91),Z1146,Z1146⟩,⟨Z2167,(R Z6510 u104 104),Z2167,Z2167⟩,⟨Z3206,Z7296,Z3206,Z3206⟩⟩,⟨⟨Z462,(R Z4816 u78 78),Z462,Z462⟩,⟨Z1394,(R (R Z5480 u27 27) u91 91),Z1394,Z1394⟩,⟨Z2585,Z6770,Z2585,Z2585⟩,⟨Z3489,(R Z7462 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R Z728 u47 47),(R (R Z4957 u27 27) u91 91),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5760,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u53 Z2759 53),(R (R Z6956 u47 47) u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3756,(R Z7687 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4134,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5170 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1957,Z6274,Z1957,Z1957⟩,⟨(R u57 Z2954 57),(R (R Z7135 u30 30) u74 74),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z280 u78 78),Z4515,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1175,(R Z5365 u109 109),Z1175,Z1175⟩,⟨Z2230,Z6594,Z2230,Z2230⟩,⟨(R Z3261 u111 111),Z7348,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4863 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1474,Z5531,Z1474,Z1474⟩,⟨Z2647,(R Z6796 u30 30),Z2647,Z2647⟩,⟨Z3563,Z7501,Z3563,Z3563⟩⟩,⟨⟨Z758,Z4996,Z758,Z758⟩,⟨Z1734,(R Z5958 u74 74),Z1734,Z1734⟩,⟨(R u53 Z2817 53),(R (R Z6997 u30 30) u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3823,(R Z7711 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4210,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1076,(R (R Z5216 u27 27) u91 91),Z1076,Z1076⟩,⟨Z2016,(R (R Z6338 u47 47) u111 111),Z2016,Z2016⟩,⟨(R u57 Z3013 57),(R (R (R Z7169 u46 46) u64 64) u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4737 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u120 Z1218 120),(R (R Z5421 u27 27) u91 91),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2292 u124 124),(R (R Z6678 u47 47) u111 111),(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3353,(R (R (R Z7392 u46 46) u47 47) u111 111),Z3353,Z3353⟩⟩,⟨⟨Z602,(R (R Z4906 u27 27) u91 91),Z602,Z602⟩,⟨Z1533,(R Z5565 u109 109),Z1533,Z1533⟩,⟨Z2696,(R (R (R Z6845 u30 30) u47 47) u111 111),Z2696,Z2696⟩,⟨Z3642,(R Z7577 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z864,Z5028,Z864,Z864⟩,⟨Z1796,Z6054,Z1796,Z1796⟩,⟨(R u120 Z2890 120),(R (R (R Z7035 u47 47) u64 64) u111 111),(R u120 Z2890 120),(R u120 Z2890 120)⟩,⟨Z3873,(R (R Z7744 u30 30) u46 46),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4309,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1116,(R Z5260 u109 109),Z1116,Z1116⟩,⟨(R u57 Z2095 57),(R Z6410 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7244 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z384 u104 104),(R (R (R Z4784 u27 27) u78 78) u91 91),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1288,(R (R Z5455 u27 27) u91 91),Z1288,Z1288⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R (R Z6738 u30 30) u74 74),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3422,(R Z7440 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z663,(R Z4929 u109 109),Z663,Z663⟩,⟨Z1569,Z5707,Z1569,Z1569⟩,⟨(R u53 Z2736 53),(R (R (R Z6882 u47 47) u64 64) u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3713,(R Z7644 u30 30),Z3713,Z3713⟩⟩,⟨⟨Z916,Z5078,Z916,Z916⟩,⟨(R u4 Z1831 4),(R Z6134 u74 74),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 Z2918 57),(R (R Z7064 u46 46) u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R Z3986 u78 78),(R Z7790 u64 64),(R Z3986 u78 78),(R Z3986 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4001 u78 78),(R Z7803 u104 104),(R u1 Z5 1)⟩,⟨Z950,(R (R Z5091 u27 27) u91 91),Z950,Z950⟩,⟨(R u4 Z1838 4),(R Z6150 u74 74),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u57 Z2926 57),(R (R Z7072 u30 30) u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4322 u27 27) u91 91),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1122,Z5284,Z1122,Z1122⟩,⟨(R u121 Z2119 121),(R Z6446 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3158,(R Z7261 u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4799 u27 27) u78 78) u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1314 u30 30),(R (R Z5463 u27 27) u91 91),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6744 u46 46) u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3451,(R Z7448 u30 30),Z3451,Z3451⟩⟩,⟨⟨Z705,Z4938,Z705,Z705⟩,⟨Z1599,(R Z5717 u109 109),Z1599,Z1599⟩,⟨(R u117 Z2742 117),(R Z6913 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3722,(R Z7654 u104 104),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4064 u27 27) u91 91),(R (R (R Z7847 u47 47) u64 64) u111 111),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),Z5138,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1907 117),(R (R Z6224 u47 47) u111 111),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2943 121),(R Z7119 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z243,Z4382,Z243,Z243⟩,⟨Z1158,Z5328,Z1158,Z1158⟩,⟨(R Z2185 u74 74),(R Z6530 u64 64),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7302,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z515,(R Z4838 u78 78),Z515,Z515⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R Z5494 u27 27) u91 91),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2607,(R Z6778 u64 64),Z2607,Z2607⟩,⟨Z3501,(R (R Z7471 u47 47) u111 111),Z3501,Z3501⟩⟩,⟨⟨Z737,(R (R Z4965 u27 27) u91 91),Z737,Z737⟩,⟨(R u65 Z1689 65),Z5788,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6970 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3780,(R (R Z7693 u30 30) u46 46),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4158 u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),Z5196,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1970,Z6286,Z1970,Z1970⟩,⟨(R u121 Z2979 121),(R (R (R Z7142 u47 47) u74 74) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z303,Z4570,Z303,Z303⟩,⟨Z1180,(R Z5374 u109 109),Z1180,Z1180⟩,⟨(R Z2240 u111 111),(R Z6630 u104 104),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u120 (R u112 Z3304 112) 120),(R (R Z7358 u30 30) u46 46),(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4875 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1481,Z5540,Z1481,Z1481⟩,⟨Z2660,(R Z6825 u46 46),Z2660,Z2660⟩,⟨Z3593,(R Z7518 u46 46),Z3593,Z3593⟩⟩,⟨⟨(R u112 Z791 112),Z5003,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1746,(R Z6014 u46 46),Z1746,Z1746⟩,⟨(R u53 Z2822 53),(R (R Z7013 u47 47) u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3840,(R (R Z7722 u64 64) u104 104),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4234,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1100 u30 30),Z5225,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2028 u104 104) u111 111),Z6358,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u60 Z3060 60),Z7197,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4752 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u57 Z1242 57),(R (R Z5429 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2321 u47 47),(R Z6694 u46 46),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3375,(R Z7413 u30 30),Z3375,Z3375⟩⟩,⟨⟨Z621,(R Z4913 u109 109),Z621,Z621⟩,⟨(R (R Z1549 u78 78) u96 96),Z5662,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2716 u124 124),(R Z6852 u46 46),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3679,(R (R (R Z7594 u30 30) u47 47) u111 111),Z3679,Z3679⟩⟩,⟨⟨Z888,Z5045,Z888,Z888⟩,⟨Z1805,(R Z6086 u46 46),Z1805,Z1805⟩,⟨(R u120 Z2900 120),(R (R Z7043 u30 30) u74 74),(R u120 Z2900 120),(R u120 Z2900 120)⟩,⟨Z3878,(R (R Z7759 u30 30) u46 46),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4010 u78 78),(R (R (R Z7812 u46 46) u47 47) u111 111),(R u1 Z11 1)⟩,⟨(R Z967 u91 91),(R (R Z5096 u27 27) u91 91),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1859 68),(R (R (R Z6158 u47 47) u74 74) u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u121 Z2930 121),(R (R Z7078 u46 46) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4338 u27 27) u91 91) u109 109),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1126,(R Z5291 u109 109),Z1126,Z1126⟩,⟨Z2136,(R Z6470 u104 104),Z2136,Z2136⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7275 u47 47) u111 111),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4804 u27 27) u78 78) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1329,(R (R Z5468 u27 27) u91 91),Z1329,Z1329⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6754 u30 30),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3467,(R (R Z7452 u30 30) u64 64),Z3467,Z3467⟩⟩,⟨⟨Z710,(R Z4944 u109 109),Z710,Z710⟩,⟨(R Z1603 u96 96),(R Z5730 u109 109),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u117 Z2747 117),(R (R Z6929 u47 47) u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3732,(R Z7663 u46 46),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),Z5148,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1924,Z6238,Z1924,Z1924⟩,⟨(R u60 (R u57 Z2947 57) 60),(R (R (R Z7125 u47 47) u74 74) u111 111),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z251,Z4471,Z251,Z251⟩,⟨Z1164,Z5352,Z1164,Z1164⟩,⟨Z2198,(R (R Z6556 u30 30) u46 46),Z2198,Z2198⟩,⟨(R Z3237 u47 47),(R Z7306 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z541,(R Z4848 u78 78),Z541,Z541⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5502 u27 27) u91 91),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2611,Z6784,Z2611,Z2611⟩,⟨Z3530,(R Z7477 u104 104),Z3530,Z3530⟩⟩,⟨⟨Z745,Z4970,Z745,Z745⟩,⟨(R u65 Z1703 65),Z5806,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2784 117),(R Z6981 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3787,(R Z7701 u46 46),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4186,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1058 117),Z5207,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1974 u104 104),Z6302,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2998 u124 124),(R (R (R Z7149 u47 47) u74 74) u111 111),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z327,(R Z4590 u109 109),Z327,Z327⟩,⟨(R u32 Z1184 32),Z5389,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R Z2264 u48 48),Z6646,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3331,(R (R Z7367 u47 47) u111 111),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4882 u78 78) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1490,Z5549,Z1490,Z1490⟩,⟨Z2666,(R Z6835 u46 46),Z2666,Z2666⟩,⟨Z3613,(R Z7522 u30 30),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z817 1),Z5011,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,(R Z6026 u64 64),Z1761,Z1761⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7020,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨Z3859,(R (R (R Z7727 u46 46) u47 47) u111 111),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4266,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1104,Z5234,Z1104,Z1104⟩,⟨(R Z2053 u56 56),Z6382,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R u60 Z3074 60) u64 64),Z7202,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4759 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),(R (R Z5445 u27 27) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2391,Z6719,Z2391,Z2391⟩,⟨Z3385,(R Z7430 u46 46),Z3385,Z3385⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z4921,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1555 32),(R Z5672 u109 109),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u53 Z2725 53),(R Z6862 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3691,(R (R Z7619 u46 46) u104 104),Z3691,Z3691⟩⟩,⟨⟨Z899,(R (R Z5058 u27 27) u91 91),Z899,Z899⟩,⟨Z1815,(R Z6106 u74 74),Z1815,Z1815⟩,⟨(R u120 (R Z2908 u104 104) 120),(R (R (R Z7050 u47 47) u74 74) u111 111),(R u120 (R Z2908 u104 104) 120),(R u120 (R Z2908 u104 104) 120)⟩,⟨Z3882,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4042 u78 78),(R (R (R Z7827 u46 46) u47 47) u111 111),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),Z5104,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1871,Z6174,Z1871,Z1871⟩,⟨(R u121 Z2934 121),(R Z7087 u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4363 u27 27) u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1134,Z5312,Z1134,Z1134⟩,⟨(R Z2159 u46 46),(R Z6494 u30 30),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3203,(R (R Z7289 u46 46) u64 64),Z3203,Z3203⟩⟩,⟨⟨Z452,(R (R (R Z4811 u27 27) u78 78) u91 91),Z452,Z452⟩,⟨(R Z1338 u74 74),(R (R Z5475 u27 27) u91 91),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2576,Z6764,Z2576,Z2576⟩,⟨Z3472,(R (R Z7458 u47 47) u111 111),Z3472,Z3472⟩⟩,⟨⟨Z717,(R (R Z4954 u27 27) u91 91),Z717,Z717⟩,⟨(R u32 Z1614 32),Z5746,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u117 Z2751 117),(R Z6942 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3738,(R (R (R Z7675 u47 47) u104 104) u111 111),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4122,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),Z5163,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1945 u46 46),(R Z6256 u30 30),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z2951 57),(R (R Z7132 u30 30) u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z275 u78 78),Z4491,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1172,Z5362,Z1172,Z1172⟩,⟨Z2219,(R (R Z6566 u30 30) u64 64),Z2219,Z2219⟩,⟨(R Z3258 u111 111),(R Z7339 u46 46),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z546,(R Z4854 u78 78),Z546,Z546⟩,⟨(R Z1471 u30 30),(R Z5524 u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2635,(R (R Z6790 u47 47) u111 111),Z2635,Z2635⟩,⟨Z3540,(R (R Z7486 u47 47) u111 111),Z3540,Z3540⟩⟩,⟨⟨(R Z755 u111 111),Z4978,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨Z1724,(R Z5831 u109 109),Z1724,Z1724⟩,⟨(R u117 Z2788 117),(R Z6991 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3803,(R Z7708 u46 46),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4196 u27 27) u91 91),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1065 117),(R (R Z5212 u27 27) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1984,Z6330,Z1984,Z1984⟩,⟨(R u60 (R u57 Z3002 57) 60),(R (R (R Z7164 u47 47) u74 74) u111 111),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z332,Z4705,Z332,Z332⟩,⟨Z1211,Z5417,Z1211,Z1211⟩,⟨(R u112 Z2275 112),(R Z6666 u104 104),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3341,(R (R Z7384 u46 46) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u68 Z592 68),(R Z4903 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1498,Z5558,Z1498,Z1498⟩,⟨(R u60 Z2680 60),(R (R Z6842 u30 30) u104 104),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3620,Z7567,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z849 65),Z5020,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z6042,Z1765,Z1765⟩,⟨(R u117 Z2846 117),(R (R (R Z7031 u46 46) u47 47) u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3864,(R (R Z7737 u30 30) u46 46),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4290,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1110,Z5257,Z1110,Z1110⟩,⟨Z2083,(R Z6398 u64 64),Z2083,Z2083⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7224 u47 47) u111 111),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4769 u27 27) u78 78) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),(R (R Z5452 u27 27) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2496 112),(R Z6734 u74 74),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3417,Z7435,Z3417,Z3417⟩⟩,⟨⟨Z653,Z4926,Z653,Z653⟩,⟨(R u32 Z1562 32),(R Z5686 u109 109),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u53 Z2731 53),(R Z6877 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3708,(R (R Z7640 u47 47) u111 111),Z3708,Z3708⟩⟩,⟨⟨Z913,Z5072,Z913,Z913⟩,⟨(R u4 Z1825 4),(R Z6122 u74 74),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 Z2914 57),(R (R Z7058 u30 30) u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3886,(R Z7775 u64 64),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4056,(R (R (R (R Z7837 u46 46) u47 47) u104 104) u111 111),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z5129,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1888 53),(R Z6210 u104 104),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u121 Z2938 121),(R (R Z7108 u30 30) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4367 u27 27) u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1151,(R (R Z5318 u27 27) u91 91),Z1151,Z1151⟩,⟨Z2173,Z6514,Z2173,Z2173⟩,⟨Z3207,(R Z7297 u30 30),Z3207,Z3207⟩⟩,⟨⟨Z464,(R Z4817 u78 78),Z464,Z464⟩,⟨(R u60 (R u32 Z1407 32) 60),(R (R (R Z5482 u27 27) u91 91) u109 109),(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2599,Z6774,Z2599,Z2599⟩,⟨Z3491,Z7463,Z3491,Z3491⟩⟩,⟨⟨Z732,(R (R (R Z4958 u27 27) u91 91) u109 109),Z732,Z732⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5766 u109 109),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u53 Z2760 53),(R Z6958 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3763,(R Z7688 u30 30),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4143,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,(R Z5171 u109 109),Z1023,Z1023⟩,⟨Z1959,(R Z6278 u46 46),Z1959,Z1959⟩,⟨(R u57 Z2955 57),(R (R (R Z7136 u30 30) u64 64) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z281,Z4551,Z281,Z281⟩,⟨Z1176,Z5367,Z1176,Z1176⟩,⟨Z2235,(R Z6598 u64 64),Z2235,Z2235⟩,⟨(R Z3263 u111 111),(R Z7349 u46 46),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4866 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1475,Z5532,Z1475,Z1475⟩,⟨Z2648,(R Z6808 u30 30),Z2648,Z2648⟩,⟨Z3566,Z7510,Z3566,Z3566⟩⟩,⟨⟨Z760,Z4997,Z760,Z760⟩,⟨Z1736,Z5970,Z1736,Z1736⟩,⟨(R u53 Z2818 53),(R (R (R Z6998 u30 30) u47 47) u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3830,(R (R Z7715 u47 47) u111 111),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4214,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1082,(R (R Z5217 u27 27) u91 91),Z1082,Z1082⟩,⟨Z2022,(R (R Z6340 u47 47) u111 111),Z2022,Z2022⟩,⟨(R u121 Z3036 121),(R (R (R (R Z7171 u47 47) u64 64) u74 74) u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4740 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u120 Z1221 120),(R (R Z5422 u27 27) u91 91),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6682,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3355,(R (R Z7394 u46 46) u64 64),Z3355,Z3355⟩⟩,⟨⟨Z603,Z4907,Z603,Z603⟩,⟨Z1535,Z5576,Z1535,Z1535⟩,⟨(R u120 Z2698 120),(R Z6846 u30 30),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3671,(R Z7578 u30 30),Z3671,Z3671⟩⟩,⟨⟨Z873,(R Z5030 u109 109),Z873,Z873⟩,⟨Z1797,Z6058,Z1797,Z1797⟩,⟨(R u120 Z2892 120),(R Z7036 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩,⟨Z3874,(R (R (R Z7745 u30 30) u47 47) u111 111),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4310,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1117,Z5266,Z1117,Z1117⟩,⟨(R u57 Z2100 57),Z6422,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7245 u47 47) u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z387,(R Z4789 u78 78),Z387,Z387⟩,⟨Z1302,(R (R (R Z5456 u27 27) u91 91) u109 109),Z1302,Z1302⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6739 u74 74),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3424,(R (R Z7441 u47 47) u111 111),Z3424,Z3424⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4932,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1573,Z5708,Z1573,Z1573⟩,⟨(R u117 Z2737 117),(R (R Z6895 u74 74) u104 104),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3715,(R Z7647 u30 30),Z3715,Z3715⟩⟩,⟨⟨Z917,(R Z5080 u109 109),Z917,Z917⟩,⟨(R u4 Z1833 4),(R Z6138 u74 74),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 Z2919 57),(R (R (R Z7065 u47 47) u74 74) u111 111),(R u57 Z2919 57),(R u57 Z2919 57)⟩,⟨(R Z3988 u78 78),(R (R (R Z7791 u46 46) u47 47) u111 111),(R Z3988 u78 78),(R Z3988 u78 78)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4002 u78 78),(R (R (R Z7805 u47 47) u104 104) u111 111),(R u1 Z8 1)⟩,⟨Z956,(R (R Z5092 u27 27) u91 91),Z956,Z956⟩,⟨(R u68 Z1848 68),(R (R Z6153 u46 46) u74 74),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u57 Z2927 57),(R Z7073 u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4328 u27 27) u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1123,(R Z5286 u109 109),Z1123,Z1123⟩,⟨(R u121 Z2123 121),Z6450,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7262 u47 47) u111 111),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4801 u27 27) u78 78) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1315,(R (R Z5464 u27 27) u91 91),Z1315,Z1315⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z6745 u47 47) u74 74) u111 111),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3455,(R (R Z7449 u30 30) u46 46),Z3455,Z3455⟩⟩,⟨⟨Z706,Z4940,Z706,Z706⟩,⟨(R (R Z1600 u91 91) u96 96),Z5719,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u117 Z2743 117),(R (R Z6914 u47 47) u111 111),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3725,(R Z7656 u46 46),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4076,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u111 111),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),Z5139,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 Z1909 117),Z6226,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2944 121),(R (R Z7122 u74 74) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z248,Z4398,Z248,Z248⟩,⟨Z1160,Z5329,Z1160,Z1160⟩,⟨(R Z2186 u74 74),(R Z6534 u30 30),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z3233 u64 64),(R Z7303 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z526,(R Z4840 u78 78),Z526,Z526⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R Z5497 u27 27) u91 91),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2608,Z6781,Z2608,Z2608⟩,⟨Z3503,(R Z7474 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z739,Z4967,Z739,Z739⟩,⟨(R u65 Z1692 65),(R Z5790 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6975,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3782,(R (R (R Z7694 u30 30) u47 47) u111 111),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4166,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1043 53),Z5198,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R Z1971 u104 104),(R Z6290 u64 64),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2980 121),(R Z7143 u74 74),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z316,Z4585,Z316,Z316⟩,⟨Z1181,Z5380,Z1181,Z1181⟩,⟨(R Z2241 u111 111),Z6634,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3317,(R (R (R Z7359 u30 30) u47 47) u111 111),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4877 u78 78) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1484,Z5541,Z1484,Z1484⟩,⟨Z2661,(R Z6829 u30 30),Z2661,Z2661⟩,⟨Z3594,(R (R Z7519 u47 47) u111 111),Z3594,Z3594⟩⟩,⟨⟨(R u112 Z793 112),(R Z5004 u109 109),(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1750,(R Z6016 u46 46),Z1750,Z1750⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7015 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3841,(R Z7723 u46 46),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4250,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1101 u30 30),Z5226,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2029 u111 111),(R Z6362 u30 30),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u60 Z3062 60),(R Z7198 u46 46),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4753 u27 27) u78 78) u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u57 Z1244 57),(R (R Z5430 u27 27) u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u112 Z2385 112),(R (R (R Z6706 u47 47) u64 64) u111 111),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3376,(R Z7419 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z637,Z4916,Z637,Z637⟩,⟨(R (R Z1550 u78 78) u96 96),Z5663,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u53 Z2721 53),(R (R Z6853 u47 47) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3684,(R Z7601 u46 46),Z3684,Z3684⟩⟩,⟨⟨Z894,Z5046,Z894,Z894⟩,⟨Z1808,(R (R Z6090 u47 47) u111 111),Z1808,Z1808⟩,⟨(R u120 Z2903 120),(R (R Z7047 u74 74) u104 104),(R u120 Z2903 120),(R u120 Z2903 120)⟩,⟨Z3879,(R (R (R Z7760 u30 30) u47 47) u111 111),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4011 u78 78),(R (R Z7814 u46 46) u64 64),(R u1 Z12 1)⟩,⟨(R Z968 u91 91),(R (R Z5097 u27 27) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1860 68),(R Z6162 u74 74),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u121 Z2931 121),(R (R (R Z7079 u47 47) u74 74) u111 111),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4346 u27 27) u91 91),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1127,Z5302,Z1127,Z1127⟩,⟨Z2140,(R Z6480 u46 46),Z2140,Z2140⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R (R Z7280 u47 47) u104 104) u111 111),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R (R Z4805 u27 27) u78 78) u91 91) u109 109),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1335 u74 74),(R (R Z5471 u27 27) u91 91),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6758 u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3469,(R Z7455 u104 104),Z3469,Z3469⟩⟩,⟨⟨Z711,Z4950,Z711,Z711⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5731 u109 109),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u117 Z2748 117),Z6934,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3733,(R Z7666 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4092 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R Z5149 u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1931,Z6242,Z1931,Z1931⟩,⟨(R u60 (R u57 Z2948 57) 60),(R (R Z7127 u64 64) u74 74),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨Z254,Z4474,Z254,Z254⟩,⟨Z1165,Z5354,Z1165,Z1165⟩,⟨(R Z2210 u47 47),(R (R (R Z6558 u30 30) u47 47) u111 111),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3244,(R Z7328 u46 46),Z3244,Z3244⟩⟩,⟨⟨(R Z543 u91 91),(R Z4850 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1447,(R (R Z5508 u27 27) u91 91),Z1447,Z1447⟩,⟨Z2613,(R Z6787 u104 104),Z2613,Z2613⟩,⟨Z3531,(R (R Z7480 u47 47) u111 111),Z3531,Z3531⟩⟩,⟨⟨Z748,(R Z4971 u109 109),Z748,Z748⟩,⟨Z1706,Z5809,Z1706,Z1706⟩,⟨(R u117 Z2785 117),(R Z6982 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3789,(R (R Z7702 u47 47) u111 111),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4190,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1059 117),(R (R Z5208 u27 27) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1975,Z6306,Z1975,Z1975⟩,⟨Z2999,(R (R (R Z7155 u47 47) u74 74) u111 111),Z2999,Z2999⟩⟩,⟨⟨Z328,Z4599,Z328,Z328⟩,⟨(R u32 Z1190 32),(R Z5391 u109 109),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u112 Z2269 112),(R Z6654 u104 104),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3333,(R Z7369 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u68 Z581 68),(R Z4893 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1495,Z5550,Z1495,Z1495⟩,⟨(R u60 Z2668 60),(R (R Z6836 u47 47) u111 111),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3614,(R (R Z7527 u30 30) u46 46),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z819 1),Z5012,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1762,(R Z6030 u74 74),Z1762,Z1762⟩,⟨(R u117 Z2843 117),(R Z7021 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3860,(R (R Z7729 u46 46) u64 64),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4274,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1105,Z5247,Z1105,Z1105⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6386 u46 46),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R Z7212 u47 47) u111 111),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4760 u78 78) u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1256 u27 27),(R (R (R Z5446 u27 27) u91 91) u109 109),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R (R Z2399 u78 78) u109 109),(R Z6725 u104 104),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3390,(R (R Z7431 u47 47) u111 111),Z3390,Z3390⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4922 u27 27) u91 91),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1556 32),Z5678,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u53 Z2726 53),(R (R (R Z6871 u47 47) u104 104) u111 111),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3692,(R (R (R Z7631 u47 47) u64 64) u111 111),Z3692,Z3692⟩⟩,⟨⟨Z901,Z5064,Z901,Z901⟩,⟨Z1816,(R Z6110 u74 74),Z1816,Z1816⟩,⟨(R u120 (R Z2909 u104 104) 120),(R Z7051 u74 74),(R u120 (R Z2909 u104 104) 120),(R u120 (R Z2909 u104 104) 120)⟩,⟨Z3883,(R (R (R (R Z7767 u30 30) u47 47) u64 64) u111 111),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4046 u78 78),(R (R (R Z7831 u47 47) u64 64) u111 111),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z5107 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1874 53),Z6182,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u121 Z2935 121),(R (R Z7091 u46 46) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4364 u27 27) u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1135,(R (R Z5313 u27 27) u91 91),Z1135,Z1135⟩,⟨(R Z2161 u46 46),Z6498,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3204,(R (R Z7290 u47 47) u111 111),Z3204,Z3204⟩⟩,⟨⟨Z459,(R (R (R Z4812 u27 27) u78 78) u91 91),Z459,Z459⟩,⟨(R Z1339 u74 74),(R (R Z5476 u27 27) u91 91),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2581,Z6768,Z2581,Z2581⟩,⟨Z3475,Z7459,Z3475,Z3475⟩⟩,⟨⟨Z719,(R (R Z4955 u27 27) u91 91),Z719,Z719⟩,⟨(R u32 Z1623 32),(R Z5753 u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u117 Z2752 117),(R (R Z6943 u47 47) u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3739,(R (R (R Z7682 u46 46) u47 47) u111 111),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4126,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z5164,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1949 u46 46),Z6266,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z2952 57),(R (R (R Z7133 u30 30) u46 46) u74 74),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z276 u78 78),Z4510,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1173,Z5363,Z1173,Z1173⟩,⟨Z2224,(R Z6588 u46 46),Z2224,Z2224⟩,⟨Z3259,(R Z7343 u30 30),Z3259,Z3259⟩⟩,⟨⟨(R u4 Z548 4),(R Z4857 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1472 u30 30),Z5526,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2637,Z6791,Z2637,Z2637⟩,⟨Z3550,(R (R (R Z7487 u47 47) u64 64) u111 111),Z3550,Z3550⟩⟩,⟨⟨(R Z756 u111 111),Z4991,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1726,(R Z5837 u109 109),Z1726,Z1726⟩,⟨(R u117 Z2789 117),(R (R Z6995 u30 30) u104 104),(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3806,(R (R Z7709 u47 47) u111 111),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4198,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u117 Z1067 117),(R (R Z5213 u27 27) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1998 u47 47),(R Z6334 u46 46),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z3010 57),(R (R Z7166 u64 64) u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z333,Z4707,Z333,Z333⟩,⟨(R u120 Z1212 120),(R (R Z5419 u27 27) u91 91),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u112 Z2279 112),(R (R Z6670 u64 64) u104 104),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3351,(R (R Z7389 u47 47) u111 111),Z3351,Z3351⟩⟩,⟨⟨(R Z595 u74 74),Z4904,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1499,(R Z5560 u109 109),Z1499,Z1499⟩,⟨(R u60 Z2681 60),(R Z6843 u30 30),(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3637,(R Z7574 u46 46),Z3637,Z3637⟩⟩,⟨⟨(R u65 Z851 65),(R Z5021 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,Z6046,Z1782,Z1782⟩,⟨(R u117 Z2847 117),(R (R Z7033 u46 46) u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3866,(R (R (R Z7738 u30 30) u47 47) u111 111),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4291,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1113,Z5258,Z1113,Z1113⟩,⟨(R u57 Z2086 57),Z6402,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7235 u47 47) u111 111),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4773 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1279 121),(R (R Z5453 u27 27) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2499 112),(R Z6736 u74 74),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3418,(R Z7438 u104 104),Z3418,Z3418⟩⟩,⟨⟨Z654,Z4927,Z654,Z654⟩,⟨(R u32 Z1563 32),Z5697,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u53 Z2732 53),(R (R (R Z6878 u46 46) u47 47) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3710,Z7641,Z3710,Z3710⟩⟩,⟨⟨Z914,Z5076,Z914,Z914⟩,⟨(R u4 Z1827 4),(R Z6126 u74 74),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 Z2916 57),(R Z7059 u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨(R Z3979 u78 78),(R Z7787 u46 46),(R Z3979 u78 78),(R Z3979 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4061 u27 27) u91 91),(R (R (R Z7840 u47 47) u104 104) u111 111),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R Z5130 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1891 53),Z6214,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u121 Z2940 121),(R (R Z7114 u46 46) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z225,(R (R Z4368 u27 27) u91 91),Z225,Z225⟩,⟨Z1153,(R (R (R Z5319 u27 27) u91 91) u109 109),Z1153,Z1153⟩,⟨Z2176,(R Z6518 u46 46),Z2176,Z2176⟩,⟨Z3208,Z7298,Z3208,Z3208⟩⟩,⟨⟨Z466,(R (R Z4818 u78 78) u109 109),Z466,Z466⟩,⟨(R u60 (R u32 Z1412 32) 60),(R (R (R Z5483 u27 27) u91 91) u109 109),(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨Z2600,(R Z6775 u46 46),Z2600,Z2600⟩,⟨Z3495,(R Z7464 u46 46),Z3495,Z3495⟩⟩,⟨⟨Z733,(R (R Z4960 u27 27) u91 91),Z733,Z733⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R Z5767 u109 109),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u53 Z2761 53),Z6960,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3775,(R Z7689 u30 30),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4146,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),Z5186,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1967,(R Z6280 u46 46),Z1967,Z1967⟩,⟨(R u57 Z2956 57),(R (R Z7139 u74 74) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z291,Z4554,Z291,Z291⟩,⟨Z1177,Z5368,Z1177,Z1177⟩,⟨(R Z2236 u111 111),(R (R Z6618 u47 47) u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u120 Z3292 120),(R (R Z7350 u47 47) u111 111),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4867 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1476,Z5533,Z1476,Z1476⟩,⟨Z2649,(R Z6814 u46 46),Z2649,Z2649⟩,⟨Z3570,(R Z7511 u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u32 Z761 32),Z5000,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1739,Z5986,Z1739,Z1739⟩,⟨(R u53 Z2819 53),(R Z7005 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3833,(R Z7717 u64 64),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4218,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1088,(R (R Z5220 u27 27) u91 91),Z1088,Z1088⟩,⟨(R (R Z2024 u104 104) u111 111),Z6342,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 Z3037 121),(R Z7184 u46 46),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4742 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u120 Z1224 120),(R (R (R Z5423 u27 27) u91 91) u109 109),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6686 u64 64),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3357,(R (R (R Z7396 u47 47) u64 64) u111 111),Z3357,Z3357⟩⟩,⟨⟨Z609,Z4910,Z609,Z609⟩,⟨Z1544,Z5586,Z1544,Z1544⟩,⟨(R u120 Z2699 120),(R (R Z6847 u30 30) u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3674,Z7586,Z3674,Z3674⟩⟩,⟨⟨Z879,(R Z5031 u109 109),Z879,Z879⟩,⟨Z1799,Z6074,Z1799,Z1799⟩,⟨(R u120 Z2894 120),(R Z7038 u74 74),(R u120 Z2894 120),(R u120 Z2894 120)⟩,⟨Z3875,(R (R Z7747 u30 30) u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z175,Z4311,Z175,Z175⟩,⟨Z1118,Z5267,Z1118,Z1118⟩,⟨(R u57 Z2102 57),(R Z6426 u104 104),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7247 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4791 u78 78) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1310 u30 30),(R (R Z5458 u27 27) u91 91),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z6740 u74 74),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3425,(R Z7443 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4935,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1593,(R Z5709 u109 109),Z1593,Z1593⟩,⟨(R u117 Z2738 117),(R (R Z6897 u46 46) u74 74),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3716,(R (R Z7648 u30 30) u46 46),Z3716,Z3716⟩⟩,⟨⟨(R Z938 u27 27),Z5087,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u4 Z1834 4),(R Z6140 u74 74),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 Z2920 57),(R Z7066 u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R Z7793 u46 46) u64 64),(R (R (R Z3990 u27 27) u78 78) u91 91),(R (R (R Z3990 u27 27) u78 78) u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4003 u78 78),(R Z7806 u104 104),(R u1 Z9 1)⟩,⟨(R Z964 u91 91),(R (R Z5093 u27 27) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1853 68),(R (R Z6154 u46 46) u74 74),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u57 Z2928 57),(R (R Z7076 u74 74) u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z188 1),(R (R Z4330 u27 27) u91 91),(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1124,(R Z5287 u109 109),Z1124,Z1124⟩,⟨(R u121 Z2125 121),(R Z6454 u30 30),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7264 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4802 u27 27) u78 78) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1325,(R (R (R Z5465 u27 27) u91 91) u109 109),Z1325,Z1325⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6746 u74 74),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3456,(R (R (R Z7450 u30 30) u47 47) u111 111),Z3456,Z3456⟩⟩,⟨⟨Z707,Z4941,Z707,Z707⟩,⟨(R (R Z1601 u91 91) u96 96),Z5723,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u117 Z2744 117),(R Z6916 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3727,(R (R Z7657 u47 47) u111 111),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4081,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),(R Z5140 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1913 117),Z6234,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2945 121),(R Z7123 u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z249,Z4414,Z249,Z249⟩,⟨Z1161,Z5331,Z1161,Z1161⟩,⟨(R Z2187 u74 74),(R (R Z6546 u30 30) u104 104),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7304 u47 47) u111 111),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z532,(R (R Z4841 u78 78) u109 109),Z532,Z532⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5498 u27 27) u91 91),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2609,Z6782,Z2609,Z2609⟩,⟨Z3505,(R (R Z7475 u46 46) u104 104),Z3505,Z3505⟩⟩,⟨⟨Z742,Z4968,Z742,Z742⟩,⟨(R u65 Z1698 65),(R Z5794 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6976 u104 104),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3784,(R (R Z7696 u30 30) u64 64),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4170,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1053 117),Z5199,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1972 u104 104),Z6294,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2981 121),(R (R Z7144 u64 64) u74 74),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z317,Z4586,Z317,Z317⟩,⟨Z1182,Z5381,Z1182,Z1182⟩,⟨Z2242,(R Z6638 u46 46),Z2242,Z2242⟩,⟨Z3319,(R Z7364 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4878 u78 78) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1485,Z5542,Z1485,Z1485⟩,⟨Z2662,(R Z6833 u104 104),Z2662,Z2662⟩,⟨Z3595,Z7520,Z3595,Z3595⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5006,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1755,(R (R Z6018 u47 47) u111 111),Z1755,Z1755⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7017,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3854,(R (R Z7724 u47 47) u111 111),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4254 u27 27) u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1102 u30 30),(R Z5227 u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z2051 u48 48) u56 56),Z6366,(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u60 Z3072 60),(R (R Z7199 u47 47) u111 111),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4757 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1245 57),(R (R Z5443 u27 27) u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u112 Z2386 112),(R Z6710 u64 64),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3378,(R Z7424 u30 30),Z3378,Z3378⟩⟩,⟨⟨Z639,Z4919,Z639,Z639⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5664 u109 109),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u53 Z2722 53),Z6854,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3686,(R Z7604 u64 64),Z3686,Z3686⟩⟩,⟨⟨Z895,Z5049,Z895,Z895⟩,⟨Z1813,(R Z6098 u64 64),Z1813,Z1813⟩,⟨(R u120 (R Z2906 u104 104) 120),(R Z7048 u74 74),(R u120 (R Z2906 u104 104) 120),(R u120 (R Z2906 u104 104) 120)⟩,⟨Z3880,(R (R Z7762 u30 30) u64 64),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4014 u78 78),(R (R (R Z7816 u47 47) u64 64) u111 111),(R u1 Z13 1)⟩,⟨(R Z969 u91 91),(R (R Z5100 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1864 68),(R (R Z6166 u64 64) u74 74),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u121 Z2932 121),(R Z7080 u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4361 u27 27) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1128,Z5305,Z1128,Z1128⟩,⟨Z2151,(R (R Z6482 u47 47) u111 111),Z2151,Z2151⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7284 u47 47) u111 111),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z436 u74 74),(R (R (R Z4807 u27 27) u78 78) u91 91),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1336,(R (R Z5472 u27 27) u91 91),Z1336,Z1336⟩,⟨Z2560,(R (R Z6761 u47 47) u111 111),Z2560,Z2560⟩,⟨Z3470,Z7456,Z3470,Z3470⟩⟩,⟨⟨Z713,Z4951,Z713,Z713⟩,⟨(R u32 Z1611 32),Z5742,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2749 117),Z6939,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3735,(R (R Z7670 u47 47) u111 111),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4113,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z5156,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,Z6250,Z1937,Z1937⟩,⟨(R u60 (R u57 Z2949 57) 60),(R (R Z7128 u30 30) u74 74),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨Z264,Z4478,Z264,Z264⟩,⟨Z1167,(R Z5355 u109 109),Z1167,Z1167⟩,⟨(R Z2212 u47 47),(R (R (R Z6560 u30 30) u47 47) u111 111),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3246,(R Z7333 u30 30),Z3246,Z3246⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4851 u78 78) u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R Z1469 u30 30),Z5521,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2623,Z6788,Z2623,Z2623⟩,⟨Z3534,(R (R (R Z7483 u46 46) u47 47) u111 111),Z3534,Z3534⟩⟩,⟨⟨(R Z753 u111 111),Z4973,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1712,(R Z5826 u109 109),Z1712,Z1712⟩,⟨(R u117 Z2786 117),Z6985,(R u117 Z2786 117),(R u117 Z2786 117)⟩,⟨Z3791,(R Z7704 u64 64),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4194 u27 27) u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5210 u27 27) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1976 u104 104),(R Z6310 u30 30),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u60 (R u57 Z3000 57) 60),(R (R (R (R Z7160 u47 47) u74 74) u104 104) u111 111),(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z329,(R Z4643 u109 109),Z329,Z329⟩,⟨(R Z1205 u56 56),(R Z5396 u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2270,(R (R Z6658 u46 46) u104 104),Z2270,Z2270⟩,⟨Z3337,(R Z7373 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z589 68),(R Z4896 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1496,(R Z5551 u109 109),Z1496,Z1496⟩,⟨(R u60 Z2674 60),(R Z6838 u64 64),(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3615,(R (R (R Z7528 u30 30) u47 47) u111 111),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z840 65),Z5015,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1763,Z6034,Z1763,Z1763⟩,⟨(R u117 Z2844 117),(R (R Z7028 u47 47) u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3861,(R (R (R Z7731 u47 47) u64 64) u111 111),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4275,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1107,(R Z5250 u109 109),Z1107,Z1107⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z6390 u47 47) u111 111),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u60 Z3076 60),Z7216,(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4766 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),(R (R Z5448 u27 27) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 Z2492 112),(R Z6727 u46 46),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3413,(R Z7433 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4923,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1557 32),Z5679,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u53 Z2728 53),(R (R Z6873 u64 64) u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3696,(R Z7637 u104 104),Z3696,Z3696⟩⟩,⟨⟨Z908,(R Z5065 u109 109),Z908,Z908⟩,⟨Z1817,(R Z6114 u74 74),Z1817,Z1817⟩,⟨(R u120 (R Z2910 u104 104) 120),(R Z7053 u74 74),(R u120 (R Z2910 u104 104) 120),(R u120 (R Z2910 u104 104) 120)⟩,⟨Z3884,(R Z7772 u46 46),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4047 u78 78),(R (R (R Z7834 u47 47) u104 104) u111 111),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),Z5114,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1879 53),Z6190,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2936 121),(R (R Z7097 u30 30) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4365 u27 27) u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1137,(R (R Z5316 u27 27) u91 91),Z1137,Z1137⟩,⟨Z2164,Z6506,Z2164,Z2164⟩,⟨Z3205,(R (R (R Z7291 u47 47) u64 64) u111 111),Z3205,Z3205⟩⟩,⟨⟨Z461,(R Z4814 u78 78),Z461,Z461⟩,⟨(R Z1340 u74 74),(R (R Z5479 u27 27) u91 91),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2582,(R Z6769 u30 30),Z2582,Z2582⟩,⟨Z3488,(R Z7460 u64 64),Z3488,Z3488⟩⟩,⟨⟨Z722,(R (R Z4956 u27 27) u91 91),Z722,Z722⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5759,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u53 Z2758 53),(R Z6945 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3741,(R (R (R Z7686 u47 47) u64 64) u111 111),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4130 u27 27) u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5167 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1955,(R Z6270 u104 104),Z1955,Z1955⟩,⟨(R u57 Z2953 57),(R (R (R (R Z7134 u30 30) u47 47) u74 74) u111 111),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z279 u78 78),Z4513,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1174,Z5364,Z1174,Z1174⟩,⟨Z2225,(R (R Z6592 u47 47) u111 111),Z2225,Z2225⟩,⟨(R Z3260 u111 111),(R Z7347 u104 104),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4862 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1473,Z5530,Z1473,Z1473⟩,⟨Z2639,(R Z6792 u64 64),Z2639,Z2639⟩,⟨Z3555,(R Z7497 u46 46),Z3555,Z3555⟩⟩,⟨⟨(R Z757 u111 111),(R Z4994 u109 109),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1729,Z5868,Z1729,Z1729⟩,⟨Z2806,(R Z6996 u30 30),Z2806,Z2806⟩,⟨Z3809,Z7710,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4206,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1069 117),(R (R (R Z5214 u27 27) u91 91) u109 109),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2003 u47 47),(R Z6336 u46 46),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z3011 57),(R (R (R (R Z7167 u46 46) u47 47) u74 74) u111 111),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z334,(R (R (R Z4736 u27 27) u78 78) u91 91),Z334,Z334⟩,⟨(R u120 Z1215 120),(R (R Z5420 u27 27) u91 91),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u112 Z2281 112),(R Z6674 u46 46),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3352,(R Z7391 u64 64),Z3352,Z3352⟩⟩,⟨⟨Z599,Z4905,Z599,Z599⟩,⟨Z1531,(R Z5564 u109 109),Z1531,Z1531⟩,⟨(R u120 Z2693 120),(R (R Z6844 u30 30) u46 46),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3641,Z7576,Z3641,Z3641⟩⟩,⟨⟨Z859,Z5027,Z859,Z859⟩,⟨Z1787,Z6050,Z1787,Z1787⟩,⟨(R u117 Z2848 117),(R (R Z7034 u47 47) u111 111),(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3868,(R Z7743 u30 30),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4306,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1114,Z5259,Z1114,Z1114⟩,⟨(R u57 Z2089 57),Z6406,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7238 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4782 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1280 121),(R (R Z5454 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6737 u74 74),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3420,Z7439,Z3420,Z3420⟩⟩,⟨⟨Z657,Z4928,Z657,Z657⟩,⟨Z1568,Z5701,Z1568,Z1568⟩,⟨(R u53 Z2735 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3712,(R Z7642 u64 64),Z3712,Z3712⟩⟩,⟨⟨Z915,Z5077,Z915,Z915⟩,⟨(R u4 Z1828 4),(R (R Z6130 u30 30) u74 74),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 Z2917 57),(R Z7063 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨(R Z3982 u78 78),(R (R Z7788 u47 47) u111 111),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4062 u27 27) u91 91),(R (R (R (R Z7841 u47 47) u64 64) u104 104) u111 111),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z5136,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1900 117),(R Z6218 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2941 121),(R (R Z7117 u64 64) u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z228,Z4377,Z228,Z228⟩,⟨Z1154,(R (R Z5325 u27 27) u91 91),Z1154,Z1154⟩,⟨Z2179,(R (R Z6522 u47 47) u111 111),Z2179,Z2179⟩,⟨Z3209,Z7299,Z3209,Z3209⟩⟩,⟨⟨Z493,(R Z4824 u78 78),Z493,Z493⟩,⟨(R u60 (R u32 Z1413 32) 60),(R (R (R Z5486 u27 27) u91 91) u109 109),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨Z2601,(R (R Z6776 u47 47) u111 111),Z2601,Z2601⟩,⟨Z3498,(R (R Z7465 u47 47) u111 111),Z3498,Z3498⟩⟩,⟨⟨Z734,(R (R Z4961 u27 27) u91 91),Z734,Z734⟩,⟨(R u1 Z1663 1),Z5778,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2762 53),Z6964,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3776,(R (R Z7691 u30 30) u104 104),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4150,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),Z5192,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1968,(R (R Z6282 u47 47) u111 111),Z1968,Z1968⟩,⟨(R u121 Z2977 121),(R Z7140 u74 74),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z301,(R Z4558 u109 109),Z301,Z301⟩,⟨Z1178,Z5372,Z1178,Z1178⟩,⟨(R Z2237 u111 111),Z6622,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u112 Z3293 112),(R Z7352 u64 64),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4870 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1478,(R Z5534 u109 109),Z1478,Z1478⟩,⟨Z2658,(R Z6819 u30 30),Z2658,Z2658⟩,⟨Z3589,(R Z7512 u30 30),Z3589,Z3589⟩⟩,⟨⟨(R u32 Z772 32),Z5001,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1743,(R Z6006 u104 104),Z1743,Z1743⟩,⟨(R u53 Z2820 53),(R (R Z7006 u47 47) u111 111),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3835,(R (R Z7719 u46 46) u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4222 u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1097 u30 30),(R (R Z5221 u27 27) u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2026 u104 104),(R Z6346 u64 64),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z3039 121),(R (R Z7185 u47 47) u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4749 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1229 u96 96),(R (R Z5425 u27 27) u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R (R Z6690 u46 46) u47 47) u111 111),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3359,(R Z7407 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z612,Z4911,Z612,Z612⟩,⟨(R (R Z1547 u78 78) u96 96),Z5653,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u120 Z2704 120),(R Z6850 u104 104),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3675,(R Z7592 u30 30),Z3675,Z3675⟩⟩,⟨⟨Z882,(R Z5034 u109 109),Z882,Z882⟩,⟨Z1802,(R Z6078 u104 104),Z1802,Z1802⟩,⟨(R u120 Z2896 120),(R Z7040 u74 74),(R u120 Z2896 120),(R u120 Z2896 120)⟩,⟨Z3876,(R (R (R Z7751 u30 30) u47 47) u111 111),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4314 u27 27) u91 91),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1119,Z5276,Z1119,Z1119⟩,⟨(R u121 Z2112 121),(R Z6434 u46 46),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7252 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4793 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1311 u30 30),(R (R Z5459 u27 27) u91 91),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R (R Z6742 u74 74) u104 104),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3427,(R Z7444 u30 30),Z3427,Z3427⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4936,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1594,Z5715,Z1594,Z1594⟩,⟨(R u117 Z2740 117),(R (R (R Z6898 u47 47) u74 74) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3719,(R (R (R Z7649 u30 30) u47 47) u111 111),Z3719,Z3719⟩⟩,⟨⟨(R Z941 u27 27),(R (R Z5088 u27 27) u91 91),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1836 4),(R Z6142 u74 74),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z2921 57),(R (R Z7067 u64 64) u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨(R (R (R Z3991 u27 27) u78 78) u91 91),(R (R (R Z7795 u47 47) u64 64) u111 111),(R (R (R Z3991 u27 27) u78 78) u91 91),(R (R (R Z3991 u27 27) u78 78) u91 91)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29032 ok29032)
