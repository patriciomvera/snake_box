import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s33390 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 125353251864604) (lf 90119) (lf 90119)) (node (lf 3825541159) (lf 1144001175226794014) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301325) (lf 1035944469373599828) (lf 121510062301325) (lf 121510062301325)) (node (lf 111830139851395718072385586) (lf 104463939911706) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11476770955) (lf 139646903238702) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169894) (lf 9371756731943835041836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 119311307530389) (lf 140752723214348) (lf 119311307530389) (lf 119311307530389)) (node (lf 3416479) (lf 114362497499206) (lf 3416479) (lf 3416479))) (node (node (lf 46732801187861) (lf 139646433361927) (lf 46732801187861) (lf 46732801187861)) (node (lf 11511025036863824265240) (lf 116554273030190) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690034775) (lf 140752723771472) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 936852088934760504) (lf 3522869) (lf 3522869))) (node (node (lf 34636696838159) (lf 963882476215304220) (lf 34636696838159) (lf 34636696838159)) (node (lf 7822338331541218279556) (lf 1026932871938015286) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 909421) (lf 1153018271159943182) (lf 909421) (lf 909421)) (lf 3506533))) (node (node (node (lf 1597579) (lf 86870478667806) (lf 1597579) (lf 1597579)) (node (lf 15637815465) (lf 1134993975837900830) (lf 15637815465) (lf 15637815465)) (node (lf 14027382927) (lf 117654187360342) (lf 14027382927) (lf 14027382927)) (node (lf 7986667575) (lf 127554355527716) (lf 7986667575) (lf 7986667575))) (node (node (lf 112709673787531) (lf 117656670355510) (lf 112709673787531) (lf 112709673787531)) (node (lf 11879678096) (lf 8486457131592242069548) (lf 11879678096) (lf 11879678096)) (node (lf 52232775720983) (lf 15234973722) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293453) (lf 127558247841886) (lf 3293453) (lf 3293453))) (node (node (lf 47832446984211) (lf 1144001175226662940) (lf 47832446984211) (lf 47832446984211)) (node (lf 103366039781530) (lf 138546787385390) (lf 103366039781530) (lf 103366039781530)) (node (lf 1585320401457315920) (lf 6493947545257412608012) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490115) (lf 990906280519008326) (lf 3490115) (lf 3490115))) (node (node (lf 855771350710796430) (lf 1035945568885194780) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 127008023044291) (lf 125351037190198) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958059) (lf 108861583835156) (lf 1958059) (lf 1958059)) (lf 3441009))) (node (node (node (lf 581639) (lf 1134993976442454046) (lf 581639) (lf 581639)) (node (lf 90673421184014633310388236) (lf 9371909846634584522782) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1071978770662473870) (lf 1144031961552912470) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1711436586065756268) (lf 14765391920) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1187857) (lf 112159112429644) (lf 1187857) (lf 1187857)) (node (lf 11363716797751741530148) (lf 1026915280557473836) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 999917878962176198) (lf 1022408385884373028) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3277083) (lf 1153018272770555942) (lf 3277083) (lf 3277083))) (node (node (lf 3825410069) (lf 112155286683676) (lf 3825410069) (lf 3825410069)) (node (lf 69823216672799) (lf 918833286473154612) (lf 69823216672799) (lf 69823216672799)) (node (lf 107598678076771388835266596) (lf 846766899294666764) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244369)) (node (node (lf 88253503491431971867082756) (lf 125351842578460) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15638012103) (lf 1144052852273938486) (lf 15638012103) (lf 15638012103)) (node (lf 16980484325) (lf 91269531746326) (lf 16980484325) (lf 16980484325)) (lf 3441021))) (node (node (node (lf 1384581) (lf 1144008871808172037) (lf 1384581) (lf 1384581)) (node (lf 103915460010125) (lf 1134993975838375966) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107619411) (lf 126451354222688) (lf 6107619411) (lf 6107619411)) (node (lf 14093884496544365527102) (lf 14899707998) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1812111379) (lf 126452897726560) (lf 1812111379) (lf 1812111379)) (node (lf 828761849185206420) (lf 1144013269854748718) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14564368585) (lf 855785090914435128) (lf 14564368585) (lf 14564368585)) (node (lf 3260711) (lf 972880885416919088) (lf 3260711) (lf 3260711))) (node (node (lf 10671579283) (lf 1026919677798285340) (lf 10671579283) (lf 10671579283)) (node (lf 14161584323) (lf 1135006070466101300) (lf 14161584323) (lf 14161584323)) (node (lf 1071984270166999206) (lf 96766553096206) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3391835)) (node (node (lf 30239724216359) (lf 774706003769131038) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 1144026463994593356) (lf 1679437) (lf 1679437)) (node (lf 2089199) (lf 846773497035620374) (lf 2089199) (lf 2089199)) (lf 94567060045852)))) (node (node (node (node (lf 548875) (lf 8926396444) (lf 548875) (lf 548875)) (node (lf 7046766629) (lf 810734800385507358) (lf 7046766629) (lf 7046766629)) (node (lf 130305886822541) (lf 1026937269984690260) (lf 130305886822541) (lf 130305886822541)) (node (lf 15168323762) (lf 118757591285786) (lf 15168323762) (lf 15168323762))) (node (node (lf 13624270987) (lf 918833288956182580) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 1026915279751790636) (lf 1450033) (lf 1450033)) (node (lf 121510599237829) (lf 15234924564) (lf 121510599237829) (lf 121510599237829)) (node (lf 3547567) (lf 17181491270) (lf 3547567) (lf 3547567))) (node (node (lf 83418980840616371656237060) (lf 86864505847836) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12819341491) (lf 117653784674350) (lf 12819341491) (lf 12819341491)) (node (lf 53332690001951) (lf 127558584336488) (lf 53332690001951) (lf 53332690001951)) (node (lf 3473719) (lf 999920075904106552) (lf 3473719) (lf 3473719))) (node (node (lf 10551960982613777399822) (lf 1135019264605519900) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412670172896167501956) (lf 116554675683382) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 909387) (lf 1153025967741452302) (lf 909387) (lf 909387)) (lf 3424615))) (node (node (node (lf 7158066364012550996100) (lf 86865042718727) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 918821191442595870) (lf 3154485291) (lf 3154485291)) (node (lf 14966939847) (lf 1135024762163773526) (lf 14966939847) (lf 14966939847)) (node (lf 17248755897) (lf 104464745218086) (lf 17248755897) (lf 17248755897))) (node (node (lf 918813498284261508) (lf 125351036895239) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691421747) (lf 963864884700430380) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151126) (lf 15235153968) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260687) (lf 846773497975144484) (lf 3260687) (lf 3260687))) (node (node (lf 118207768879251) (lf 918828887084204060) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980091053) (lf 1144040757645852718) (lf 16980091053) (lf 16980091053)) (node (lf 827491) (lf 101164465455116) (lf 827491) (lf 827491)) (node (lf 3342661) (lf 140752254009424) (lf 3342661) (lf 3342661))) (node (node (lf 999903581552427150) (lf 6443188252) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 5436416071) (lf 125351037239350) (lf 5436416071) (lf 5436416071)) (node (lf 1071986468854513834) (lf 122055723565076) (lf 1071986468854513834) (lf 1071986468854513834)) (lf 3359091))) (node (node (node (lf 1630343) (lf 94566925844524) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 1144001175227154462) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395921) (lf 7516979290) (lf 53331750395921) (lf 53331750395921)) (node (lf 141304224653533) (lf 12617973816) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 3288473613) (lf 1026937272199315540) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447603) (lf 9371981911925203976236) (lf 103916265447603) (lf 103916265447603)) (node (lf 999917328870719638) (lf 1044959919126413348) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3522845) (lf 999902482510102566) (lf 3522845) (lf 3522845))) (node (node (lf 12416393367) (lf 6442827804) (lf 12416393367) (lf 12416393367)) (node (lf 4228325425) (lf 954862083089530932) (lf 4228325425) (lf 4228325425)) (node (lf 1062977070778040484) (lf 846777894411108364) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3473749)) (node (node (lf 99517413499043) (lf 1135033558256893980) (lf 99517413499043) (lf 99517413499043)) (node (lf 14564335817) (lf 8486457149184428113996) (lf 14564335817) (lf 14564335817)) (node (lf 16980484269) (lf 104463671476246) (lf 16980484269) (lf 16980484269)) (lf 3359103))) (node (node (node (lf 1646737) (lf 8925921326) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486564) (lf 94561624244268) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916739) (lf 139646433362016) (lf 14295916739) (lf 14295916739)) (node (lf 141304358756543) (lf 114361960628286) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 10403094675) (lf 139647037456480) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930775) (lf 6040240174) (lf 34638441930775) (lf 34638441930775)) (node (lf 12765696389844703002698) (lf 127558584074344) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3440941) (lf 990896383437815856) (lf 3440941) (lf 3440941))) (node (node (lf 1279038238836817932) (lf 1144013269854748700) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 98963563479092) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 107761669537806) (lf 62129454243941) (lf 62129454243941)) (lf 3539291)) (node (node (lf 88858040197222780681601030) (lf 9297933719155262193694) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124497688531386436) (lf 8486529206778466173004) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510795824) (lf 7674674279463350894614) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 98964972404764)))) (node (node (node (node (lf 1204357) (lf 138547525812252) (lf 1204357) (lf 1204357)) (node (lf 11342766245) (lf 918821190502891550) (lf 11342766245) (lf 11342766245)) (node (lf 8707800064226900869260) (lf 1144030862041153620) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852564565) (lf 17181130778) (lf 7852564565) (lf 7852564565))) (node (node (lf 1155085) (lf 1026919680013271092) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 7822338316140471222316) (lf 7583703087) (lf 7583703087)) (node (lf 990910679573217476) (lf 1022425976996937748) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3227913) (lf 127557308317776) (lf 3227913) (lf 3227913))) (node (node (lf 810731505810817156) (lf 954849988058529820) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12685041819) (lf 1135024762163740718) (lf 12685041819) (lf 12685041819)) (node (lf 69825364451359) (lf 78074720927756) (lf 69825364451359) (lf 69825364451359)) (node (lf 3350935) (lf 140751985410136) (lf 3350935) (lf 3350935))) (node (node (lf 122606218076311) (lf 116554675683356) (lf 122606218076311) (lf 122606218076311)) (node (lf 12027664485213765386246) (lf 117653784674358) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 614443) (lf 84672327663636) (lf 614443) (lf 614443)) (lf 3359083))) (node (node (node (lf 565253) (lf 963857190736281630) (lf 565253) (lf 565253)) (node (lf 1417387) (lf 9371864810638310735902) (lf 1417387) (lf 1417387)) (node (lf 14966907023) (lf 117655261151318) (lf 14966907023) (lf 14966907023)) (node (lf 17181638840) (lf 17181229094) (lf 17181638840) (lf 17181638840))) (node (node (lf 81604190059559036492267526) (lf 7516635143) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1482931) (lf 94564443177004) (lf 1482931) (lf 1482931)) (node (lf 119311441748119) (lf 15235317828) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293461) (lf 1153018272636338212) (lf 3293461) (lf 3293461))) (node (node (lf 7895918115861830975622) (lf 94564442800156) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309039) (lf 918833285130797108) (lf 4228309039) (lf 4228309039)) (node (lf 1876195) (lf 108861046964236) (lf 1876195) (lf 1876195)) (lf 3260743)) (node (node (lf 12013838499) (lf 138546787336220) (lf 12013838499) (lf 12013838499)) (node (lf 5973286981) (lf 139646433230902) (lf 5973286981) (lf 5973286981)) (node (lf 7584194637) (lf 990882087907393556) (lf 7584194637) (lf 7584194637)) (lf 3252619))) (node (node (node (lf 598057) (lf 954857687928700972) (lf 598057) (lf 598057)) (node (lf 95119232770189) (lf 1134993975838244894) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396716465226405969936) (lf 1144039658134208602) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 140754468831452) (lf 14765457464) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 11879456911) (lf 117656804655190) (lf 11879456911) (lf 11879456911)) (node (lf 103915996995733) (lf 918833285130780718) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332287348761) (lf 828759095103651888) (lf 53332287348761) (lf 53332287348761)) (node (lf 3522847) (lf 846777896827027504) (lf 3522847) (lf 3522847))) (node (node (lf 14564139161) (lf 138546786975772) (lf 14564139161) (lf 14564139161)) (node (lf 21475344432) (lf 963869282344288308) (lf 21475344432) (lf 21475344432)) (node (lf 1892455) (lf 81373390077966) (lf 1892455) (lf 1892455)) (lf 3473751)) (node (node (lf 125905692598437) (lf 1144052852273938460) (lf 125905692598437) (lf 125905692598437)) (node (lf 6107537483) (lf 963882476483821644) (lf 6107537483) (lf 6107537483)) (node (lf 7584211047) (lf 118757322850326) (lf 7584211047) (lf 7584211047)) (lf 3473791))) (node (node (node (lf 7379454317793767374980) (lf 117656670355502) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 94564040163372) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 963886882651390098) (lf 1144039658134306916) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 140754602934462) (lf 127556100358206) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 12013723795) (lf 1144039658604183652) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 138546787041326) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825607806998102042) (lf 140752723673156) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3408175) (lf 8560172052492199690288) (lf 3408175) (lf 3408175))) (node (node (lf 156132597465100) (lf 6040240156) (lf 156132597465100) (lf 156132597465100)) (node (lf 97926681115941660810297348) (lf 9371972909123995729972) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282128667113555558440) (lf 127552879132686) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3440993)) (node (node (lf 92370185240710) (lf 918821190502826014) (lf 92370185240710) (lf 92370185240710)) (node (lf 121510062301387) (lf 1144026463994773580) (lf 121510062301387) (lf 121510062301387)) (node (lf 958547) (lf 7674701301061115166742) (lf 958547) (lf 958547)) (lf 9060139036)))) (node (node (node (node (lf 1335431) (lf 139647037456412) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 86867861487646) (lf 11879653541) (lf 11879653541)) (node (lf 14966989003) (lf 9371981933915436531796) (lf 14966989003) (lf 14966989003)) (node (lf 8523800663) (lf 12617809956) (lf 8523800663) (lf 8523800663))) (node (node (lf 81000833945388945089052676) (lf 1135006070465789959) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494582086001678942224) (lf 9298077842039919706156) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 990910679573102740) (lf 1022435872735952918) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3178765) (lf 17181638744) (lf 3178765) (lf 3178765))) (node (node (lf 1237015) (lf 1026907583170199580) (lf 1237015) (lf 1237015)) (node (lf 12819194011) (lf 138546787336238) (lf 12819194011) (lf 12819194011)) (node (lf 140202699579551) (lf 6051198665889813790732) (lf 140202699579551) (lf 140202699579551)) (node (lf 3473729) (lf 7969930296323065118788) (lf 3473729) (lf 3473729))) (node (node (lf 105014031999119) (lf 1144030862041055260) (lf 105014031999119) (lf 105014031999119)) (node (lf 14430052551) (lf 117655261069366) (lf 14430052551) (lf 14430052551)) (node (lf 1941707) (lf 101165002326036) (lf 1941707) (lf 1941707)) (lf 3539307))) (node (node (node (lf 1613957) (lf 86868935032837) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 9371900839435329765406) (lf 1417261) (lf 1417261)) (node (lf 999913480043151502) (lf 9371972927815693402198) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1040507) (lf 107763951239216) (lf 1040507) (lf 1040507))) (node (node (lf 9731956875) (lf 139646432886791) (lf 9731956875) (lf 9731956875)) (node (lf 1466515) (lf 1026915279752134700) (lf 1466515) (lf 1466515)) (node (lf 122609976631495) (lf 1859804) (lf 122609976631495) (lf 122609976631495)) (node (lf 3277079) (lf 6789194543922755797030) (lf 3277079) (lf 3277079))) (node (node (lf 1253401) (lf 1135001672419213340) (lf 1253401) (lf 1253401)) (node (lf 8523341871) (lf 98963563135028) (lf 8523341871) (lf 8523341871)) (node (lf 1876069) (lf 122055186694156) (lf 1876069) (lf 1876069)) (lf 3440973)) (node (node (lf 8338730055520019054755) (lf 7516979228) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047159881) (lf 126451354222646) (lf 7047159881) (lf 7047159881)) (node (lf 7315693613) (lf 990893083023835156) (lf 7315693613) (lf 7315693613)) (lf 3219847))) (node (node (node (lf 1384583) (lf 94566926385196) (lf 1384583) (lf 1384583)) (node (lf 130304007577765) (lf 9371972897029367824414) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912656949392) (lf 139646433362010) (lf 114912656949392) (lf 114912656949392)) (node (lf 2089087) (lf 12752224318) (lf 2089087) (lf 2089087))) (node (node (lf 14027202705) (lf 9060483162) (lf 14027202705) (lf 14027202705)) (node (lf 101716973625493) (lf 98962489376814) (lf 101716973625493) (lf 101716973625493)) (node (lf 12691792317210304249880) (lf 124809335144496) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260709) (lf 1153022671488221232) (lf 3260709) (lf 3260709))) (node (node (lf 50029725442067) (lf 954862082686615580) (lf 50029725442067) (lf 50029725442067)) (node (lf 4765294659) (lf 9371909858729212428340) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563297027211302) (lf 1153003977508569102) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3277145)) (node (node (lf 8412526037914533249156) (lf 7527046288075924013086) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758980291) (lf 9371909871923351961676) (lf 13758980291) (lf 13758980291)) (node (lf 7449927727) (lf 17181098006) (lf 7449927727) (lf 7449927727)) (lf 86870344319004))) (node (node (node (lf 1812062219) (lf 126452897726510) (lf 1812062219) (lf 1812062219)) (node (lf 61026184060967) (lf 1144008871808188460) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544308436063486623764) (lf 1144052852273938544) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162371) (lf 118760409858116) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 1144040758250029158) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825655861) (lf 112156629106734) (lf 3825655861) (lf 3825655861)) (node (lf 16913244372) (lf 1044959921408114758) (lf 16913244372) (lf 16913244372)) (node (lf 3391797) (lf 8560226095687728234544) (lf 3391797) (lf 3391797))) (node (node (lf 52228882915351) (lf 7516635164) (lf 52228882915351) (lf 52228882915351)) (node (lf 125908377182403) (lf 9372080995515052818484) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638257833) (lf 846773496498749454) (lf 15638257833) (lf 15638257833)) (lf 3375461)) (node (node (lf 126455045701766) (lf 1026907583170330654) (lf 126455045701766) (lf 126455045701766)) (node (lf 121510062301381) (lf 963886876006727764) (lf 121510062301381) (lf 121510062301381)) (node (lf 974931) (lf 91269800181786) (lf 974931) (lf 974931)) (lf 117656804573212))))) (node (node (node (node (node (lf 548871) (lf 125353386082332) (lf 548871) (lf 548871)) (node (lf 7046766631) (lf 810734797969588254) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323533) (lf 116555749474388) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859795) (lf 107762474844186) (lf 1859795) (lf 1859795))) (node (node (lf 13624254603) (lf 139647037456430) (lf 13624254603) (lf 13624254603)) (node (lf 91277957880799342247591950) (lf 954857684640120876) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 121510330785989) (lf 15234875406) (lf 121510330785989) (lf 121510330785989)) (node (lf 3449251) (lf 118760544075846) (lf 3449251) (lf 3449251))) (node (node (lf 83417800140907063963435012) (lf 139647037456496) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416622761) (lf 116554675683374) (lf 12416622761) (lf 12416622761)) (node (lf 69825498701915) (lf 999917871176597592) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359031) (lf 7674701319752812838968) (lf 3359031) (lf 3359031))) (node (node (lf 52228882882575) (lf 112156226453532) (lf 52228882882575) (lf 52228882882575)) (node (lf 8412634141899923931268) (lf 112157702848566) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 893003) (lf 990893082621181966) (lf 893003) (lf 893003)) (lf 3539301))) (node (node (node (lf 1335443) (lf 810734803271188510) (lf 1335443) (lf 1335443)) (node (lf 15637881001) (lf 1144001175226859550) (lf 15637881001) (lf 15637881001)) (node (lf 16040845521) (lf 1026938369496268886) (lf 16040845521) (lf 16040845521)) (node (lf 13798732086115580952630) (lf 17181212708) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 112711552835723) (lf 8926265398) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879645328) (lf 954857686519414828) (lf 11879645328) (lf 11879645328)) (node (lf 48934106488855) (lf 1022418280818081818) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162383) (lf 17181687902) (lf 3162383) (lf 3162383))) (node (node (lf 47832447049751) (lf 94561087356956) (lf 47832447049751) (lf 47832447049751)) (node (lf 104465551409306) (lf 139646433230894) (lf 104465551409306) (lf 104465551409306)) (node (lf 1585320401457315920) (lf 90169349013516) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195205) (lf 140752253927494) (lf 3195205) (lf 3195205))) (node (node (lf 999886538786652302) (lf 117655261069340) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15503909063) (lf 7516930102) (lf 15503909063) (lf 15503909063)) (node (lf 1859787) (lf 114359142055956) (lf 1859787) (lf 1859787)) (lf 3457393))) (node (node (node (lf 1171591) (lf 1134993976576671774) (lf 1171591) (lf 1171591)) (node (lf 11068532859376786292748) (lf 86867861782558) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1712209) (lf 9372081014206750490710) (lf 1712209) (lf 1712209)) (node (lf 208915598884980) (lf 122057602613296) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1140973581) (lf 1135019265209892940) (lf 1140973581) (lf 1140973581)) (node (lf 11363716797751741530132) (lf 9298185928430976794668) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 999917878962176150) (lf 1022413883442593828) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3375389) (lf 7674674288259443916838) (lf 3375389) (lf 3375389))) (node (node (lf 5972893717) (lf 116553870065692) (lf 5972893717) (lf 5972893717)) (node (lf 69823216607263) (lf 918833287546896436) (lf 69823216607263) (lf 69823216607263)) (node (lf 130307766132901) (lf 846773496364531724) (lf 130307766132901) (lf 130307766132901)) (lf 3260753)) (node (node (lf 88255274378863047984037892) (lf 1135032458745249820) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399365) (lf 7896161338824648720460) (lf 14027399365) (lf 14027399365)) (node (lf 15906676941) (lf 96767089967126) (lf 15906676941) (lf 15906676941)) (lf 3473789))) (node (node (node (lf 1646725) (lf 1144008872278605868) (lf 1646725) (lf 1646725)) (node (lf 130304812884133) (lf 1144001175227334686) (lf 130304812884133) (lf 130304812884133)) (node (lf 6107586627) (lf 1135033558256894048) (lf 6107586627) (lf 6107586627)) (node (lf 115457101795695841518534718) (lf 15570796648) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1812127763) (lf 9060614240) (lf 1812127763) (lf 1812127763)) (node (lf 846776247694688404) (lf 112155286749230) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564368537) (lf 1022439173552586808) (lf 14564368537) (lf 14564368537)) (node (lf 3309863) (lf 999902483181191216) (lf 3309863) (lf 3309863))) (node (node (lf 10671579275) (lf 1035926877187244060) (lf 10671579275) (lf 10671579275)) (node (lf 14161600707) (lf 1144013269855060020) (lf 14161600707) (lf 14161600707)) (node (lf 1044962122311188646) (lf 101164599672846) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3440987)) (node (node (lf 56628003282983) (lf 8412490003615593103390) (lf 56628003282983) (lf 56628003282983)) (node (lf 42336231399437) (lf 1026932871938179148) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 7969786155846221561878) (lf 62129454063665) (lf 62129454063665)) (lf 8925855772)))) (node (node (node (node (lf 286739) (lf 7516422151) (lf 286739) (lf 286739)) (node (lf 3825606697) (lf 810734800788160542) (lf 3825606697) (lf 3825606697)) (node (lf 130306960629901) (lf 1035944469373648980) (lf 130306960629901) (lf 130306960629901)) (node (lf 8389566565) (lf 14765211674) (lf 8389566565) (lf 8389566565))) (node (node (lf 11476885643) (lf 918833285130780679) (lf 11476885643) (lf 11476885643)) (node (lf 3288719405) (lf 94565516623916) (lf 3288719405) (lf 3288719405)) (node (lf 121510599237781) (lf 792714904921833492) (lf 121510599237781) (lf 121510599237781)) (node (lf 3383707) (lf 118761215164496) (lf 3383707) (lf 3383707))) (node (node (lf 117108257235091) (lf 810734797835190300) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819341483) (lf 117654187327534) (lf 12819341483) (lf 12819341483)) (node (lf 69825498701855) (lf 17181671523) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522871) (lf 1044956072177893432) (lf 3522871) (lf 3522871))) (node (node (lf 10551960982613777367054) (lf 1144026463994478620) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630279) (lf 1026937269984591926) (lf 1630279) (lf 1630279)) (node (lf 909355) (lf 990900779202691086) (lf 909355) (lf 909355)) (lf 3457383))) (node (node (node (lf 106501) (lf 86870478733342) (lf 106501) (lf 106501)) (node (lf 3154468899) (lf 918821191845249054) (lf 3154468899) (lf 3154468899)) (node (lf 13624729743) (lf 1144031961552732246) (lf 13624729743) (lf 13624729743)) (node (lf 15638143161) (lf 114360350015526) (lf 15638143161) (lf 15638143161))) (node (node (lf 918828891447050372) (lf 126452763508790) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3557187619) (lf 8412679162496524402732) (lf 3557187619) (lf 3557187619)) (node (lf 103367511432038389123694614) (lf 15235219512) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3195157) (lf 7231916400593078714404) (lf 3195157) (lf 3195157))) (node (node (lf 118208171548823) (lf 954857684640038940) (lf 118208171548823) (lf 118208171548823)) (node (lf 139100905971885) (lf 138546787516462) (lf 139100905971885) (lf 139100905971885)) (node (lf 843875) (lf 12617613324) (lf 843875) (lf 843875)) (node (lf 3162439) (lf 140752254074968) (lf 3162439) (lf 3162439))) (node (node (lf 2617548835) (lf 125351037190172) (lf 2617548835) (lf 2617548835)) (node (lf 5973286983) (lf 126450683084854) (lf 5973286983) (lf 5973286983)) (node (lf 1941613) (lf 127553281785876) (lf 1941613) (lf 1941613)) (lf 3391859))) (node (node (node (lf 139271) (lf 94567060062252) (lf 139271) (lf 139271)) (node (lf 103915728511147) (lf 1026907583170740254) (lf 103915728511147) (lf 103915728511147)) (node (lf 62128917192777) (lf 138546787385434) (lf 62128917192777) (lf 62128917192777)) (node (lf 141304224653501) (lf 104465953177656) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 5435957261) (lf 116557158940756) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 1135001672419770412) (lf 101716973740197) (lf 101716973740197)) (node (lf 1777753) (lf 140752723410980) (lf 1777753) (lf 1777753)) (node (lf 3359007) (lf 7674701309857208188966) (lf 3359007) (lf 3359007))) (node (node (lf 14563877015) (lf 125351036829724) (lf 14563877015) (lf 14563877015)) (node (lf 175926021652528) (lf 954862083492184116) (lf 175926021652528) (lf 175926021652528)) (node (lf 8707908163813707907236) (lf 999902480765272076) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3490133)) (node (node (lf 125905692565667) (lf 1144040757645852700) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638077641) (lf 954875278705459276) (lf 15638077641) (lf 15638077641)) (node (lf 15906480301) (lf 107762206408726) (lf 15906480301) (lf 15906480301)) (lf 3383707))) (node (node (node (lf 1384601) (lf 9060139054) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 918828887084220460) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916691) (lf 1144052852273938528) (lf 14295916691) (lf 14295916691)) (node (lf 140203773386943) (lf 118760007204926) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013707411) (lf 1035953267681312868) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 6442893358) (lf 31339772698647) (lf 31339772698647)) (node (lf 12765696389844703002650) (lf 17181728956) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3457325) (lf 1153025970023153712) (lf 3457325) (lf 3457325))) (node (node (lf 156132597514260) (lf 112155286749212) (lf 156132597514260) (lf 156132597514260)) (node (lf 55531042086981) (lf 1135006070466150452) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243913) (lf 114358739402766) (lf 62129454243913) (lf 62129454243913)) (lf 3318163)) (node (node (lf 88859811084653856798556166) (lf 9371720695450234617886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531386380) (lf 9371972922318135263308) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312605488242360368) (lf 990893083158052886) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 98959536390151)))) (node (node (node (node (lf 1335429) (lf 139646432673797) (lf 1335429) (lf 1335429)) (node (lf 11879653543) (lf 954849988058726430) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898132620) (lf 1026937270790029396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7852564533) (lf 1153018271965249562) (lf 7852564533) (lf 7852564533))) (node (node (lf 24740957921293) (lf 98964972896308) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583703085) (lf 7896125292435443646508) (lf 7583703085) (lf 7583703085)) (node (lf 990910679573217428) (lf 15234940950) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3260681) (lf 17181573200) (lf 3260681) (lf 3260681))) (node (node (lf 954846693886673028) (lf 963857187447488540) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12684976283) (lf 1144031961552699438) (lf 12684976283) (lf 12684976283)) (node (lf 69825364418591) (lf 990869992742436876) (lf 69825364418591) (lf 69825364418591)) (node (lf 3375425) (lf 17181671612) (lf 3375425) (lf 3375425))) (node (node (lf 105014032031887) (lf 1026937269984591900) (lf 105014032031887) (lf 105014032031887)) (node (lf 12027736542807803314182) (lf 117654187327542) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 109412288176133264657432618) (lf 90169885884436) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391851))) (node (node (node (lf 1155205) (lf 86870479028254) (lf 1155205) (lf 1155205)) (node (lf 11611234443) (lf 954849988461625374) (lf 11611234443) (lf 11611234443)) (node (lf 16040648847) (lf 1135024762163822678) (lf 16040648847) (lf 16040648847)) (node (lf 15571026104) (lf 101166881374256) (lf 15571026104) (lf 15571026104))) (node (node (lf 9961376916589078724614) (lf 9060614198) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12148170915) (lf 1026915279752085548) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 15235334214) (lf 122610110881991) (lf 122610110881991)) (node (lf 3162391) (lf 8560118002699601379364) (lf 3162391) (lf 3162391))) (node (node (lf 963853893275631750) (lf 1026915279751708700) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228309023) (lf 963869282075590708) (lf 4228309023) (lf 4228309023)) (node (lf 1892579) (lf 114358605185036) (lf 1892579) (lf 1892579)) (lf 3342663)) (node (node (lf 11476983971) (lf 139646433181724) (lf 11476983971) (lf 11476983971)) (node (lf 7047028805) (lf 125351842578486) (lf 7047028805) (lf 7047028805)) (node (lf 7584194605) (lf 846773496901402644) (lf 7584194605) (lf 7584194605)) (lf 3309943))) (node (node (node (lf 79791760605869320014184452) (lf 94564040146949) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915460059277) (lf 1144001175227203614) (lf 103915460059277) (lf 103915460059277)) (node (lf 12396716473473078722576) (lf 126451354222682) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 140754468831420) (lf 122058139484216) (lf 140754468831420) (lf 140754468831420))) (node (node (lf 14026940559) (lf 1035945570965700694) (lf 14026940559) (lf 14026940559)) (node (lf 99517816152213) (lf 954862082686615598) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332287332377) (lf 1022418282294476848) (lf 53332287332377) (lf 53332287332377)) (node (lf 3178789) (lf 7010591507102250238000) (lf 3178789) (lf 3178789))) (node (node (lf 972878684850667668) (lf 139646432821276) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 175926021652528) (lf 963869282746941492) (lf 175926021652528) (lf 175926021652528)) (node (lf 57731273252903) (lf 82472901722126) (lf 57731273252903) (lf 57731273252903)) (lf 3178841)) (node (node (lf 125906229502117) (lf 774706000413687838) (lf 125906229502117) (lf 125906229502117)) (node (lf 6107521091) (lf 963882476886474828) (lf 6107521091) (lf 6107521091)) (node (lf 8523751535) (lf 14765178902) (lf 8523751535) (lf 8523751535)) (lf 3506559))) (node (node (node (lf 1138699) (lf 8926265390) (lf 1138699) (lf 1138699)) (node (lf 26941189349415) (lf 94564442816556) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 1135033558256975974) (lf 1744981) (lf 1744981)) (node (lf 140203706269886) (lf 17181425726) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14161207443) (lf 1144039658738401380) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 139646432886830) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103053717709) (lf 1022435875957178438) (lf 139103053717709) (lf 139103053717709)) (node (lf 3457327) (lf 1153029268558086192) (lf 3457327) (lf 3457327))) (node (node (lf 1302559) (lf 6442893340) (lf 1302559) (lf 1302559)) (node (lf 97926681115943860034904068) (lf 1035926877858742324) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 13282160193960348811304) (lf 17181032462) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3473761)) (node (node (lf 1035920284480454790) (lf 963857187447619614) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082829) (lf 9372081008709192351820) (lf 114912724082829) (lf 114912724082829)) (node (lf 958515) (lf 8191210135125922136086) (lf 958515) (lf 958515)) (lf 112159246352412)))) (node (node (node (node (lf 1597575) (lf 774706000279355399) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 1026907583170396190) (lf 12416524453) (lf 12416524453)) (node (lf 14027415695) (lf 1135023662652325972) (lf 14027415695) (lf 14027415695)) (node (lf 8523800631) (lf 104464611000356) (lf 8523800631) (lf 8523800631))) (node (node (lf 81000834017446539126980612) (lf 1144013270325116980) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318323159184) (lf 954857685043019820) (lf 97318323159184) (lf 97318323159184)) (node (lf 1761367) (lf 124809334931478) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 14899970142) (lf 3195149) (lf 3195149))) (node (node (lf 30238650343447) (lf 1035914782559158300) (lf 30238650343447) (lf 30238650343447)) (node (lf 104466222563498) (lf 139646433181742) (lf 104466222563498) (lf 104466222563498)) (node (lf 17114587295) (lf 846758103201513484) (lf 17114587295) (lf 17114587295)) (node (lf 3506497) (lf 8560226106682844512324) (lf 3506497) (lf 3506497))) (node (node (lf 122606218043535) (lf 117653784674332) (lf 122606218043535) (lf 122606218043535)) (node (lf 15503794375) (lf 1135024762163740726) (lf 15503794375) (lf 15503794375)) (node (lf 1941675) (lf 12617678868) (lf 1941675) (lf 1941675)) (lf 3285391))) (node (node (node (lf 122887) (lf 86870344990750) (lf 122887) (lf 122887)) (node (lf 26941055131661) (lf 963857187716382750) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071971074081079438) (lf 1035945569556414550) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1007707) (lf 108863462883376) (lf 1007707) (lf 1007707))) (node (node (lf 10671497359) (lf 139647037456438) (lf 10671497359) (lf 10671497359)) (node (lf 1482805) (lf 94565516967980) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 15235530846) (lf 122609976631447) (lf 122609976631447)) (node (lf 3293463) (lf 846773498109362214) (lf 3293463) (lf 3293463))) (node (node (lf 1677910037) (lf 1144008871808172060) (lf 1677910037) (lf 1677910037)) (node (lf 8523341855) (lf 1135006070465806388) (lf 8523341855) (lf 8523341855)) (node (lf 57731139018789) (lf 127552744914956) (lf 57731139018789) (lf 57731139018789)) (lf 3457357)) (node (node (lf 1351717) (lf 138546787385372) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 1144040757645852726) (lf 13490512069) (lf 13490512069)) (node (lf 8389501005) (lf 140752253517844) (lf 8389501005) (lf 8389501005)) (lf 3375485))) (node (node (node (lf 1646727) (lf 94565516541959) (lf 1646727) (lf 1646727)) (node (lf 103915728511117) (lf 1035914783230836766) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 1144052852273938522) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902529118) (lf 13960183888) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 936845489248256140) (lf 8926396506) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 103915996881045) (lf 1026919677798285358) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384981) (lf 1044959919931719728) (lf 14564384981) (lf 14564384981)) (node (lf 3309861) (lf 855787295105073200) (lf 3309861) (lf 3309861))) (node (node (lf 50029725442059) (lf 963869282075574300) (lf 50029725442059) (lf 50029725442059)) (node (lf 97322144410151951708749891) (lf 98962489688116) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407277777063) (lf 84671925010446) (lf 131407277777063) (lf 131407277777063)) (lf 3293529)) (node (node (lf 8412526040113556504708) (lf 7822194193255813709854) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980235) (lf 112156629221452) (lf 13758980235) (lf 13758980235)) (node (lf 8523735087) (lf 7305658333195195957270) (lf 8523735087) (lf 8523735087)) (lf 86863432089607))) (node (node (node (lf 2885902347) (lf 8926396462) (lf 2885902347) (lf 2885902347)) (node (lf 34637904994319) (lf 810742496966901804) (lf 34637904994319) (lf 34637904994319)) (node (lf 12544308434414017740820) (lf 15234859020) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3227907) (lf 14765555780) (lf 3227907) (lf 3227907))) (node (node (lf 1220629) (lf 138547391594608) (lf 1220629) (lf 1220629)) (node (lf 31339772813353) (lf 112157702848558) (lf 31339772813353) (lf 31339772813353)) (node (lf 16913244364) (lf 140752723689542) (lf 16913244364) (lf 16913244364)) (node (lf 3424565) (lf 990910677089189936) (lf 3424565) (lf 3424565))) (node (node (lf 34636696870927) (lf 138546787041308) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111747322053) (lf 954875276826345526) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241481) (lf 7674638246268285353998) (lf 15638241481) (lf 15638241481)) (lf 3391845)) (node (node (lf 1384489) (lf 1035914782559289374) (lf 1384489) (lf 1384489)) (node (lf 130306155323589) (lf 9371909876321398472788) (lf 130306155323589) (lf 130306155323589)) (node (lf 974899) (lf 96767358402586) (lf 974899) (lf 974899)) (lf 9060433948))))) (node (node (node (node (node (lf 155659) (lf 126452897726492) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 7527082316872943042590) (lf 3288670245) (lf 3288670245)) (node (lf 130306960629957) (lf 1135023662652145748) (lf 130306960629957) (lf 130306960629957)) (node (lf 1859763) (lf 108861986488346) (lf 1859763) (lf 1859763))) (node (node (lf 10403045515) (lf 98964972421172) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 963864884029079596) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330785941) (lf 1022408384407977998) (lf 121510330785941) (lf 121510330785941)) (node (lf 3482023) (lf 14765572166) (lf 3482023) (lf 3482023))) (node (node (lf 83418980732527781374738436) (lf 1144052852743716988) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416622745) (lf 116555749425198) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034719) (lf 1022439175700070488) (lf 53332690034719) (lf 53332690034719)) (node (lf 3408183) (lf 8191210153817619808312) (lf 3408183) (lf 3408183))) (node (node (lf 52231030431759) (lf 112156629106716) (lf 52231030431759) (lf 52231030431759)) (node (lf 8412670170696942895236) (lf 1144026463994478646) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 892971) (lf 936852086116188174) (lf 892971) (lf 892971)) (lf 3359079))) (node (node (node (lf 1597587) (lf 810734803405406238) (lf 1597587) (lf 1597587)) (node (lf 8560118009301034123428) (lf 7822338308443889827870) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14966988943) (lf 1035945568885227606) (lf 14966988943) (lf 14966988943)) (node (lf 17248887001) (lf 96768163708966) (lf 17248887001) (lf 17248887001))) (node (node (lf 112711552868493) (lf 125351036895237) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318323159184) (lf 9371900847131911159852) (lf 97318323159184) (lf 97318323159184)) (node (lf 52232641372183) (lf 15235055652) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211535) (lf 17181769832) (lf 3211535) (lf 3211535))) (node (node (lf 84022336846697872777953286) (lf 810742494416699420) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685058221) (lf 1144039658134208558) (lf 12685058221) (lf 12685058221)) (node (lf 193520556818520) (lf 91268860657676) (lf 193520556818520) (lf 193520556818520)) (node (lf 3227973) (lf 990910679236673616) (lf 3227973) (lf 3227973))) (node (node (lf 999903581552459926) (lf 1135024762163740700) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8486466154191170060422) (lf 138546787336246) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859755) (lf 118757188632596) (lf 1859755) (lf 1859755)) (lf 3482023))) (node (node (node (lf 1237127) (lf 1144001175697211422) (lf 1237127) (lf 1237127)) (node (lf 11068532857727317475340) (lf 86868935524382) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750395977) (lf 125351037239386) (lf 53331750395977) (lf 53331750395977)) (node (lf 208915598884972) (lf 127555160834096) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 3288473615) (lf 1144026464464650316) (lf 3288473615) (lf 3288473615)) (node (lf 93091568007182266614972436) (lf 9371972904725949218860) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 972895731106496662) (lf 1022418281489170468) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3391773) (lf 8560118003799113007142) (lf 3391773) (lf 3391773))) (node (node (lf 5973155865) (lf 117653515911196) (lf 5973155865) (lf 5973155865)) (node (lf 17114325151) (lf 9298077846437966217268) (lf 17114325151) (lf 17114325151)) (node (lf 128108474179749) (lf 990888684440387596) (lf 128108474179749) (lf 128108474179749)) (lf 3342673)) (node (node (lf 88255274414894044227608580) (lf 1144039658134208540) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14564270277) (lf 954875277229064268) (lf 14564270277) (lf 14564270277)) (node (lf 15906676909) (lf 101165136543766) (lf 15906676909) (lf 15906676909)) (lf 3506557))) (node (node (node (lf 1253521) (lf 1144008871808172039) (lf 1253521) (lf 1253521)) (node (lf 130304812884109) (lf 9372080983420424912926) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107586579) (lf 1144040757645852768) (lf 6107586579) (lf 6107586579)) (node (lf 141304358887647) (lf 2097340) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 3422773267) (lf 138547525812320) (lf 3422773267) (lf 3422773267)) (node (lf 846777897163456660) (lf 116553870131246) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 977398781112287384) (lf 124809066807384) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3375405) (lf 140750106263600) (lf 3375405) (lf 3375405))) (node (node (lf 86871821664394) (lf 98963563118620) (lf 86871821664394) (lf 86871821664394)) (node (lf 14161633475) (lf 1026919677798645812) (lf 14161633475) (lf 14161633475)) (node (lf 1071983720075411622) (lf 12617629710) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3473755)) (node (node (lf 30239724199971) (lf 8486276979910565527582) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535388872717) (lf 112157703012428) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992464) (lf 990888685111476246) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 9060073500)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060614172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046832169) (lf 810734801861902366) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898132676) (lf 116555749523540) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8389566549) (lf 122056126218266) (lf 8389566549) (lf 8389566549))) (node (node (lf 13624369291) (lf 954862085975212084) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688749) (lf 1135001672419295276) (lf 62125695688749) (lf 62125695688749)) (node (lf 119311307415701) (lf 103364025933844) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178761) (lf 14765654096) (lf 3178761) (lf 3178761))) (node (node (lf 117110136283283) (lf 86865042718748) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819341467) (lf 1035945568885194798) (lf 12819341467) (lf 12819341467)) (node (lf 69825364451415) (lf 17181728988) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277113) (lf 972885284268736580) (lf 3277113) (lf 3277113))) (node (node (lf 87421577519247) (lf 963886874261880860) (lf 87421577519247) (lf 87421577519247)) (node (lf 56630687899719) (lf 116555749425206) (lf 56630687899719) (lf 56630687899719)) (node (lf 811083) (lf 140752253468686) (lf 811083) (lf 811083)) (lf 3539303))) (node (node (node (lf 172037) (lf 918821194462494750) (lf 172037) (lf 172037)) (node (lf 3154468875) (lf 918821192918990878) (lf 3154468875) (lf 3154468875)) (node (lf 14966939791) (lf 1026938369496318038) (lf 14966939791) (lf 14966939791)) (node (lf 17181769944) (lf 14765309990) (lf 17181769944) (lf 17181769944))) (node (node (lf 918828891648401540) (lf 7516635141) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3691405347) (lf 963864885774172204) (lf 3691405347) (lf 3691405347)) (node (lf 122610110882003) (lf 1859772) (lf 122610110882003) (lf 122610110882003)) (node (lf 3227925) (lf 990888686051000356) (lf 3227925) (lf 3227925))) (node (node (lf 118208171532435) (lf 963864884028997660) (lf 118208171532435) (lf 118208171532435)) (node (lf 138551150149804) (lf 139646433361966) (lf 138551150149804) (lf 138551150149804)) (node (lf 811075) (lf 104463000387596) (lf 811075) (lf 811075)) (node (lf 3211591) (lf 140753059414120) (lf 3211591) (lf 3211591))) (node (node (lf 11208532131) (lf 126450683035676) (lf 11208532131) (lf 11208532131)) (node (lf 7047028807) (lf 7516979254) (lf 7047028807) (lf 7047028807)) (node (lf 7584194661) (lf 17181081620) (lf 7584194661) (lf 7584194661)) (lf 3424627))) (node (node (node (lf 598033) (lf 810742499852582956) (lf 598033) (lf 598033)) (node (lf 97318390292621) (lf 1035914782559698974) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192721) (lf 139646433230938) (lf 62128917192721) (lf 62128917192721)) (node (lf 141304224522429) (lf 114361557975096) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5436219409) (lf 116557293158484) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740181) (lf 1144008871808729132) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348821) (lf 1044959919260631078) (lf 53332287348821) (lf 53332287348821)) (node (lf 3408159) (lf 8191210143922015158310) (lf 3408159) (lf 3408159))) (node (node (lf 12416393365) (lf 126450682675228) (lf 12416393365) (lf 12416393365)) (node (lf 175926021652528) (lf 954862084565925940) (lf 175926021652528) (lf 175926021652528)) (node (lf 1044961022799544484) (lf 140750105968652) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3359063)) (node (node (lf 125906229436579) (lf 138546787516444) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638143177) (lf 9298113888429124780108) (lf 15638143177) (lf 15638143177)) (node (lf 1135037413527748780) (lf 108861718052886) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3408255))) (node (node (node (lf 1646745) (lf 112159112134702) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486540) (lf 954857684640055340) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134467) (lf 1035953266137808996) (lf 14430134467) (lf 14430134467)) (node (lf 140754603065566) (lf 14765506622) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 14161191059) (lf 125353251962980) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 125351036895278) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844702937114) (lf 972881979761164350) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3522861) (lf 7674728336952530599984) (lf 3522861) (lf 3522861))) (node (node (lf 156132597514252) (lf 116553870131228) (lf 156132597514252) (lf 156132597514252)) (node (lf 97926090784102505085681668) (lf 1144013269855109172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454227529) (lf 14765113358) (lf 62129454227529) (lf 62129454227529)) (lf 3375457)) (node (node (lf 88859811120682653817520134) (lf 810734797835321374) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124496039062568972) (lf 1035940071998275660) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312604388730732592) (lf 936852086653059094) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 98965106622492)))) (node (node (node (node (lf 1138823) (lf 139646903238684) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 963857187447685150) (lf 12416524455) (lf 12416524455)) (node (lf 8707854107422429315212) (lf 9371972926716181774420) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852433461) (lf 96768029491236) (lf 7852433461) (lf 7852433461))) (node (node (lf 42334217805837) (lf 1135006070465789957) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583703081) (lf 918828888426643500) (lf 7583703081) (lf 7583703081)) (node (lf 972894631594852500) (lf 1022408384944848918) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3293449) (lf 14765719640) (lf 3293449) (lf 3293449))) (node (node (lf 954862087049461892) (lf 86867458637852) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12819259563) (lf 6443188270) (lf 12819259563) (lf 12819259563)) (node (lf 17114587351) (lf 5682263784414951669772) (lf 17114587351) (lf 17114587351)) (node (lf 3408193) (lf 140752388063326) (lf 3408193) (lf 3408193))) (node (node (lf 122606218076303) (lf 1035944469373550620) (lf 122606218076303) (lf 122606218076303)) (node (lf 98531217821732469624815622) (lf 1026938369496236086) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958125) (lf 91269397528596) (lf 1958125) (lf 1958125)) (lf 3457387))) (node (node (node (lf 1220741) (lf 86870479077406) (lf 1220741) (lf 1220741)) (node (lf 1400995) (lf 954849988864278558) (lf 1400995) (lf 1400995)) (node (lf 16040845455) (lf 1144031961552781398) (lf 16040845455) (lf 16040845455)) (node (lf 140753059381432) (lf 12617908272) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 9961448974183116652550) (lf 138547391594550) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12148170899) (lf 94565516918828) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 15235416144) (lf 122610110881943) (lf 122610110881943)) (node (lf 3211543) (lf 999902482375884836) (lf 3211543) (lf 3211543))) (node (node (lf 963857191877664902) (lf 1035922479140667420) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 8523341879) (lf 98962086740020) (lf 8523341879) (lf 8523341879)) (node (lf 1859779) (lf 118756651761676) (lf 1859779) (lf 1859779)) (lf 3375437)) (node (node (lf 12013854883) (lf 125351037239324) (lf 12013854883) (lf 12013854883)) (node (lf 5973352521) (lf 1135032458745249846) (lf 5973352521) (lf 5973352521)) (node (lf 8389501029) (lf 990888684977258516) (lf 8389501029) (lf 8389501029)) (lf 3449251))) (node (node (node (lf 1187975) (lf 94564040146951) (lf 1187975) (lf 1187975)) (node (lf 103915728511141) (lf 1026907583976079390) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553901350691461164236816) (lf 1144040757645852762) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 140754468700348) (lf 127555697705016) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 11879456909) (lf 117656670568534) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447589) (lf 963869282075574318) (lf 103916265447589) (lf 103916265447589)) (node (lf 12691760790363645214744) (lf 103365904982064) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195173) (lf 990893084902883376) (lf 3195173) (lf 3195173))) (node (node (lf 1269787) (lf 98959670804508) (lf 1269787) (lf 1269787)) (node (lf 21475295280) (lf 963869283820683316) (lf 21475295280) (lf 21475295280)) (node (lf 108203214782563847118798918) (lf 6124994650483552600078) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211609)) (node (node (lf 6641602578041397330052) (lf 6641602572536254922782) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6107521035) (lf 963882477960216652) (lf 6107521035) (lf 6107521035)) (node (lf 7584210991) (lf 122055857782806) (lf 7584210991) (lf 7584210991)) (lf 3539327))) (node (node (node (lf 1006739467) (lf 9060483118) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994343) (lf 1026915279751725100) (lf 34637904994343) (lf 34637904994343)) (node (lf 48933972254741) (lf 1144040757645934694) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249067261) (lf 108864805060676) (lf 17249067261) (lf 17249067261))) (node (node (lf 12013756563) (lf 1135033558861054054) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 954875276826345518) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138553297895628) (lf 124809335324742) (lf 138553297895628) (lf 138553297895628)) (node (lf 3309873) (lf 990900781484392496) (lf 3309873) (lf 3309873))) (node (node (lf 17044242358287) (lf 125351036895260) (lf 17044242358287) (lf 17044242358287)) (node (lf 117111747289283) (lf 9371981916323250487348) (lf 117111747289283) (lf 117111747289283)) (node (lf 15638257893) (lf 846767998940528654) (lf 15638257893) (lf 15638257893)) (lf 3490145)) (node (node (lf 1035920284480454790) (lf 86867458768926) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 112713566560397) (lf 963886874932985940) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007735) (lf 990906277297782806) (lf 1007735) (lf 1007735)) (lf 116553869918213)))) (node (node (node (node (lf 1204363) (lf 774706006386376734) (lf 1204363) (lf 1204363)) (node (lf 15637749925) (lf 1035914782559354910) (lf 15637749925) (lf 15637749925)) (node (lf 14966988999) (lf 1144030862041284692) (lf 14966988999) (lf 14966988999)) (node (lf 7986798679) (lf 114360215797796) (lf 7986798679) (lf 7986798679))) (node (node (lf 81000834017453136398098436) (lf 112159112134710) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11879678120) (lf 954857685445673004) (lf 11879678120) (lf 11879678120)) (node (lf 52232775721031) (lf 1022439171270885398) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244301) (lf 15571058792) (lf 3244301) (lf 3244301))) (node (node (lf 47830836387863) (lf 86868935032860) (lf 47830836387863) (lf 47830836387863)) (node (lf 104466222563482) (lf 126450683084846) (lf 104466222563482) (lf 104466222563482)) (node (lf 139652943757470) (lf 7231790286609372577804) (lf 139652943757470) (lf 139652943757470)) (node (lf 3522881) (lf 8560262135479863541828) (lf 3522881) (lf 3522881))) (node (node (lf 122608365592727) (lf 117654187327516) (lf 122608365592727) (lf 122608365592727)) (node (lf 14430036163) (lf 1144031961552699446) (lf 14430036163) (lf 14430036163)) (node (lf 1958115) (lf 104463537258516) (lf 1958115) (lf 1958115)) (lf 3375473))) (node (node (node (lf 188423) (lf 86868935032839) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 963857188119035934) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978771065159822) (lf 9371981935014948159574) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2072701) (lf 114361021104176) (lf 2072701) (lf 2072701))) (node (node (lf 10671480971) (lf 954875280114745420) (lf 10671480971) (lf 10671480971)) (node (lf 31339638464533) (lf 1135001672419639340) (lf 31339638464533) (lf 31339638464533)) (node (lf 118211661586583) (lf 15571116136) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326231) (lf 990888686185218086) (lf 3326231) (lf 3326231))) (node (node (lf 3825410071) (lf 98959536537628) (lf 3825410071) (lf 3825410071)) (node (lf 34638307647519) (lf 1144013269854765108) (lf 34638307647519) (lf 34638307647519)) (node (lf 107598678076773038304280644) (lf 17181016076) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3490125)) (node (node (lf 55528894308389) (lf 139646433230876) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027399367) (lf 138546787516470) (lf 14027399367) (lf 14027399367)) (node (lf 8389500973) (lf 84672461881366) (lf 8389500973) (lf 8389500973)) (lf 3391869))) (node (node (node (lf 1187973) (lf 94567060602924) (lf 1187973) (lf 1187973)) (node (lf 130304812916909) (lf 9298194927933650157598) (lf 130304812916909) (lf 130304812916909)) (node (lf 5839167571) (lf 125351842578528) (lf 5839167571) (lf 5839167571)) (node (lf 14093884496544902529086) (lf 14497054808) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1204243) (lf 9060614234) (lf 1204243) (lf 1204243)) (node (lf 846777897163571364) (lf 98963563118638) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14564384969) (lf 140749300326448) (lf 14564384969) (lf 14564384969)) (node (lf 3162407) (lf 882808892869345328) (lf 3162407) (lf 3162407))) (node (node (lf 50029859659795) (lf 98962086723612) (lf 50029859659795) (lf 50029859659795)) (node (lf 13356277955) (lf 1035926877187555380) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 90169483231246) (lf 128108608413863) (lf 128108608413863)) (lf 3342681)) (node (node (lf 8412526040113757855876) (lf 7895981169550786134046) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1663171) (lf 1035940071327088716) (lf 1663171) (lf 1663171)) (node (lf 17114718439) (lf 7674593214670058078230) (lf 17114718439) (lf 17114718439)) (lf 86870478536732))) (node (node (node (lf 9597722763) (lf 9060614190) (lf 9597722763) (lf 9597722763)) (node (lf 25841409253391) (lf 810742497369554988) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510599237843) (lf 1022418279878557708) (lf 121510599237843) (lf 121510599237843)) (node (lf 3260675) (lf 127556503011396) (lf 3260675) (lf 3260675))) (node (node (lf 46732801122323) (lf 139646433361925) (lf 46732801122323) (lf 46732801122323)) (node (lf 3825655849) (lf 1135019264605519918) (lf 3825655849) (lf 3825655849)) (node (lf 138553297895628) (lf 1022435876628267088) (lf 138553297895628) (lf 138553297895628)) (node (lf 3473717) (lf 999920075367235632) (lf 3473717) (lf 3473717))) (node (node (lf 52228882915343) (lf 139646432886812) (lf 52228882915343) (lf 52228882915343)) (node (lf 125907840344261) (lf 963882476215304246) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241449) (lf 7969786151448175050766) (lf 15638241449) (lf 15638241449)) (lf 3424613)) (node (node (lf 2751782949) (lf 86868935163934) (lf 2751782949) (lf 2751782949)) (node (lf 114912724033677) (lf 116554675732564) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 101165404979226) (lf 811091) (lf 811091)) (lf 6442680327))))) (node (node (node (node (node (lf 286731) (lf 7516422149) (lf 286731) (lf 286731)) (node (lf 3825541157) (lf 7822230222052832739358) (lf 3825541157) (lf 3825541157)) (node (lf 121509793800333) (lf 1144030862041104468) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 114359544709146) (lf 1728691) (lf 1728691))) (node (node (lf 11476787339) (lf 918833285130780677) (lf 11476787339) (lf 11476787339)) (node (lf 91277957943850287122137102) (lf 94564442882092) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 117112149942421) (lf 1022418280012775438) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 127556637229126) (lf 3514795) (lf 3514795))) (node (node (lf 83418980840614172431630340) (lf 774706000279355420) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716906541208) (lf 1144030862041055278) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825498701911) (lf 124809469722718) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424567) (lf 990900782021263416) (lf 3424567) (lf 3424567))) (node (node (lf 10551960982613777399830) (lf 112157702848540) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670172895966150788) (lf 116554273030198) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 909411) (lf 999902480899489806) (lf 909411) (lf 909411)) (lf 3408231))) (node (node (node (lf 1597603) (lf 86865042718725) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 7896125284738862252062) (lf 1400875) (lf 1400875)) (node (lf 16040730767) (lf 117655261102166) (lf 16040730767) (lf 16040730767)) (node (lf 17248886969) (lf 101166210285606) (lf 17248886969) (lf 17248886969))) (node (node (lf 774698310208405636) (lf 125353251864630) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1466419) (lf 963864884297777196) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 15235072038) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3244303) (lf 6789194542823244169252) (lf 3244303) (lf 3244303))) (node (node (lf 84023517438318590189256710) (lf 94561624227868) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16980091061) (lf 126451354222638) (lf 16980091061) (lf 16980091061)) (node (lf 193520556818512) (lf 96766418878476) (lf 193520556818512) (lf 193520556818512)) (node (lf 3293509) (lf 8560262142076933308496) (lf 3293509) (lf 3293509))) (node (node (lf 999903581552459918) (lf 1144031961552699420) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4899528773) (lf 139646433181750) (lf 4899528773) (lf 4899528773)) (node (lf 1663147) (lf 14765162516) (lf 1663147) (lf 1663147)) (lf 3539313))) (node (node (node (lf 1368199) (lf 1144001175831429150) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786243596) (lf 1134993975838195742) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 62128917192781) (lf 126450683084890) (lf 62128917192781) (lf 62128917192781)) (node (lf 1711436586065756268) (lf 17181311024) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5435957263) (lf 116557293027412) (lf 5435957263) (lf 5435957263)) (node (lf 11363716796102272647188) (lf 1035922479812231212) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 999917878962077846) (lf 124809335046180) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3490077) (lf 936852087726800934) (lf 3490077) (lf 3490077))) (node (node (lf 10268893333) (lf 6040174620) (lf 10268893333) (lf 10268893333)) (node (lf 17047216286) (lf 9371864822732938641460) (lf 17047216286) (lf 17047216286)) (node (lf 1062977070778040516) (lf 1153018271025725452) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3424597)) (node (node (lf 95119098552483) (lf 126451354222620) (lf 95119098552483) (lf 95119098552483)) (node (lf 15638012101) (lf 954875277631717452) (lf 15638012101) (lf 15638012101)) (node (lf 16980484301) (lf 12617695254) (lf 16980484301) (lf 16980484301)) (lf 3539325))) (node (node (node (lf 1384593) (lf 98964972404782) (lf 1384593) (lf 1384593)) (node (lf 6936768500368374268044) (lf 810742494416715820) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430150867) (lf 138546787516512) (lf 14430150867) (lf 14430150867)) (node (lf 141304358887615) (lf 107764890763326) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10134659219) (lf 139646903238752) (lf 10134659219) (lf 10134659219)) (node (lf 34638441930791) (lf 117653515976750) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232909840411) (lf 15235514556) (lf 52232909840411) (lf 52232909840411)) (node (lf 3391789) (lf 7969849220534656024624) (lf 3391789) (lf 3391789))) (node (node (lf 15944730714125) (lf 1135006070465789980) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 1035926877187604532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1908841) (lf 104463134605326) (lf 1908841) (lf 1908841)) (lf 3490139)) (node (node (lf 56628540203047) (lf 774706004842872862) (lf 56628540203047) (lf 56628540203047)) (node (lf 59928820162573) (lf 1144026463994642508) (lf 59928820162573) (lf 59928820162573)) (node (lf 13577312605488510992432) (lf 1153018271696814102) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 98959536390149)))) (node (node (node (node (lf 1138821) (lf 138547391594524) (lf 1138821) (lf 1138821)) (node (lf 7046897705) (lf 9371756724247253647390) (lf 7046897705) (lf 7046897705)) (node (lf 8117504253868195217548) (lf 1135023662652194900) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389566517) (lf 127553684439066) (lf 8389566517) (lf 8389566517))) (node (node (lf 7453250302387237781643) (lf 98965106982964) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719401) (lf 1144008871808253996) (lf 3288719401) (lf 3288719401)) (node (lf 121510330671253) (lf 124807187431444) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211529) (lf 122059750096976) (lf 3211529) (lf 3211529))) (node (node (lf 117110136316053) (lf 918821190502694940) (lf 117110136316053) (lf 117110136316053)) (node (lf 12685041835) (lf 117655261069358) (lf 12685041835) (lf 12685041835)) (node (lf 52232909938719) (lf 140753059471464) (lf 52232909938719) (lf 52232909938719)) (node (lf 3309881) (lf 999917877149286488) (lf 3309881) (lf 3309881))) (node (node (lf 105014032031895) (lf 116554273030172) (lf 105014032031895) (lf 105014032031895)) (node (lf 56630687883331) (lf 1144030862041055286) (lf 56630687883331) (lf 56630687883331)) (node (lf 811051) (lf 82473304375316) (lf 811051) (lf 811051)) (lf 3309929))) (node (node (node (lf 303109) (lf 954849991481524254) (lf 303109) (lf 303109)) (node (lf 11611234467) (lf 9298077834343338311710) (lf 11611234467) (lf 11611234467)) (node (lf 16040845511) (lf 1035945568885276758) (lf 16040845511) (lf 16040845511)) (node (lf 17181769912) (lf 122056931524646) (lf 17181769912) (lf 17181769912))) (node (node (lf 1171471) (lf 8926396470) (lf 1171471) (lf 1171471)) (node (lf 3691405331) (lf 9371909854331165917228) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748167) (lf 15235268670) (lf 119311441748167) (lf 119311441748167)) (node (lf 3277077) (lf 8560081973902582349860) (lf 3277077) (lf 3277077))) (node (node (lf 711652314142883974) (lf 94564040146972) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1564735) (lf 1144052852273938478) (lf 1564735) (lf 1564735)) (node (lf 811043) (lf 107761535320076) (lf 811043) (lf 811043)) (lf 3227975)) (node (node (lf 11476967587) (lf 7516930076) (lf 11476967587) (lf 11476967587)) (node (lf 5436416069) (lf 138546787385398) (lf 5436416069) (lf 5436416069)) (node (lf 8389533805) (lf 7231862348601457147924) (lf 8389533805) (lf 8389533805)) (lf 3506547))) (node (node (node (lf 598041) (lf 94566925910060) (lf 598041) (lf 598041)) (node (lf 103915460059301) (lf 86868935573534) (lf 103915460059301) (lf 103915460059301)) (node (lf 12396644407632368042000) (lf 125351842578522) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104127525053) (lf 118759604551736) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 9731956877) (lf 1144030862511161428) (lf 9731956877) (lf 9731956877)) (node (lf 103915996995749) (lf 98959670804526) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332287348809) (lf 140752723427366) (lf 53332287348809) (lf 53332287348809)) (node (lf 3490079) (lf 1153025969352065062) (lf 3490079) (lf 3490079))) (node (node (lf 14563877013) (lf 7516569628) (lf 14563877013) (lf 14563877013)) (node (lf 21475344440) (lf 9371900851529957670964) (lf 21475344440) (lf 21475344440)) (node (lf 1062975421309026468) (lf 140752253452300) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3424599)) (node (node (lf 99517413531813) (lf 139646433361948) (lf 99517413531813) (lf 99517413531813)) (node (lf 1663051) (lf 9371900864724097204300) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 114359276273686) (lf 1957999) (lf 1957999)) (lf 3441023))) (node (node (node (lf 1646761) (lf 116557158711342) (lf 1646761) (lf 1646761)) (node (lf 8707709974640019669132) (lf 963864884029014060) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134419) (lf 9371981942711529554020) (lf 14430134419) (lf 14430134419)) (node (lf 140754603065534) (lf 122058542137406) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 10403111059) (lf 1135032459349426276) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730989123407855654) (lf 7516635182) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12765696388194831515674) (lf 124809335308356) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3359023) (lf 990899681972748336) (lf 3359023) (lf 3359023))) (node (node (lf 1279038238836817932) (lf 117653515976732) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681079912863791333380) (lf 1026919678603984948) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454227497) (lf 122055320911886) (lf 62129454227497) (lf 62129454227497)) (lf 3408225)) (node (node (lf 127004935774371) (lf 86865042849822) (lf 127004935774371) (lf 127004935774371)) (node (lf 114912724082885) (lf 9371981929517390020684) (lf 114912724082885) (lf 114912724082885)) (node (lf 974965) (lf 140750106050582) (lf 974965) (lf 974965)) (lf 8925921308)))) (node (node (node (node (lf 1204359) (lf 139646432673799) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 86867458834462) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898083468) (lf 1035944470044786772) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800679) (lf 101166076067876) (lf 8523800679) (lf 8523800679))) (node (node (lf 80999653353768227677749252) (lf 1135006071070359604) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7583703057) (lf 918828889500385324) (lf 7583703057) (lf 7583703057)) (node (lf 990909030104334484) (lf 1022425977131155478) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3326217) (lf 127557845188696) (lf 3326217) (lf 3326217))) (node (node (lf 954862087250813060) (lf 86867861291036) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12819259547) (lf 7516930094) (lf 12819259547) (lf 12819259547)) (node (lf 14967038111) (lf 81373255860236) (lf 14967038111) (lf 14967038111)) (node (lf 3440961) (lf 1153043563148984382) (lf 3440961) (lf 3440961))) (node (node (lf 122608365592731) (lf 116555749425180) (lf 122608365592731) (lf 122608365592731)) (node (lf 12027736550504451858438) (lf 1035945568885194806) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1941731) (lf 96766955749396) (lf 1941731) (lf 1941731)) (lf 3506539))) (node (node (node (lf 1351813) (lf 1035914784774340638) (lf 1351813) (lf 1351813)) (node (lf 1400971) (lf 954849989938020382) (lf 1400971) (lf 1400971)) (node (lf 1071978771065159878) (lf 8486529212276024311894) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1024123) (lf 104465416306736) (lf 1024123) (lf 1024123))) (node (node (lf 9961448981879765196806) (lf 139646903238710) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1466531) (lf 1144008871808548908) (lf 1466531) (lf 1466531)) (node (lf 119311441649815) (lf 15235481688) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227927) (lf 140750106165284) (lf 3227927) (lf 3227927))) (node (node (lf 963857191810515078) (lf 94565516541980) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228243487) (lf 98962489393204) (lf 4228243487) (lf 4228243487)) (node (lf 1859747) (lf 14765096972) (lf 1859747) (lf 1859747)) (lf 3391821)) (node (node (lf 12013887651) (lf 126450683084828) (lf 12013887651) (lf 12013887651)) (node (lf 7047094345) (lf 1144039658134208566) (lf 7047094345) (lf 7047094345)) (node (lf 7315693645) (lf 1153018271562596372) (lf 7315693645) (lf 7315693645)) (lf 3187075))) (node (node (node (lf 1253511) (lf 94567060471852) (lf 1253511) (lf 1253511)) (node (lf 97318390243469) (lf 9298185920734395400222) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432081) (lf 138546787516506) (lf 14027432081) (lf 14027432081)) (node (lf 139104060407996) (lf 17181376568) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 14026940557) (lf 1144031962022789206) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447573) (lf 98962086723630) (lf 103916265447573) (lf 103916265447573)) (node (lf 12691792317210438467608) (lf 124807187660848) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3227941) (lf 8560118009296671146032) (lf 3227941) (lf 3227941))) (node (node (lf 50029859676187) (lf 918833285130780700) (lf 50029859676187) (lf 50029859676187)) (node (lf 1597507) (lf 9298122882434240004148) (lf 1597507) (lf 1597507)) (node (lf 108203214782563847118798886) (lf 7305586271203111387150) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3227993)) (node (node (lf 8412490009117514285188) (lf 774706000950558750) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679563) (lf 9298122895628379537484) (lf 1679563) (lf 1679563)) (node (lf 8523735143) (lf 127553416003606) (lf 8523735143) (lf 8523735143)) (lf 86863432089605))) (node (node (node (lf 1812045835) (lf 125353251864622) (lf 1812045835) (lf 1812045835)) (node (lf 26941189316623) (lf 1135001672419229740) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308436063486623812) (lf 9372081023002843512934) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 17249059068) (lf 114362363281476) (lf 17249059068) (lf 17249059068))) (node (node (lf 14161240211) (lf 1144040758115811430) (lf 14161240211) (lf 14161240211)) (node (lf 1515577) (lf 963882476215304238) (lf 1515577) (lf 1515577)) (node (lf 14832795852) (lf 1022439174492110918) (lf 14832795852) (lf 14832795852)) (node (lf 3375413) (lf 990906279042613296) (lf 3375413) (lf 3375413))) (node (node (lf 34636696870935) (lf 126450682740764) (lf 34636696870935) (lf 34636696870935)) (node (lf 125907840311491) (lf 1144013269855240244) (lf 125907840311491) (lf 125907840311491)) (node (lf 15638257865) (lf 1153012773601722382) (lf 15638257865) (lf 15638257865)) (lf 3514795)) (node (node (lf 126455112851590) (lf 86867861422110) (lf 126455112851590) (lf 126455112851590)) (node (lf 121509793849485) (lf 8412679184486756958292) (lf 121509793849485) (lf 121509793849485)) (node (lf 974947) (lf 140752253534230) (lf 974947) (lf 974947)) (lf 116553869918215)))) (node (node (node (node (lf 1335435) (lf 86870344450078) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 86868935229470) (lf 12416589993) (lf 12416589993)) (node (lf 16040730823) (lf 9372081013107238862932) (lf 16040730823) (lf 16040730823)) (node (lf 7986798647) (lf 14765293604) (lf 7986798647) (lf 7986798647))) (node (node (lf 95117487743115) (lf 116557158711350) (lf 95117487743115) (lf 95117487743115)) (node (lf 97318323159184) (lf 8412670155297269645356) (lf 97318323159184) (lf 97318323159184)) (node (lf 65427317923927) (lf 140752723296278) (lf 65427317923927) (lf 65427317923927)) (node (lf 3260685) (lf 2097372) (lf 3260685) (lf 3260685))) (node (node (lf 47830836371475) (lf 1134993975837704220) (lf 47830836371475) (lf 47830836371475)) (node (lf 104466222497946) (lf 7516979246) (lf 104466222497946) (lf 104466222497946)) (node (lf 53332690018385) (lf 82472767504396) (lf 53332690018385) (lf 53332690018385)) (node (lf 3547567) (lf 140752253911108) (lf 3547567) (lf 3547567))) (node (node (lf 122608365592719) (lf 1026938369496236060) (lf 122608365592719) (lf 122608365592719)) (node (lf 15503777987) (lf 6443188278) (lf 15503777987) (lf 15503777987)) (node (lf 1958091) (lf 107762072190996) (lf 1958091) (lf 1958091)) (lf 3408241))) (node (node (node (lf 319495) (lf 86870479208478) (lf 319495) (lf 319495)) (node (lf 11068532859376786292772) (lf 963857189192777758) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1071978771065127054) (lf 1135024762163953750) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1711436586065756268) (lf 118759067680816) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 711647915559436422) (lf 112159246516300) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11363446580124630417428) (lf 1144008871808598060) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 122609976533143) (lf 2097379) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195163) (lf 8560081975002093977638) (lf 3195163) (lf 3195163))) (node (node (lf 5972893719) (lf 3624255516) (lf 5972893719) (lf 5972893719)) (node (lf 69823216672815) (lf 918833286070501428) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280612) (lf 6493992581253686394892) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3178833)) (node (node (lf 55528894341157) (lf 1035953265466703900) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270279) (lf 139646433361974) (lf 14564270279) (lf 14564270279)) (node (lf 7315497005) (lf 90170020102166) (lf 7315497005) (lf 7315497005)) (lf 3416479))) (node (node (node (lf 1253509) (lf 1135001673023848492) (lf 1253509) (lf 1253509)) (node (lf 130304007577741) (lf 9371981904228622581790) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 1144039658134208608) (lf 6107603027) (lf 6107603027)) (node (lf 14093884496544902398014) (lf 1802428) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1543675923) (lf 139646903238746) (lf 1543675923) (lf 1543675923)) (node (lf 846777897163571348) (lf 1135006070465789998) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 14564384921) (lf 140752723509296) (lf 14564384921) (lf 14564384921)) (node (lf 3227943) (lf 936852088397889584) (lf 3227943) (lf 3227943))) (node (node (lf 10404098780955983101962) (lf 98962489376796) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13624713411) (lf 98963563429940) (lf 13624713411) (lf 13624713411)) (node (lf 1071984270166999238) (lf 91268994875406) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3359067)) (node (node (lf 1368103) (lf 774706003366477854) (lf 1368103) (lf 1368103)) (node (lf 1663115) (lf 112157702963276) (lf 1663115) (lf 1663115)) (node (lf 1958119) (lf 1153012774138593302) (lf 1958119) (lf 1958119)) (lf 94566925828124))) (node (node (node (lf 10403029131) (lf 138547391594542) (lf 10403029131) (lf 10403029131)) (node (lf 34637770711055) (lf 810742498443296812) (lf 34637770711055) (lf 34637770711055)) (node (lf 119311307530437) (lf 1022425976460066828) (lf 119311307530437) (lf 119311307530437)) (node (lf 3326211) (lf 17181474884) (lf 3326211) (lf 3326211))) (node (node (lf 46731190542357) (lf 139646903238768) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825655833) (lf 1144026463994478638) (lf 3825655833) (lf 3825655833)) (node (lf 1826911) (lf 124809335406672) (lf 1826911) (lf 1826911)) (node (lf 3506485) (lf 140752253747248) (lf 3506485) (lf 3506485))) (node (node (lf 52231030431771) (lf 954875276826345500) (lf 52231030431771) (lf 52231030431771)) (node (lf 125908377247941) (lf 112156629106742) (lf 125908377247941) (lf 125908377247941)) (node (lf 1049465172316979368) (lf 990888684574605326) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457381)) (node (node (lf 3288670247) (lf 1134993975837835294) (lf 3288670247) (lf 3288670247)) (node (lf 130306960662733) (lf 1026937269984641108) (lf 130306960662733) (lf 130306960662733)) (node (lf 679987) (lf 12617728026) (lf 679987) (lf 679987)) (lf 9060483100))))))
set_option maxRecDepth 524288 in
private def p33390 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c281ecfed204d40ee79c834ca0730544038503789b613e27b9cf3d0c1a3dca81ac2b9056e3faa819c5dd0cdd408631090208e9f1ed43a7503181b201c2817c709205b1e943c5502b85160a12814c76f0a49409e230850109d13f1e2d98fc6a04b1efc3b750238c2e175c32d502182460bd27efc7751fbd407e2b485e6a03b0f5c206501b8d26014a387c76b0e1d406623084a8a02f1a2c32d4fbf8ba6196a3cac7950b251a0634087bc8d1718ec3e487cd0d161a043dd87611f7e160c3224fcd8c760f442dd8fcc8ebf0dfc20646478c761dd47ef875f0cb61a2c2f78646a02b0bdc1aa50138f961d7a7efc63b09da13ac2c48fde9eef18ec3b087bd1eed198631c8660a02318dc2de828b0c8a403e1a8900d8f7a1efc38a500b8c36197a3bac6370f921f3434586810f761d847bb46878d0e1dd2804c0ef026d401e2e9861b0cb540163af868b0eda149a801c4cd095117f619c85fc9feb16f47fa865aa00311a4235802885430d14339429d8542019c14e465d8bb618e430d833f0cb93ffe1ef83dd00513ff631c863f1e7e3fee31c86170bae19722acc52b0ab13fe629985df074615927fbc3d71fa13fd679f86449fe7085c108854883e714cc29b81f29fdf3fbc2c947918d161e442c947938b260a043c987bf0de13fc62c987bb0f961e427f7c79709d21d9e34387669fdb1efc3b04feb87b60f640144fe98cb62dce5b987609fcf00940b24fe5811a0d9407b80289fc70ca42e482689fc30a4c2f347518ea21f3a7efc5f90cb53f7629a853700511cee3d2873a9fb705840b180289fb3179c7ebc7bd0f7e1e7a7eacf330f393f4e2d986f30bce1bbc3e5879c9fa3172c7cc4fcf87a218e47e6c7cd0d021d843e4868b0f7618fc2f884e89f97174c7e4c6390cb93f1e14985e89f8b14c42e085489f8306d40fc4fbb8a6217147cc4f3f9f761f223c4c63904523f023a8c7b50f111bce114828d05011a1679f85928d071e2c3d28750850f14ac2e7859f0cba1f243e787d10d161a0c342879d0f121bcc2ac8281050e0e2c2c280af0872110c2f44fc381aa0a8a7e0c3390516198c7db82809f7f18ec27485f10c85196e31c865a8e6b1d7c3e587349f7b1d7c7ddc7cb0f753ee63d286f29f6f1bcc3d287d083e3011c0f846938f361a4a7dac037042206b40ec4fb3808e084c0f840a78066096c0534fb181da03ac3044faf85620c6a7d4c4ad0c113a0e7d48e8307523a2a7d6cfad1c66083c7224fad8416083472a4fab81ee11fc2384fa987560ed47404fa7806a05340384fa5835a075a7d1c5310a6a0e0a7cdcf9b1cfa0ebc7484e759cea0ea41d38e769ceb3a041d78e749f43170c2bf4f9f99660ea465a4f9d9f3a3a1c1d38e7c9f3b0eb41d98e749f370edc1d98e769f3308c42d44f978bbe3e561eb85a89f27011c10a80709f2303a40884f8f81d2053408844b9897218227c6c049078201c27c5cea50bc63a4a7c4c25b05493e1e72186691c8d3e1629986089f0709847bd4f8181d20b640884f7f9ef602a47bec5cb04d13dee01980a68dab1ee436a4f798422011c0d681f48e571edc39546478f76191a7bbc4eb09da17c47b9c5830c8d3d66118826f04d20c8403f80d5015109160df82449ea317043294f4f8c72186c1a086629e930f2c038473981ce0452122c36b0c22025429485410efa1a0c3748739048a16441f64f4380ca139263ac38b08ba13342534ac7958e314a61dcf630a412dce34087cc964f0e740144ac798ea3d0c34587130f762dcc0aa8c3b164e0ce45f68f73158e08c41914c3b8c720cbc5938f7317da2b1c118832106523d425f6c28b06a109162df824496e731d47a1868b0f762dcc7ac8c7296e731d44e38f430d161de43b687130d86140c7a4852509963dcc61d8329064e19340b5816d158e2dcc07d8101012a305c5f6849906d20dfc6368f478a52184c2dc8f469877140c31c8c3b065e3d3c3e686810ec213ac276845f07a2305c5f68f7589e6171c32b4f7385622dcc5dc83351ee30be41a74f5f820211e27a4c9c71e861a2c3618f5f06520c9c0b68ac716e602547a48f4d17d93d7e3298f5f0ca93d362e386509e87140c3e48f4d1e853dbe15882e29edb13342904f6b8a62151a7b4c6b70f621a9a7b3c7d50e3b0d44344c6890e393d961e2862c9ec73ccc3b64f61868e39627afc6491cc93d7609181869eb70ddc0144f598c723cdc56386430c8a183c305860d0b5616ec5b98c6d182e2fb47abc1d31eab14c41bf854e9ea7183c2de86409ea331cc32186450c1e16f45b98325158d3d3e31c865f1e9b186c5dc4f4b8c72197c33085ef0b021902122c09504893d260b5816d0202025460b84f317d93d1e0df85409e8b18e43af87610d161a043dd87cd0c7e160432d4f438c72196c7a0c5db164d17f631c865f0f9a1a043b083d10b7e3d042fe84e8987730ec18d4f418c72176c114865d0b261f3479fc7bf0f253cf631d845f09d13cee14585db06720d3432e8f398e263cce3e587c898770c740aa8231158e168431d8f3318e616f479b87bb0d161d7c2768c3b09d53cde2de86449877162431d84610be217e461d863f0f761a2c3e4865b18ea14543394f33863a05542cd863b1e6613b427583d108be2fb460b8f3589e6195a799c231158e2c9c3af868b0e260a2c1a88b2706622ee2798c09502d93cbe032806b0549) (ReplayFast.packedGroup 6 0xdb6018836c86e300c41b8409b8056026a04bc02b012d02660158098813b00ac04e4127807a049a092c03d0249041e0168106816300ec05840b5807602d2059c03b016502de01d80b683d700fc0f541ed807e07b20f4c03f03d10426016810886e700c41b941c5805e0712082c02d02090e4e0208392872b01041ca439180820e421cbc041072d197e31c865e8aaf14ac2ab46e78f7e1b9a362c7bf0d891cde3df87368eef1efc3bd46978f961a5a3a6c7cb0f091d0e3e5874c8e071f2c38146cb8f961b2a33ec79b0cf91b863cd86e08db31e6c36c469f8f361a7a354c79b0d511cc63cd87428e5f1e6c398467b8f6219ea392c7b10e491b7e3d886de8d6f1ec435b46ad8f621ab238fc7b10e5d1c2e38f870a8e031c7c38046ed8e3e1bb2368c71f0da11b2638f86c886b71ddc1ad474b8eee1d2a39ec7770e791b3e3bb86ce8d8f1ddc363477d8f4a1e523b5c7a50f451bee3da86fa8e8f1ed43a347298f6a1df2388c7110e511d76388875c8e8b1c443a247338e221cca311c76b0c451c8e3b5878e8deb1dac37a46e38ed61b8a36dc76b0db51c863dc87228d7f1ee435f46798f6e19e236ec7b70db9188e3d986228c031ebc30046978f5218022c9c7990b251a563cb859286b71c841ad40538d2e014a347c69500a51a3634780528cff1a34029400d8cfe003233ec67d001919ee33d800c9fc70dac2db861107da024413781bb0a81191631b86448cc718e433144ed8c7613b2278c63b09e113a631d84e889d718ec27544ef8c7613ba29fc5290a7d15062948540848b16fc1224fc1808a414a7d2c0471f813e8e10881f0814f03540534f918a623fca7c7c2311fc53dde02290089ea708447d24ddf806a3e3a6acc0351f21327e03f8f8283eb011c0fa41f9808e07e21d2c049074907de02381f683af00dc0eb40ab806602aa054c033015106e629b81b886cf14d41b34115806a0452089c0350225044601a81108acb14cc2b24739806a1ce2098c045026104ce0228132826f011409b4135808a04d205fc043017d02b601980ac825f01140974117806a045a2a4c5310a911536298854c8ac714cc2b145618a6615822afc5330abd075601b81d483bb00dc0ee41d9806e07620edc03703b50e0e01c8382870300e41c0438780720e1a1c2c03907090e2601c83888f9318dc7a9454b8a62152a2a7c5310a9d1ef601b909083e7011c0f9478b80723e8a3b0cbbd0ec21e2c2ca8aef173219bc31fc32f175a2e8c31f9011151518fe2d586370b8a172c5d98b830c160f4431f8fbd204d1e2e5cc8a1f17722bbc31b8bbf217a1f243e587bb0b5619123b0c78b0bc21d823c5cbbd217615543b0ca1f15de2efc1a183471ce515565cc81350c5e391c33684ff1772187457785d90a5618dc50f8ba308c2155413b85570f0e1efc3b08f7709d205d41e78ddf193e16a40d981f88aab19b45d68ba309fe18dc5778bb90aaa019c2bf85310c62132c1458a8b0a4a3e643b783cf2079155630e8aef0bb214ac31b88af00e235642be8bb30b6a182c31f87c30f7a1e943df878b0ede15542518524a17b0d0c28990a48cf319e400650bb8ace18ba85cc461174535666ac8c9f011302fc04380890b512b2e5658291052629da565cb2b05162b2a85bc3a50a6a0d8c3044d1f9a3e363c0b38dbca16b182407c90aea167169411b82350c1242c6236846f005142be2d285a3011e3f72856cebb1da20bac6f050ab8c0a0ae415b8fff0b5142a62dc81bf047d291e854850b0a06291a854cc4b0a222942853c049098d42962ec86170cc5428e29b85a503b209aa767c4e30c6136266c482771d9d151e7b28546a143136c318504f80420f7c827509f88ce125284ec3df017a023a84dc14b029218c284cc62d0c5e054418350978906182284ac3d70879424e26f84c6a123016400c81d8a11f356c68881671aa142367058dd302ea35b2845c015002e0592844c4e10c59421e29585d90c3e421a812d0250f79421e0f38556a10b182c2da86418c6e190237ec6fd0dd71e94375508382ce3282840c035006e3dba6fccdfb1b2e059c6934d959e720d3a321c6370c8534966fc8d2502ce365283fcdad02ce34f283ec24b0b5141ee6d68d3d02ce384283cc4610a1a13aa83bc50d0cb534ae69581671bfd41d63e38689069941ce2578608a0e306fc838502fa05e41b23bfc2c10efe1e9437e50718c2614a42dc828b045214fc11f906f8efa1ed4374506b851641aa836c2a905f20bba377c7cb0ddd33360fe8ccca0af415c029506b84520a0239ac73507d141a626d84c0a0cf1e943bf46a380761edc35180b2a0cb00ec05983430169418e2eb85548d231ec43488052a0834104029469380a61a4c0e050618c1616d429482e1037614fc320905f8efa1ed43e0505d896612dc0d4505b8ea61ace3db86b28f571efc3d586008d571ee4355505980a6025c82bc69b0d1d415606f8126a0a7052c097505198d6312c2868c32a09f0e94220504d85e21f3c383c7b50e0d412e30987ad8f6a1eb430046f98f7e1be2824c7b70d451a0e30b85d7098a130c27f838b0cc61d442aa44a78c3a129c34185548d371ee434d50478a1a405a822c69b0f721ad2611c5031845410e02981c30d271b5434744d989b2014c3498758a083410434847578eae41063d887408daf1ec436b48f391e223cc038503f81a6)) (q (ReplayFast.packedGroup 6 0x153c20a840d0b52074c06b910781023dea882c235046e40043045103974611845d6863d09f60f5c4bc815709d61da43b390130d921f143b6816d0c86191429380910c1616ac221841106fe2eca880c4ff218a14545cc463f88be18fa87fc7c50d8e05b21c6c3a3086d078e2ba838d0b6e2eca08eca1f175a078c08e8ea2a1eb15d445650ef86c20e0285cc5dd0cd93d167a284e90b061624459c6411e7e196a3dcc6150f5918fe30687b91e8a13a43e690ee823b42e45d6811d143e2e8c31f851d21f2047231fc515173218fc5de811f1706418c3b486c921e918fe81988b30a2a2e6481985df09fe14cc577863f0b5210a41eb855f170615d47fa860b176522ce45988af062a08d411b90011f0942e685c8b8ca1fb1dbc3b686811e6619042c0865aa1f73ccc27490ef8b12196a85cc11d0bbe287c5d68ba3217214741d1855f0ace2efc27f85751766184487d8bbd067643bc5c18f7f06d616dc3b290670a7943be08e85df0a66171c32990ef1ce543ee308845f0b6a1904827c7bb2026413a85cc45f09fe145485c8b98871b159c2ba838d176543e629983a308ce428426d90a4a1ef055c79850f5823e2e0c4bc81571e622a2c879c5c90652194a878c57521c543be1eb90ed8b8e0c2c2d450eb8ece13aa871c55f0ac616547c890e303e143a679f8640a1cf06c40ea50e5820211ec320874b0f89438e0d68548a1c30dac23b83e921bf1cec3a450dd88ce124286dc383092115de2bb855ea1b3085c0f850d7829a0c1a0dac1b503e143367d882cd0221429630484c501e24322829cfed09d12ee6306900a823b287c5d681e3023a3a8a458c36d0e22014a2a3c5c10ca104765dc8547177a04745d6806d026a2e6427f806f00d222bc5d190cd11622e3427090d6977313fc08e8bb90a2a2efc5d190230f9a3fb44578a1f2196414a2a3c11d00da151c5cc8135214a2e34270806f00da01a445790d7a1123e3486ace991d12128c6ec50a5975a151c8528b988a8f13fc08e8bb9115e432c5c6860d0a8e19043dd8f330a2a408c5df45478b5616d45d9857b0a8d432e26e806f00da01a423390891f1a0f1c865437d8b860df47b550d38f561f32300c7670c0143462e08f6a91631184037806d099a22c4193830691633d443298bb30b8e18445c1836b1161433e04280bea19b18bc1e68630a197125426280e7025d43260a4812e823b287c5d681e3023a3a8a863c2230afd047608e8a1f218e2efc27f8bb920461f5434482f706760d3a863cba30a2a2e642f0866f065e118427f811d143e413c17b87690d120d3a862c4cd2051430e10f8306a183053408850bf9e2e13b21a5c28b069542f62cb8608a1773ec4088422d8b6e08b2458c8b11efd428e0e982dc9d9f16f4320411da1462e6450f8bad03c604747678ba3171a118485cc4cd12f241860ab9060a14b2e8c2668a1f03c640a681487b99fda1a043dc50a3a0f20472848c6b30cfd41e626f86308ebf170c3af506387a21e6a830cfef09d541562668524a0a72e3422f904f9f0213aa81ec53d204f11dc3a58780a01716ec32048ad8b860dfc7b543e79f7a190a08eca1f023a0f9c4568bbe83c713fc28581e29feb16ec7f98f179f7a19022aac5c70ca5047e2e384f30ca104765778a1f023a09f478b411d943e04745d6844315de2ee42aa8bbd023e14543188bbf09960d0c61d87ae8aab287c08e8bad08862bbc5dc8ff50aaa2efc1a187af20131f4c34385268aab2e6408e842315de22cc457862f0cde159c31f855501b208840384ff5a14214545c68bbf174618341a186171e8a3ff42c18f3c9fe711841c7c3d109d104761c783e7023a0e3c28a8ea29fdf404c7e9c76d0a493f3e10c81dc9f5708842bf48b188ee1d1c3b1438f943e2efc1c788ad8a222e8a3b0c0ef025d1a560ab855787a213b2253c4c7098211bc097438f97722bbc50f8bbf06861ebc3e986870c62132c2928bac871b1844116c36b0a79047608e811f177904765cc8a1f023a13fc28981e384fa2efa08ec6370ec22ee45cc861d15de176429588b3115a22c44578a1f1f561784317856704422e8c5d6807108c2030406886310996129c1c5838d071e10ec1e783d70f362e0c3b287630ece16ec816874f0d2a155c80c822d0456078c08e4fab8a3a2bbc50f8f17977e0d0c78b4f8182ae25e221cc59f08711d864598761023f047c7c0452386ba0e9208fc6310c5e047c1f3c4ff04fb1784336411f8ace2e645dc8aef0bb214ac50f811f0b56171c2e48b83151608a45d1863b08c20f447f7411f89962e6430e85d90a56194485c85e10cde0cbc5d684e5174613cc31d8b8312f20f440ab84e90eca1da4809902d0d921b443b6855702da062429183e704fa1df208ec11d023e3e2633c867e9f032bbc50f8bbf06862e64289851d1e2f0d1c78b4f7f87a23cf2143c639050d1a0e31c86829ee7065c0b24f3b8c6e418279bc6371fe9022602180888f9714c485147bf802a413a253c52b094d1ee631b8f728f6f0a347e947b580663dfa3d9c6391e75151e29885468f13176c3c447b18b5e3f3a3d7c63921491ea601e90548f4b14ac83147a38c7241e23cdc63b204d1e6631b8f368f2f052418346f38baa1bca3cac63920151e3e2568faa8f0b05347c0477b81aa3e2229ec5290a79040e0168102838700bc0e141c1805e07021b7c03106dd) (ReplayFast.packedGroup 6 0x14941da80c7027e1d5a08dc17305e61d9c3e9811b02ae46544e7411b82e60474809876d0ece1f4c3b486d10d9205cc179851d214a1a0c324864d051e136c23384f308e6126c1999187030e23fc48188fd120231a44e78bf10232046c29385251e621314222844909aa2b34214842f07321d6411885a90f1642ac80d8321092a3d6417e878519550a3e0b984f707c20a3c8b1833b023a126c8c387d30d9e1a1c8cb815502ae453c4068809056245a28cbc4eb0312061c22f811b181a149c29283b5018e1d5a269c5db163d0a3e809876d0ece1f4c3b486890da205cc08e8333230e23f44808c69139e3074293852502ae0ed42698189018e11443a0869105fa0d4c1478b2c8d87404c361518d8516391a85ed0bd0ca542960b982f30d06047419990a5064e0ca48cb84f3231a46448b8815712ca0be46ca9186a31b05cc08e87670fa6461c8c65197864e0ccc8cb815722e1465e8a789cea14b05cc179851d0d063d448ba86530b2e42928bac55509ed452607b913988e200840b251358246188489944ab8eb21352179c68305e612ac0ab89b9226a13cc4c390630a2a268a89ac68305e612ac0ab89b902e604744cb851522ea268a4e3c7710a4912ae8a484f322710bce89a815702e6047434186750ec61d3c3838765205a0ccc28a85e1134611840918621095612a41c584cb0c6218b44a782f70ace0bcc84381df0aca271a89ad1350ed1456e859831aa26b1b443648173023a0ccc34181870246145489a864d0cd2396289ac9a30bc2456c89a8e72a2b713cc5ea8f3121e62ab289ac4f70b8e0f5c329830d061632842d44fa58b761912639c0ef02611a0e7d28c7318f20cec33b81730a3a1a0c27c4c739f4a31cc8ad9134a2eb1334091862120321d0e29287430ed944d689a84eaa20b0cdc8084fa582e604748ba91050c360d0433b87950eea1f343ea815502ae1a0434491970b4210d42ef834706460ac47d283511b123dc456e51978f3213ec49b8cbf1fed44ce17c82a905e131ce0b9811d06661d9c8cb8c73233619dc3b486d1139a055c0c381232265466e3b39197233546763e987c51e9531ce6398c79233705cc8ba4c738ec61d3c3838765205a05cc28a85e1023a45d41998c3f08c2048c31084ab09520e2c2658b2b0c6218b417b856705e6421c0ef856518e546662e48652a32f1f4c0b99195a30e04728a7c63b132e453c4b2519389d613a40ab83d1130d46465f88695139d458e60e845f22c5463e2ef83a30abd46363b486c9159a2fc487b89cea14b119c87c84db214218b485290c78782431a8c5c101139d46260df86130a7d461e1a08794a30b0d0c8c1c5db0cc146063068642a25b44b4329517f837e0b0289cd13909d545f62da85bd158145ee0ab917988be13aa2a0c36b0a8145de0e982e2a2eb047488283330cee273c0ab9174a29314548a4513f856242cc7d75105823a45dc332866909f213ec199913f02aa055c404880d195e45e48828322a2f332bc4068809056240d47e8832d1cb144fe89f84eb08b645e289fc7690ece1b443e2917b07ae1e6465781871fa244fa8bdc46722f332bc70091011cb145de08e84fb066645d40ab8e73197e19ac4a790111fee24da8b8d1711ce545d67398e1122e70c347325171861a38428b7c2f7069d45b63208f3f0cbd45ae13784070a9d45a68598320871b0f5c2ef838ca2cf170c7b551658b1a13a28b1c4eb02ae273a8b0c5bb17c9457e03e8028a2bb183c320515b82ae27328acc5bd047d45460a3812ea1970ac4190468389b6119c47d90a1219618b487c85670d0631ca8a7c45f0c360aa430a914f22a213a28abc1d30a91455627c837f228a153c0e98b5ea2a7079c1404683a18e14ac3418531097e42928a8c5890b1a434c7a7514f8c361d8c3b387ad0fa6161c7a747518ea2421a3abc4510eae13528a6c2b106391dd63ba865ea297159c2b0514989da13ac1e8846117a9451e0e9854ea28b183c3215143826e3ddc078831ca2831a5c3dd513f82462ab289ec1230c42400e22e9002a273145489c513b8b4e09b289cc46108be2fe289bc14b026944d623091338a2a30fa898c21503ed44be2b38548a25b1654337512980ca116250fc2b105bd047650f9129143e2eb45d18505023a25e40ab8e611cde0c34706512b84c616a2894c33715dd449e355868ca24b074c891c5c50a9d44862e18384a23f160c320511d864e195a88dc619099a3d8e32f8f630a494466118831aa0830ac43044f81a04a149259cd04108a1078e3b387d30cbd047627f811d0a3a2e8c59c8bad1706287c0f18b8d08ce0f445df84db06763e0427687690ece1b443e98187204604645639103874613120f1cbbf1efe1d943b390670fa6408c56383a30bbe078c2af4b399746287c59c8b8d22322ef42e384f30cae119c8815119975a3e045df8fdf0eea1d9c81187c5158e43d48428bb2a22f182c3204b3987ae2efc5d6845f1f020cec27587690ece404c36887d30eda062481186610a4e02bc56385cf08860e8c21d411d823a2ce433a8bbca207287c5d1897902ae32e470591018622182259cca1f023a2e8c5d69101171a199427f85151732440c59c8b83222b418c889c5bb22231d9c887c7c50c89413e1188fae967311841eb8b39209e190a886c323221708d4884c23720012ce6307860b16722ecc298837f0b86))) (q (q (ReplayFast.packedGroup 6 0x419c3b252498a7a0fa4923c73d0f013d961c483c71ec9491610e81dca4874304318523d855224fa178c2f1129125361e3838285e30bc44a8860d0c16183c4a1894b127a14c44a78947129a250427d923d0a02251426d8467092618241688e5e929b16bc7ab88ad21ea248c2b3894d0f320a4c2e88fd8a47b0bc44a8860b0c1e24f44a3894f0b5e252c2f8838f07a2111c3b287670e761f141f4879906d2449449146e7853a0a4c72344a989f63a7a178c6e712a60bc42ca85c91246253c33a866f0cda13fc14e82931f0d0bc637389530cea1944329893f0dce254c33a85f10bc209f428d85150cde13fc4848945065e251c09182f10ec648f44a18615064e24f2178c5f30bde17c4383874f05e212a417b84cb0c6148ee149834c8dcf1b9c2f785f1128e140c1c787670fa63efc4a7522787a2251a8a3c5d30b62111c2f246e78dce1f342f7894f0ba648ea373c6e71286490c4a346e79fda25042f785f10c1a184430a8951129624f42e389470a061b9c27491471ed6160c2c48923129e159c913865a8dcf250430689510b8e185449e86e71fda17c428184e909d616442c1858902aa4474203878b128218344a885c70c2a24f4308894b0bde193432d894f0fa21dac92289230526179c2b38549037608fa922c1d30a9209c42b382890bcd490e340924524862542922d223129d490e28185ef0be2253c2e9865b0fa21f343b58fed247a0e3c4a085c70cae0ca41938923127a16cc14986130bce252c920c567115948fe19a893ea47b13a427983d1128148ee32d92398a06251a884c607240e44241904f578b963d5a91bc3411eb9489e14992270fa148d61588f6f05ba053408952338eee1e7a918cf331f9148be37687a6a45b170c20684151ed6035c2be857b00e148ae138826d039208cc01452298ad214f2913c76b0bcd489630d893ea44716bc32252219faa196a8ddc5072375455e2e29156a43f2b1c630478d8f1a1c2c17a41b58af206d42b2521d88b2034c22041298046007409491a6a4370af40e052199f2e0e9290bc149242b04cc079c0f301e21822909c07d019e02fa37ac6f50cfd484623a920f81be041a906c5950b3e1042905c5650afd105e20b8599081d482620583f70b51481e15b823506411c9e36d8726a40b17142a44f95870a0e042e18f948deb1acc0928173017d1b7601580cb0cfd1b4e1e58458887f1ccc35e4439887210fa2b5c5dd0ce50a6634786f5053107ae01f802f035615ac0f586dd0da619fc2b681c2a4070a8c723520181b211628ffd1ef08b1111603584448017049400581e8a3fb087c15150958bc24252821c5950b3e104a2b5c02f0ad615a4821436f8ad20dba38ec71d0f4d47ee0778fc0a3f33ec408951c38b5e470a8fbcf71201a47d62d7915ca3e70d542f3876b0e3147c62e48656a3df0fcc20185a8a3db081c017803d027a406a8f5c47f0c1147a635686a6a3cf15141c251e581ea1822350c0df020901460d881d8809f0b4c088404d809e013402881c10db61ac43508103000a025a8edc04f009a001c00591daa3c712dc09951e18b8615228efc49b09c947760748112a3b7025c3418104a3b303840b38104a3af01fc05451d5811605928e9c6db0d6107b617581ab03d947461ae85230aea0e128e7c0750166026434d86a4a39b040c3c28126a3971a6c04c51c980ea02d28e3c48b02252c9e85891a7098204b459351c5843207628e1cfd90c811d0e7ff8742a383086c0eb51bf85520be416051bd8d4e1adc09351bb8a062c228dcc2531ef546de283850d1889453e8a7834ca36b031471e51b380f202ca8d8c0c71ac146be0168031005e36ba8d6c0d1011146ae230845d180d46a60808db2a34f42c426150e58c1e4392291c3bb0a4546960d581c0a347095c0eb4c3980622ce2611cc39184630b28d0c0d10535467e158919b868e0c728cbc2b1064216943044f8983ca3e228cac14f022d464e118831ea3233cfc322516f85720c828b1cf3f0c852026266810108ba11e23c2c6ab0d691d0e2ef85a88237046c40481730e861e143268c59023a0d0472c8173068d455603f816491fb02140b248098f0a046c3a18c5902e60cec47e87d50d1204744048e648f0b046c3a187850f763ccc47e514382ea359a480c6fb05851e2e19382b10ca6166c1904743823624040b9811d0666145461381230e86193433491431b911d0e4d7874309e62f7c8798ab50b7e025455a8b17053a0a2c1148e3504861e2c8a7c6e70e291d0e3108c490e86300a89ac61505f20aa4855c101058542961999134a007048c6e44903857a34a23a1c4cd0e86400a480c5150bc2046c624878509f21f143e386870d12149426589030cd2309c0b9811d0666048c4808dc908d604da481c66f0c620cbc8b7490186663dc4657904116bd23f60b9919518b1202658b878b864e0ca45af8ab505f20d2a3c2cc5709f61e643229085156a16ac8aa8c4e8eaf183476745418b6e150234fc0970d071a7c357444986660472222c06505450bce1e883ec851f040423d411b82e60bcc28e849b0d064294326828f08e613cc08d9193232217e42ff833b0cbe1f3c3e987d50e0e1b3c34386890eae05540ab89b9101a2024403880b130e149c2929169088a1124158811d12ca0be4836835305e207fc09f84aba03612aa3abc4ed0312061c1e88be50a4e) (ReplayFast.packedGroup 6 0x440a783c900e14c7e1df8070a61b406c3ac84d6a5773b6c1748ed0a3cb035c95d505782ce01dc0659057261909c607b91e484cf099c2cd8270a63b3da4092531b803a3dea985c16726154c661e38384a62f0f041d2531583aa499c0ec531386ba0eec1c0531183f23aea987c3c509c94c3606583e501314c2e03b8098a613145492e530787520e42982c22300e11aee38786baa6071664220530180ea030c05952ff81e604c297ec0ef02654bee03e80cf01514be610e8f8ca5ef039c0994845908e211403847b580fe1ed28e3c0e9238d4bd61588fa8a5e7003c00a8070a5cb064497246db81e61b6a978c35f07054bbe020835911614bb616581d8a5d7177c2b052e985ae377a973c081010616a2972c4b518e54b8e1e4814b096a13928f3c3c723cd4936108924ca5c305d48d94105805a041296fc3590aa60e4a96ec193219d4b6e12e829ca5b30ffc96a4c73829631ca96bc0cf1ef5106e20d84270b514b561e484588e5b0e9c1ac839106da1c8439652d38a2a09f2968c61b066a0be481d8fc8a59f0cac8f852cd86c20e1a215c42b086616a2081c0e1057a040a04dc23d01351b6e0a584b5026107060d586e30db6070236ac1ab007e1a3434786d50dc607060e0828b03d1471e0a791c69e8701a47a152cb803e02fa964c46709b612527a4c0d91e911e1e134826f01aa02a23bbc53f0eee1e1a963c0851fb949ce9599272a587169496152c580aa0a8a961c26f257e09b294ad29519594b062f18cb4a513180c1b48475092a4a2295cc13b01be0492666c3c92401332695c8ccd1991041680d86af02094afe298853723894af60a380e702254aee20080a8a57308241018cc08d2706ac34952b7891e101c1c352b581a20a8a959c01500aa02a2958c2d924f9321601f803b19094a4e1df9292a55f32dc65d851f19694ab635c812699ff33fc2f18cd8a55703a408a52a99ab2015c93a5265828e499293ec5310a6e49f2953c53b19614a96020803d192d4a8e30184c5083a130a950c5310a6e08740ec529f843a09aa81ec5b706d640f294ec5012537118427552998a6214d42448384a52f017403380d701b21f2a94ad26b19711c8e391868ea52714cc29a84b3074940be30f8331210e079c81752918fd21fb403847e38fc61f94038528f87f20f0c1c1528d85d6324a93ac03524e94a2e0a68116a51314c42999289132d1c46029871106e54a264ca856913254a1e1e180d707fa1162942cc1d0ad23062941c5310a66016c02c857ea50349c4319527f8afe426293ec21b03b149ee200927981ae1162160c6130a760b02682ccab194a0af46444cf78a6214cc2bf4c9d99ee34142518c9ca4ef088c183527581d249ce03f8fdca4e314c4299926f80da01ac2bf526d89164652935c64d197d49a67da924d24cf17147b551e38296478a932c0e70221498e1ae8384a4c312f4304525f842a07d292dc0e7028e04ca926c1ad03a92b6e307860b15b5443615b8235063543662b290d90abd3ad62a7821d1ed5352e2e5826e92a3053c6ac494b9a963ad411e8ee2928f035406c841089e31184278494586d649224a1c61b1f91250610d81dc927f1254203849292470c9c32942f188ce1822123c94f128e091c4a585e112a5091e12384ff1296254c15089090a0a2522123c949048e252c4a9893f12a20bc44a284670a2a13e474d42f1848e116c17885af0c821eec80984eb02aa252c4a985e10c06181c3f187e51fea25041eb8fd112460a7414990c51f0e44344a1523d8bc2146c150493f9296254c33a90f324c524f67678fd71fc1091e12389510b5e49844a28947247a49342c6894908c218ec17885010c821eec80984eb02aa465c49e893f0552188434b524d848e25442d7894724c2251423082f1129214043208fbd09d148f64a58953048e25442d7894724c22514230863b05e219043e087bb202648f44a4850109d213ac2c6815524b61eb415386090b4a0c8c1978669068a497c49f523da4c225144a3924d048e25442d782f10c82118492d923d05620c943048923053a0a4c66f523d927a1eec80987c10c760bc4274858d247a1eb2123c94724c22514230863b1296254c17889490a02499492d90f312460a741498cdf19ba182415387ab0d2e1eb43cf86e50ec63b9418482470b9e19ba932c94b0cea254a930c94b12a6145493052638dce248a930c94b12a649741978345127e09f492fc909128e252c4a98675129225442828cbb23ee410449e525d8bc219ca0f5c20903d5496e310893e9cd338f473483491c9949560918dd4a473052409a522780ca04ba912c3a3098141de30c90769297252c4a44f3d8b8a09b279ac4430ace17924a5d2250ba648e432d87cd0d02488c4a88fed0fa21dac375873b048e252c4a084470b6217a4144829312461724118826d0122489c1f5494b8ba648e432d87d10dd61dac3e68fed0d02488c4a882470f9e18e417887e30fca171c79a8943128e117c27484eb0b1a05543d682a724aa13348b48944848f0ca41938923127a0a4c2d98fe10bd2159c22184471282171c1eb894b047e091c2c88091082613cc4a38f3d12853e5e2998f96a4b30cd47e452578ad217447f052558fa61a1c4a4852524722522929c5050a494946149823e9fc316cc7f0494b837606fc2a4894aa49f1e44372524d89fe143413e8952a497)) (q (ReplayFast.packedGroup 6 0x50ee191831f05620cb2a1cc5c3082150de5d38331163550d6a188e6ca867059c69b5431861a397aa17c1011135150e2a185cca85b0d1c827542b808e01242b246e18b4e09aa0f4c1e90dc21ae2a14c29106a11afe35f815ea84f0cc44fe542586622e8aa11c9e7051627f2a10cadd051629faa0fcab505162c5a1f5c3d107d55076198941b83ce1bcaa0cc15702d5505e14893f2a4773b3c806923aa82b0d247365413805a00c423d454b8b86152aa08cfb1022948ce30885b1246608b2a07d1cf048550368d081a2a48f11d474a42f3a48e0bcaa05c36b1ddd502601383772745501e00e8112a80b1b240b5522fa45e17a2a01c119099150067dc876b0502179c8a5c1df22954e1e1599386a7ff17742b053fd878a0e029c3c22f270d4fee21e93f98b32169c13753f785260d429fac3d70825472e8e5868c82df1bfc363816ea7e70cdc1a853f1812a16fc12153ef86620d429f6ce431bf605e46e153eb839209ba9f4cd651b8e060c73053e794c20a444ff53e59ada374c0c18e9aa7c705348ee53e184620ac41928320a09f0c94827440987ea10242d453df81224e929eec45f27b53f8e833873b1fc54f6e1e884eea7b34b9c05451bfa37e25f29ebd0490e4d4f563c3807f04dd48ce91985e6a7a70bdc31953d181aa02b29e7c5950b3e10329ced39d06414f361e28384a46f48dc19053cb8baa179a9e4c5750ac14f1e0ab8dfaa7534e8c9d483809fcf00847f353c586be0e029ddc1571c151d160298745089d4ebe2ba90f10a9215341dd835d0b860e0237cc34f0df21c52566d3bb275e2b322b8c3b70ae14f0e597833117810e8602483a100514f0606b9330a4af16b42b49257246646223a6c74d0f394efe0808d96a77b088415253bb85260a2c596408d811a01fc20953b984e205921b2c3650c114ede22f84eea76b011402181a8a7670364152436586ca11c28c5d18b16ed4ec61988b9ca75f0a4453c53ad856e4dec19153ab94020cc451153a9a74601bc1e381d50a914e9e9d38331066627fa9d3ca21066e2bc29d2c5b304853d6e2e18f6b0a9207347ad53a38a9e3ad40ea53a1866a250a9cfc33b0a221982829d07708c2143482987cca73b4dec8e0539b80fe02aa9cccfe1272f1e443ce51c185624e5c0748f6f23820b7a9cbc2b1246a075c035821b02260b7a9cac08d02c91c2617782811f721c229c9c5670bcd4e4605d8438a71f039c098538d8b6a182c29f53438baa4d0a9c5c5cb08294b7e014804925bd4e26013836325bd4e1e0e481b89fbf14440ab8fdea70b4dec90353838ba60a4c968538185164dfe11490a8a03f0a4480f537d8bb215a49a1537b803e008c0b253798bb60a447b38660a17f0f4485f524f851a08a49278242a6ef007c11787868eef16b42b4877726dd4dd685486ed0f8d43a68748fc8a6df15a4843528989964a228ffc0d723fd1d0e2998742964f145c5934bc78b5e2f1a8b5c5c322d5070610381c0a5df0e9c97746bb827a1aea962c0592589446e283911aa16f012485b436d87720db29a2c5af26894d0e2d79342a63b05d498e4f4f8a263d3a094c05f025145460739150a18b140486247cb8b2e1f2a3dbc5d50f6d4b7e2ee90d89287174c4a1410982820422081c1410205026e064809aa4e70ecc96f521b806649ca8e7c0c3239d484609f9210a3a3081c90d5187878e474208dc4ff023514b6285918686b714b41ad536581aa4d9299cc32726714cbe1ed932ea5db086c97651a583fa469294bc597252d4b0e2cb92c2a393030c8e451a38432468a8dac0c7236946c606691b0a2fb16bc8be47a982761ea23d2c6170f494dae10981f48f1f0d843c7477b843e1dea96bc07d25ad498e1dd9262a5330f1494c4f53806e3d4a9b4c29120ea47d29a5c2b526952f1e87489428b0b30342d985af153a303c879867518224dac2c093691f921f447dc8c0d0b662a74118936b0b622f1c2c085ab0b0a3e5c9b7537396962e24581937185224b429b4d36918214dbe6058b0305220a040f38b88a6db0cac329536b866a2e229b4c61b17114d9e5b98662a073087c81c53658432095c15247058f561c141775363829a47e28f0c38123c20e12393c3b5019a19fa1b9c0d70159070e1d9853b01523dec1f0823906e61c9c0e14487890e18229b0c03d027e1a429afcf6b03ad070e101853b0356070a9aec06f00d20a8a9adc517098d4d662cc843c86db083c0a28690800700c4392869100060db29abc0d526614d5606890cea3b716842d38440809b476c0264109857a04229a9c0d70802475a990c14f2642044a9a8c5950b4209a29a7c01b07053d261108f48a69b023404585a8a6970acc0144fa3835a3e8a9a4c5bb07a20fa29a3c2b3056a3ffa9a2c2931d9e3f5e7eb85e8a6870a442f35341a2ba0aa48a0531da5c2038c98e533fa0921acc0598005024917d62ea82848b2717dc2fa8592a67b14ac2e88790a677170432b53399f5e48de2cd86569e9f48dc36887d51e9d4cae995840ca66f072c0dc5121a242104a207c40f0826170c93153359fba0d7430482b700514cce29a8531070948a62d69228a66301fc7bd532f81464cb6119808ea657172c7bd8416a65306fc75446a182761a8235dc3010d7604922b8c7230ae14c9e97583a4a64b01d49924f558b863d52992c0c301314c1e1ac9306a64747bc0545321802e) (q (ReplayFast.packedGroup 6 0x1a041c785f1201555ae2ee942aa88f0efc1e484368e3b0a4438e944e858f4514a2382c6a5f300dc97c5569aad2141c2868c48aad330c42818c268bef08a42de83390bb618e41e887990f861eec3be8f330bee51d2815c2292055559e30d833520d955962de8339232251d29bbc5c503964ddaab1c04500921322a4ac65d1759500e30b81e70cba0cfc3e887cf205a1c1ca019494a63f012498f556187ae0dd4a55478d82025062382c2a90c2a0be438245598f1a1562161c63b08be185416153f19baa19a46ec522f8b621754146922f27e1557e1de83a48f73117c3dc4ff18a5216d47f89084aabb1eec322555b81ae1b4a88bc5b7222d556610e81d6aaaf0adc11a8322a463176c5f6953f0e2617bc918555187a2554287fd0ff0f911e4e114828b0f2555561bc8496aaa7404c79984ed09d616242fc8662aaa313b43618f30a25f192c89785e69e8b118428686191e8945be08a92ab22dd4fce14893f30f8d553e19991f6a6d30ccc7b8517786624da2851c32527c20ac48bb90a31eae4f8aaa6c07f0051552e2ed83390cc5552601b803505c10b8e16e936305c5551e14989d2aa8b3904aa1c64d1c693bee22385b1289d3b86770864d1df5452e2ea85af0c821f0c7dc828d0de6452c8e14f7d84620c947be5541807e07f2a9fcecf201a2fb2a9ec5052a7739b4a9cce9f0cd23a6aa9bd4351c1554d61988becaa67169c20655319de614ec758552fa04a42124bfc15712fd54b63449448aa570cfca535529866a0ce457255278a4e03340658242a1f7404c87d5525866a2882a91c33b066a2432a90c33b066a285a7c4c343067e24320f0c1e11f1127ee4fd89f2aa3f0cd43ca51838672460a8c2c50b2309547679f8660aa371864a4455198a0a3832a8bc45d2a2d11ee22f836b08f5545e2668476a8070bd41c594028e6b16b41b583d11efe111c39a54778c3251daa8ac5d30cc1544e2878ff2aa234f747de8bb8aa1f0e742644f638a163d8a9b3c50d26ce1e8a391c7c30ed64d0a2b9c7230ae53d8e19d8f62aa1b3dfc9258540aa1719d4969517b8a0a45eaa84c5e1086d541e21b9505877e0e92a81c681201554062dd85f90bde3c5c1c746838d061a82982c3cb260953fe33a94fd8a3609f2a7dc50729f318647df537986724de27afc6151ebd53de281863ea9eb0aa430a87aaa9e713e420654f1852208a49d252598c364962a77c46709b6130a36fc2f926d11ade33a827c8d27140c2768b730f2907f60fe869280171adc36f800aa6af096c9ab54ed84aa4932a75c3e1262553a6079812ea9cf0f1401c804301a240e223ace7f1d3211d46d65127865247c2070c14301c2449aa72d3d11c811bfe06a82a485e708b41b582f288f311e437f54e381564e6c11b8320a9c3007403281108cfb19f4360815ea9bf4e3482f9084a9bb159c7e254db81be0412a6ccfc5249a1582a04c5c328114eb611a93ac8253015c09454d78a6241022a0c6110a81525630b9494845b184411652ed83624bb29a0cf8d00e2010c21c46f5807e1bd2143c617050d4cd63079340a313012499a46d5805e1b523bfc5b9231206fc3bf54d58b2a19b2a69c5dd1f46158286fd0df07d953462e0944ca99f0da42b390d0a39b037c8e654cd9806140c60654cb98ce140c62b54c9a0be1902a63c35d0705531635686a0a987111c2d885e8953316c454c516d8a0645b22cfc59f0829530628b9224a97f0f1424b54bd86d2125a9b6c5c926d9449e8938106a977140c1c754b987461322124c24904b216a24fdd18f13f514be29782ad0d2d3cf61188f3ca96f08a414693f0a73b13dc9ce40f181e204daa5ac52b18c952463ab8157292152ce0ca88fca96316bc32054af85620b8c0749234a95b079c52651418a52450484254ab873a0d9a8b2c04500860682480c9010f81438e7b5931321c50b0e080869705851eb63e087bb0f5a404c8b254a981e604daa53c5d3178d0b0e37b82c288f31d2c23c54a58bb6528e3d18b7320ed44fe193913ea943174c83b547b8c76196c3e7947b0f9941be2d6828d231241bc854549f8f5a1d8c274549d8bc219ba120c1bb0481526e2d0826ca9331f043a38478a92f0ddc1b354958bae1562a49c50d1479447e7f68681223e4edaa48cfbd22f1523e0d88608a91b0b3c304515384520a2c8a9547f852651fa9c7cf330dc9051e0a3938ea9170e8c2ef90d8a9130ce4a3a47938a5617640f387929fd33fa47bf54878a263082a42c4f70cad520e3b38f7ea903518455d947f85162c7aa3ec1e70ab151ee3d694799fda4592a3bc50d0c7d078e28681e30f4551d62ed8fc8a8e7174c2d790e8a8e326eca37d085136951b66db8db30c9a36d28a7d3810516453a8b1c5db0672458c7e4546b8b7a43a29f9c68927e550fea1f8322a8d30c4c2d45467817e10eaa32c3d70821518e7c38e36a8c30a4c1488a72a8bf068433481a2a8bb146c92e47038e061c4a1d0c3a121b141862829060a8b70ca488c4fef9fde45e29cec32726764e72a2cd3f10dda1da29ced2cf064e4ce41588657068a166c9ce455f8bba157aa2bc29127950e261e28388a8ab193476d54538ed61dcaa28c5c10a9d513e14885d50bd1513601c80370a9d512e1998352a8930ccc1a754478e021f1a1a5c331069551160808d9aa88708a414593f0a8834b9c055543f84620cb2a1ec56727a5) (ReplayFast.packedGroup 6 0x3274298853507760e0c93185330a4602bc2ce85a3087a12fc6498d0f251f101c65c4d0f87c211cc2d1859718f6104c992848f0d3a53146444c9d8a6214d465983bb07060f849318603251e327420e8c7b1976473c0c181731926567c8a8849287871d746588d0f07851a6609d94da878714c42998535196a0f0c9478c9d26660e0c63d83e1005601d40618099239e1a7434c8173209202d4aaf959d194e09dc7d58ca8aabf1ab438f8473007632f41d6955f196e532464486a11926563c6558141041e1a42ac7cccf197a0eb41c58cfb072e126c91c555f875a00ec30184cb06da124c65592b1194a08249b091511925343e1c580af0b3a168c221843a9a03180c2988535070e0e0c1e284928ebb32c43ae8d0119723274057859d0b4614c429a840707060eec21d4d018a6214d463d9083299232e4656848f19e24c643194cf39a1e56546804c9d8a6214d41e195a09937341c67a84a5193514f630585b50a79326664e8c99093a128464b4c9999e6129464c475d8eba02bc658859d0b4646f421e4ca3808a03bc651475d99621d748ded28f1971419629885331f551d76658875d253232e23aeccb5018e1d7464480af196216742d186030a6214cc29a8cb7028610ec1dd852324c60e0c24d84bf0a2a24fc649817118f6037c03a8cad061a32bc83281812379553630185310a6a0f1cad89318a80f193427c538d8c9a13ea3aeccb101d21d749b5c48f19711d76999806d02251af609386bd0eba135a435c2ed10d5457e021915ea51b09ac196524981ce3f727f8d4071ef53f6e24584f89e770aec9324ce388020dca66fc401252a13ea441c0431105336e29985352abd328e29b853500665532547c5b7249123de19a8aee9177181496082df257d22de12d829c814f01f40534273ab1e18ba0b8c27302e20cc40b8832f1fb656da139caf3116e22ec0b8832f0b4a181419b83232b76288a0b8ccbf0a6609cc5dd8531176e328c2b39295178216d484287c30ed605c414488f7177d05c666d80fb04e625f42d285970a622edc94a8bc11946159c84287c320ce4e340dd8a8f04d602443e286c702e1336e139897d0b4a165c2988bb7252a2f046518567210a1f0c833938d03762a3c13580910f8e1a243e286c719be181479d8b3d069e0af40b84a8f8a6209cc5db92951782328c2b38a8f0c1614cc5dd959b177d328e2998273177614c45db8ca30ad22efa651c273194657045e04ca38c7a19da139d5c304e6337c643c5310a6656443174c7d8a6614dc9b54b2989f232e2592d4c90c65254e64981751905220e01a85370a6a0214074802884e709cc298853718fa220caac8acd1652336a441c27318fa220c4a98a79252a2cbc66f860505c203ec2988b25210a1f143638ca9194a08f40b8488394f214c45928cdf0a6e076c4418ae098fb09cc6568cdf064a2b8417c8caa98df56249de48f78ba2179a273ccab04f34a34653427399be169430285310a6609cc13c83211fe2079c63789cb09ce4a5412d93e118ee2dd430585b505520be46518c7d02ce2402441c2f9037e3312273c29d04e509e6299853703f2329c299888303ce23dc13c42738a663fc444181e711ee09cc13cd5bb068e32ba139c5a50c0a0c8c1a38ca90c0a169419185330a62079c6378cdf04f209dc139828b15924a549f08c7716ea18dc17c8ca3190e067c67184e718a93fc6299853703f2329a273c4e71fe1572693a805526612ca6298853316522cb42b48b24ab8f01b40378306ab6b058c1a3557398be15a46344cdfa52a337a67dccfb1965337e66f9573253219dc6865573ab6a19dc316528f8a6214d49474cfb994e154c65e48f991f2343a675c14d2ae5333e299853724bd23e6667855319f5220e45d88f903ce220a66fccdf252a49f416a867719d5571610f93b299bf337cae1d2950ced5706674864d1a1156fe326867699e30b5c9454ccb9a1e33c429d8cca99bf337c2998537043e07d4ada85311a1e33c46658ccf0a7631bc5db81e7164956f69538cbc99bf56d42988d0f19e2332c66f853b18e20a4459255bb82c2058c7ee55b9832e0c82adbcaf3066628027edc5a50c0a14dc29a888111063f6c19155b58c4e32fa817cc65164640bc5d855b3a5e63deaad8c93f070556be63d8ca9047a3292ad6c1d705aa09b2ad5c277194d062e13b818aab53085c0fa5083a1063222ad3c06100ba0a6aad2c2070416330aad1c369092956861fe8382ab3f14cc29a84b7074953262469598a0eb41d484252a7a54e32927fac5011fe94be610e92f924170f34905453da99214f2640cccb19be08f4640559d842e07caac4c5310a6601a60349588ab37174449e5599878a4ccaacbc50118a156562f18cdeab2719dc31752c18a6214dc12a821903ad33fe67f8d0899df32f49608ca8998f331c29d8ceeab2318c41e68faaa58f03bc963558f8a6214cc10b958d8c62562e1e6857eab13019c2bf542fa85e20528c5d18b183941be114906eab0f13e474f503f879240faac2ce231a7a08f47235583867256061488eeaaaff2d3c60c8aa5183a495c60a543fa87e0c729acc59526b155f61498e40aaf70ecc84855798b8a15d42a4557785160a4c43d490192021902abac4db0c5955ce16b8306a60716549815571aade0154024804300b6116421c556f8bc20f5c220556d80aa016c22c500b9fda))))) (q (q (q (ReplayFast.packedGroup 6 0xa8c3f7887f006e3e3a2a5c0370072152a3f7c8710fde2214428886d10e621bc42748858c1a182c46988c890e7232c436828d04521fbc2d785d3006600e443783391d9e4d147fe87c3088622ac906940090df54ac465486d91961fbc42888710ba621bc43488490c1a186c19a946a90a30174019803700c2172c11882a304d51fbe436833910e2232c3f789530562552417b88730c1a227c81d885090e7232c2e98bc72476213a3f7c873110a183c43888cb0b5e00dca588ffd294e1eec455889f1e664ebc7e588a70bf20dac87287ee90e721c446588bd10e62272436c8cb10da21c44378bb90f763ccc9d08868910b21c44658885111a21ce30694a690e3236c3dd8f3310e2228c43948dba446232a438c8cb11aa53ec01a8039259221c246ac5af2321228e32e88a29143111c794487190e2197445048cb90f6176c92388cb1efa00d401c92c911b62352459c6190a0e22ca7becf7d248e00d401b8039119623044498f5511da16d48e990e90c324b2446a51d390f60cfc45750e98c1e21ec2ed90e89efb474c02e80611182216415180371ef9474e923803724aa232c43d88c11eaa23b4158954905160ce48e95255a48e00dc465887b1182224c1148f550f920a2c9ba88eca48f491c457524983ce559a923c61b0c1a190c3dd8f33291221ea8fec2a920793cfe7df8f3f2961477e47688d31181474e17b9074a0770cd4149903b2741474681d8660a37b174c2f351a58202369a37bcf330ded468e2e98fe0a2bf00dc01c9122a0bf1f2482f8f4691b7450c46d4699807a1a628a1c3d120a542fe0df94dea0cb17e47df504b87ae105281ec52920953d761998f5c9c1340148314d359b4a34d40b38e089f4f16ec85f4f9f82fa05d46ea4f3b9ade05e46a94d0f8c0e125a682c6070929340670091431b91330e2849254996313e4650cda72866382a644ce7b248e369a63ec8cf285e5344478889b006a00dc0df8d92986f0c9c8404b25914e534445a4953864a42023c8c5290f221b9485449458c2240f2469c5c32899216e1b58f468deb16bc7fe46e386b2014c977873308e6477c1c8455d842e0f042ae857e8daf0eeca634573a3a2474c08144e7890218221dec24d220d029e28a9224809716dc4a2400d992615cc05386e31942038c36b8ca10ae600cc060809b06d214c429b86b11906254c06280791952468c1e38ca52b7a31f4006804919b60ef420e92a3034640e42738a1a801b026c6598359197a012c0188ca70356003439992728dc715cc37a86e319691bd62b980c7019a320c65486b111063402371d35319711b5e2b9801d23ca32e2053ccb5018e03346418ca9014e32b2358c0330a6e14d48af457398f615cc0648ca88ae715cc06091fc8ae71ac41e385730c651ac63588c7a8ae731ec2b986b1819632d22b9cc7b0192030c6418ca9084a10841e38c7d19f632f4659804319260f24060809b06d2180c2988533197613242528c3711a64a9c81c82191176053c81f43c7879641921e1c359072107a60f48124844b07ec106820f0412089466943838c4a32fa14dc3ad203508962d285310b2e14dc66195ad24f907f606892dc83e7011492441ed83f607cc66441c18b3a168c05f819f086d03760fc8224813732fc1e18cb11906026c1e390650c4e46f46588cbf0786320c0f6853101360f1c299857f195632a41058cb5019a32240a0802d0a6a14c498c8473078e0e0c02180390b46165c29b8217043a329c6528d05007e07f465b9299082601f401480dd020e1abc358901b03823e7c175959f192507f601f8ca9019a322401684cb076a553468781fc83db14d4298809b26d64c6204dd1bd197a15cc6528209005e010c01c85330a6e32d41db885b299232dc0f68ca92abe033404d86d726c2324c0738fdd00fa56bc92f8ca71e76469204dc88319421a7465c85310a6a123c95b838718f60f8403b809a83db216c29a8cb503da032c63d8531256e32e20f6c573194a31f465380d110b6532465b8cbd196a0edc104802f008600e429b853503da31ec03e802901ba039c649813f0dea0bac8fe8caa83db329c01f8cbd196a0edc6528209005e14c429a8fa70d1e1b8c14d8cab164a02446538cbd0412168c29885970826123c93192bd19f607b4649429b8122169410f928f19d6352c14d4fa7a99232dc0a2813f1956324c10f8fa7251e0dec95e528f8a6214d4592d36b070d216e65e8cb5076e32245928c7b0196216c9478141028632aca738cb6a51f15cc6528c7d194e00fc65e8209005e00e429885350d1a1a6c355928f19424c2ca6291d8a51f31f465380d1008614dc29a8085258e00a464980dd0dea0bb496e8cae90b732d45928c7b0196322465e83b70ae632940178043007216942cb85330a6e33bcad7826b10b64a3c9638c93027632e465692990c9a18cc19682bb060607f40fa8ca6a98b11cc1f08386a51f31ec84189369a03180c30280f926ae32b2592d28f25f515ce65e80430b46165c8de94c51956083ca6d8b25191222ec680802d0282104c067955f196e56641e28cb5195203346778cbd076e00e429984db09c6148c0388cb30422010467d8572aabf132c3194b25a98a2c92a6dd4c5253218caa62d27d05aa32b2950c2231f4d473616d92a09a1f14c429b82392ab256ba64ed0390c5d1d7609d91cc87871d7465883c31966) (ReplayFast.packedGroup 6 0x408c3308837068621e22a9c0550092011c02c876b111a20cc4108837105e117c81187cd1fda13a42c182a30522515c77a85531d79224e41a88d910ea2384463834308be1ebc3e68fed09d6055c3ff487f88ce21fa448c46709b6124a423c847111b010c022908b211922262ca859908752206193933a90ff012402284db098921ee2a3862521a121be7bf924b045921a60779227219d15ce1278263086906ae0d58572886b10d421685a890cf0cb418882e090c712d489b485f801e4c12273c14f09ce47e242cc6a90e5e02cc004839090a316b42d78bb486e30d641d38370909b00ac061867e9093119c83448418a164024a8a483b805a00ac68b4823829e12048fc481f810a1efa40ac46b02c9203e2d98229051a08fa3f1c32505b91f7e73983491cad1f6606280c91a2516e600786072ac652ac0144149829253a22a5c13f024d0f8e1938f6e82073bfc9e88d4e816f003c0389039044218ba031c00f01b23d2464e4061828612840c184d720b61ea202fc0c7016d017625b91e3004a0e9201bc167020500d617492b8806700c41f283af1161004e2ca85a104dd003e009854b07c6017c02e8035006e018403182b11ede552419282f7001e220443185bd051616e446288d311e6182c01986408b73152c01a80371ede0f8c007881500260c94431888128861bac3e18fa480231f0c322400f8a9600d401b8f6f064a003c008957710910046007854b006a00dc7b7832505220a2c42c400f80be48f42a5805d006a00dc7b7832500260184031800f0fb21f7c88287e2801f152c01a80371ede0c94ad38011001e059442640399ac209fc71240338f8e1a241aa40138b72207c461854b006a00dc7b7832510be203c04a887f0516004c0198d268027152cad385b900724494009481f8b72234c009c8fb0b7221fc148805d00c20a8c2dc88ef0b5a004c2b385b9116a21fc1f1890528ae1e9c344881f05ee189ca2594fd1081207e2a582b12a91004e2dc88b500c2004c0f8887f07c624149ff88f50ad2079c75f47238e4647d2400c28d26fd152e40f83e311fe16e44828881100247d43e1876b268616bca2788e70ace0f8c47f85b911020a4402e8061054600dc01c84470cee2314a98854b11e1207e41188010b7221fc91e881f107647d43e3868926d221a2411c823052220ee2dc88fb10462004abb885922be23b484287c70d1248f441d9369115d213e0c08dc2904720042dc805f00ba0184151882310fe213c18388b505f20cc41a28ed2909f208c2dc887f10820cdc007805d017e01841518801006a00dc6cb8e371ac23e1c70a8183057a370c3cb8e329047200441191f50f8e1a2402e8061054600d401b8d971c2a0af41aa48239002183c43d884f10460cdc91e883a909f200417c88ae90470d3483a87152a06477a400c80107c648f444d480187c6226c4008823001e017405f889310ce0a4403082a300be00446b08f87030604bc6e1480190ce208c19b805d11260a4403082a31c6d13be23084ee8b73017403082a3109e55dc2dc88011dc9213e4008033006e099c42c8801006600dc13388490b720a4477245b98cea16e2400c3270b72017c02e8011001e004c03080630cea213c05f88510a66177485c9033061a0c24183812f21b23e1431888010972139423e908c90a301842dc867529a2018c93f484f8b7219d4a68806100c60d14819927e909b00d40198df89003017403082a3103e20ec3f7c2911c8d1e46309917e8b731e442dc47e990de38622dcc3e30b72220443195a7051655123c8c05d006e0184342c2a31f1d16e61f188e7110200d401c8685119e047c96488df118a235c83187650dd616e444d936d10c6510c40a45b987c61a1446788df023e23144738039006a4b2446b90630eca1baca6888f111024e042dc4685986e0f8c2398c7d0b7343cc43142c9859242621f1c685186e017403082a30d0a00dc7c783e310a216e414885db109a4b4442743e38b7216cc42882290522017403082a30d0a176c31c8033006e00e43c88ea91dca350c76e8cd50fd206fc29d9399079e0f8c44485c72a8610523f4c6850b7253443f7889127062c923c8c8510b720a4402e806105461a14a68803500661fa43c8888d10011fa642885b90522017403082a30d0a00d401987e9111b22146db8d472b06059c1868e12910b193472047918b722144148805d00c20a8c3428037007241c40df886d2a6116e602e806105461a14a6888510bb618e40198037007223b461b8f8f1126216411485b920e206fcabb95311a7e3aac75487910c9a192c1f183cf082a2302438c5ad0672176c80f8fd51ff51a16342805d006e018444282a310e23ac2442c7ef11f60a4442846858fde23ec428829110e21fbc47d885100ba00d401b803900c20a8c19c8db7110a225c34282bd10be0d348af871911de1dac2d6953123792216019805d00c20a8c6a380351b6e21443f788fb2b0600dc7b7830d101e21de0b38e128d0b21c43f788fb10a2176c31c805d006600e40308239045216cc0df829f11de3bcc6a38cdd10ee234c3cf88c307c61a1243bc037007251342a685ab272521ce15e8d4890e3196433b485190a21fbc43f832721022146428887a90df193470f485190ce1fbc43f94d110ee017401b80610546214442481bf05263ac4754886d8c9a3ab2428c05d00c2)) (q (ReplayFast.packedGroup 6 0x478e12891df835e075235ec0e3076a1af28e9c143028a36628d3c5a30b3a10ea8c4c48509f1002e87d87bb001545fe310897c98771334a7d8507187542c632c915b216145d60368111092542c68588ab0a2d3267428689a8a2bf2c2c2868b14a2b7456c2818507154d456e55b8501155d40e608f9038a283186c30b8619172d44fe30d89269b3b059c6ce512981a201c2892c2e9263941c651d907114a630d42878c4ca23f4994887c51729dd442e1eb85df087544262ef8ac4a1d7177456250e9808e085c03850dfa2f6055ca028768a1b349b492150b99876545285ac1b103b542ce8ba8654a163143455450af8b32165402190ab80921102851d2c90dae2122840d0810a06141c5a8508196b614345a9507596da2d8c2808b5896e3184430a8b70a0e341c4a438a42a0e31444a4950698c2214fa615c33f048d29062e99142947728ec28585090a0a30aa51dca3b149214045204a3b8a0e140c51d505ba0b62b3c1a18a02a0b70cfc1a089eca07314c42a384f70a8e1704318847d091218249d181b10a9d2b162ba94d89587136c27b4ac19c96386c15e8d9c957301bc03584e495670ac419392369557160c2f884e894eb2ae45598593158a140c53a937915812a7e2859514951344340eb49e38566075a499c29106a5164e55c8a890cea164c5598ac314ea2a244998a9f247a278a54fc173066e14140ab8e011cda32bc72c8e6f09f20cb4332904108b62054275934d0ece16ac8874593951219a42c94a8994ea2a249698ab920722aca2c9cac104fa19d4561905b14ea2aac1488593153e46043e3868926120cbc1a845939582416c5558a7504fa19d4561917d09b619142c9832f2611409629390250c89416e5598a7520d22a2281cc33120b640e41a289e2a0b72b0414e9580a0732aac82d9038a0d32ae42808ac1053a0a441989462a0b7055c499503f8c1212441b4809aa073048c2308509030e1b347f684eaa06b19d42aa503185c601ac10d91f905bd409e0328306a03f1764a3e473d88be0f441b585412a1a407c3c0851f0e7a0fa280fc36b204e1502804c229245d3e467c881f0938f1d1c4e3469387a21a4a800d0332b1a18ba7ffc06d22513ff610e822305c1124ea5f84929e83175c2e98f409fd70b540ea4fe5845e4cda7eec2d724c93e560ce91509f27087c10d82669f1b0b7415981f09efb035c12892e726451af609f86bc9ee7032c9854f69866a3654a8f45878b12161ca4f4131a61251740984afb85260a2c57d4f5b8a2213aa7acc5310c113ce6779850321d5164e3e386890f861dac1489343287a0d321f3c22907a2510c2df86ed0b2507a67798503290502c62f785f907cd002e32286430b0217bc80b40079e722fb2002c1ff00161a9c0588005000e07a27a4c14f091a4c3a77bc21905b9163630d8ef30ece140c31c845f09d216242c6866329ea1f3277ac5751f893bce3e987958a06545433087950bb62bba35fc6d7259a0e2426046a58d7e1a92777cf6926013b7629094530bc93b4e2d78291201e1912767c33306a13af614693ca9b63044401181d49b5f170c2d48fd1046e50240144d19805600bc018802d1b6234642038dae858f183c1634eb78b5e4644a7d4eb18b0613a20f9c02b00620f442d890df03e515162a28e2283e7117ca0941d38b8a08c419293e103a6428c9ea40118dd60042007c00f03e53ab6007903e9d57003cadd4e13801e4c7a6a6c00f26813526007913e9a87003c7ad4d3f801e4b7a68bc00f268d344e007934a99ef003c81c4c9d801e462263ec00f1e9130de007922a978f003c8854bb9801e4422593c00f24591d0e0078742964b003c5934953801e45a2482c00f234d23fe007915a91f7003c85848f5801e42ca3e5c00f0f9523ce00790b491e3003c85748ef801e3f92476c00f2069239e0078ffe91c3003c7f548df801e400246ec00f1fb9236e0078f9291af003c7c648d3801e3d62014c00f005101c60078070919f176c45a48cd9a8a3bdc1f28eee8dc70e9c37148cb9a9a08f475b48c98c0652f404d43e787ce13aa3d5c5290c260aa43d548c58c0652a2461c00f079240c2460cd7303023762092c13d02491a4e19a8692913f175444f4061876a01823dcc63b0f7122fe0a791f8917b00bcaa048b58c324d9a44bc60b112d224e2d68892911b223404d48af879633da23dc61108f50bce2db82f29157183488f43c3874e0f0a3f1c2b10fc501761df805c914f11b4a5548a388da558244fc5b3249d227631b93348dab081436a489ba69a3dca44bc63722811eb631d87ac9127174480f488d81f64a2243cd3331f291dfe309877e90eb185485540998b664942019d4151c81002601892ee80070b6ca76400187ca000c34e80990002002401944838a8a0d84241931890af060c09d80df094a216495640618a3e0182423ce731d4606146b9483586524cea404c00f06fe11ac8008feb014610523d8c5c71f2d1ebe30a88088aa719dc75143a18086012421c851d0aa60e84446882d107e111c74643a18aa6211c41a88bf11c6010c024843909fe003c46c8017002a006443a87af11c2177c1d047af868616c42e983d10c7214ac3d787d10f621df44728229224e215a2a9c87f0092010c1eb843b0bbe173c423843909fe224c2a988dd107e21f490f88cd06861ebc3e68fed22f620322a9c5530fa2) (q (ReplayFast.packedGroup 6 0x3b12a67c07f1029531e72094c71d3953267208d3b298f178c74654c5943a15a450d4f8d84263e3298fcd59287d0fd646480d5049a097c9738d23258a16a43c383f51a1e4c7c24b426f8b2e16941374ec59d8a42eaa5fc531091a013c2a754bd849a097c2d4544d9d3a513472d54ab8b2e1694136404f829e3ec402784e6a93f0d140b2549ba65602a2a49ce350bc6396a89dc5992275523e2ca949aa867237ca194d3b9b5634ec0b38e0ea907520c6d14203840234041018d1f1c8239b4847942f04f627ba895c24f2255521e8f58416a907381c0b38d32a8fb052c90a546b829e42eaa31c25308124c72a29c5cb08254bce06d92f2a89b178c7204e699e7639a2a25ce43069239baa1ec1af03b550ceaaa80289d533aa476882bd1b654e66571844715d54dd6149829114cd4aee95d8de0a6cf51848128aca8dc3166437043678052237c1b35337a8a617a2991d3751b354a9e19b8e369c9b39346d14105828204128f6c69d26492a662d785b31531393672682bd1c390efe1df93269e07095414e4d1d805a00c40158d1c9d234c5402891ec840704241014e7d86d2026c12a821921ce47aa6abc0411aad39569cc8d8f027a36626f4c1fb03ee0802688c3a52a111c4603a87108213344406680c91a6501366f4804d0bc604247264e21818e369c9538e911c9a083c99b404d9c4239547228dab057a0132000c4731f3639f478185e31cee34cc6e780c900014b1e18b86089e073eb468892c71c6539f67cd8e451cfa34ec6eb932300013b2e1e4904a9d8756f4ad78a749be3021421e4de99f5a1b6471e93671a4d37766b88dd7030239c2176c2ed1e0637c41758eca85db0bb46f482e71bb90bb617482ed1d8550be17482ed1c4d4d8628d92129ad74d846b554158b3654caa09c0f911b94d3e14989e0a683370c2f18dd69e7739042f18e9c8a7714ec36c4d55807a3552759c2912a8d14ee7cd8fad0a764cda6edc5e1087a10e41ee83a49b8300f46ed4dbda64e10e2680cd011e76356c0c08dbc8db31b646d14d7b85ce37021d4ceb31af5080e1d48202a63b0da404d826104ca094c2a492f10b513a06184860887530ea47408dcf1b464c7474851c9840a082c70b43a98bc60ea2759c0cd26811a669ff90b680eb0834102820b1de23aca000cfad08e61a64000813d1b32122c728400188e61a6401e80011dda4b5406980751aa2122c6b64eed9b46122c746407580ea00ac34891c90d3a0a3404b4eaf9d5e3bb2963cd271c72370c7cd934f1c793a1e06084591a211c46778871087534b1c1d48e86a6cf110c0659366a4d342d40ed91ed8a6e1822778c1fb24d20802757c3af076e3bc2388c207041e3aba36ccd970bc636aa29dc443258e178c9b341c59c66178c72a41099c7a3eb46e78da31d22387415e81090d5e0a5c14986d9038a47b2017c02f0a760ecc3885405875a4ada8e4c84d2092472299bcf9b266d486636b835d2431376e020803f1bb5355601f803b1aa94f2e1048e16a75f081c1078e20a57f4afc10c948f2629150e01e85429a47011c10980709207240c69153759c920af470c52a78886031c6e98e9d26ea3942690d30123663482460c8c11ce5354e95384c48a8700ec6a942039b2e3894722820326cd096612c8542a733050409d8dc4a69f04f40005129808644a277cc04700e13bb677c83b31dd9124e24b8493269e01c29c9d45d0ced4dfe337851ca6eb0edc10786989a8f36048e78d469a23349c0658e3c818735840618d26818f4dd406580c71a214dd669980c31ad54dae7088d7302ea37629b3ce3d1c8a370c1db8698a6c3373c0c18e8ea36b4b54709956ea363010c06780709af746d48d88d7a8bdb35846e181831c8517ae2f685810bd54d2e149829114e11a7e03b869ea097412c22c4a6b852229aa9a3c5dd269a34fa9a0c0c51ad54cde34c8dcea66b01241dd8070a64703347484d578076355a026cd3b0192013211ec0c501923442026ce211bae34ec102823d009a1a6298fc1b911bd4c761d686988b270a4c2c94d158076345435390490d2221340188d1c9a2b46cc9808d149ba3050c09d8dd090970a4c148884aa63314dc2cb860526be0b8214dc041053507162b681c4a61f01640eb5305919218cc271889125fd4bbe0c78f76a5bf49ec94383c909294b1e6d586991bad42062838501136541d68409074a56f00f401686990cfe11cc35984e509361ea2350c7a90f0a1a82458c0311161415e1d79056a55b165c2d184109d8b0b442734ebf819619fc82493009d7306648a8420184023ae410681ff1d893ae61008eb904063b5a100c201041e082c75f5261a4c223127ffc3ff1ffd4a9e0c884c0a533117c79c528f975a0cfc58f52898bbe50ac3a14f9f8f9a055c7f68f5a9a5734ac6cd4f3b9a0205ec0bb8d52800b09dc0024f1f9e3e3e7c79d4f1f9ab636f40c18e0c8d071a0c04b43e59e52353c1f28f1e9dcb0ebc00048cb91963b9243bc8771a8d49fe2b3918ea4e7140c4cd52558cea4db22c3c58728f549461ba8028a49f18644b7524b88c21eb2923c2cd1bbd490e1498a6ca477140ca8f861b0f561f3291bc5b10ed61cec1f494cf0bc90a3e30a828ea45f23847e8522d88c2143c275522b8a6217142d44ead8486473c14247518ea21972392c0e922a91c7e0218eac87270d6438f872506de0e4a913c1b70c11) (ReplayFast.packedGroup 6 0x82476b40df80022ae433a86290c4a3d241e280df038a48148f09263004e157c0fa84f90472369c70f8d371ca2382c71681ab82ce06aa0e2c3d72255037e1e28389070248141af912a80030714656800101be19d427d83f70b9607b43338f9883db07b492e424980ce3a420f6c1c50cea037c00086690cca13ec2e583f71f32181488c41c58002122c06f847d25be1894129825b038a07b43338cef241107b600080df08fa122c96f862524ba094c12d866519de48249c6410783da092408381670d3e4762083cdfb1c0637f40838e048493365c6d08d99020e367a0f6cd2f1a6234a469381078416002206fc00101be19d42ee84fb0a663fda06fc1070002037c2458629056a093417288bb03da497433383d70491093615a80010912189406f847d25864afc00993f904990ad606f94ab2276523c126cfd103d9092e65e8908820f1894083866501be0004244847d091607b4314824b05ca0b7c45d824903920ad496288e084974b0c95f93f91fa107b600081c58cea13ea083c67501be52ac89d86651fa213ec00040df8002122c23e84730496037c12a86250c5213849c683e124ba3a041a28309013607b489b90b707f9037e192824d049600042e583e1091211f424584730472189431484e124ce08c41358e911de2071c3de925d1d020c341a283090b46026c1319137216e003472a80f906ce00240398c91192e1a0c63f40359caa1b647cd803505da38f470e8e4d0daa38aa01ace55038a4d0401e80df20361abc35c8107006a2b02125c4e10cca00043268489091611cc28d84fb07c20f5c2e58411083a115c23f825504964b1467b86250b52138c04d8d23199244dc1fe447f864a000432684fb091219a4332848b07ae172c208841d07c211cc314824f03f63fdc302809b287e4b941fece55074b0034134c0091965098e8418c7a849f1f2c7e8424da71a00020e1c1c309cd084e29a85a31a21070e168946a835b088489440018002070c2f084e109c606b41098cb91fed084e2f0927925f6080c21e8ec5009e16642d383df0f0d06b60e185e109c6189400088c9035a028c1eb85cb014a16a4129824d045e084c23f88df2656016402191b48427125c1fe944c835b070c2f084e10c4a000493c92fb087a0f7c05480d5289a000427092790bc2070c97d843d07be02a406a86251bb6154433988c928fa19d4314826128c609a41868d0f05c2068c7208e9d0bc635ac9f3829115b627ec4f889f71fea27d2000c001091a10a40e184e10c52053c0d68203009e51ac7628f8d04cd080e29a85330b460e9410141ad829e18940d68ec51cbd06b629a85a3264e080a000c8c90bc23fdc271862909c218940e185e1000206b41278ccd04c61b5c68782df216e4bac1098fb522524fea131d50908724fe410c9128849f099c89d82030dae343c16f90b71f6a4baa101c5e11a2d06b627184e10c4a1714933920526ee07441bc81ad199a44a47c88dbc835b178489d8fba800318a427188c903861784339921509c21894239923d04d20004666825504ba092c8d6830d0b52031c9788e211e3e34ec12793af279500060e184e11192189433a85e10ce609a491e84e3242a0cbc31484730406012436b8d0f092e42dc23592eb035a1b84170830d04c610840004263887a4b5406082630f7f091c78f891f12161b7c48642639c8234ec03a8f1f049f347472a8543211e347c73d83b31a2a406c34880df0d5e1a9c0839301120506b6131824f035a1d0a101c1c309c2232431285e10ce6138c90a862904061efc3708d17a43a54223dfc8c904d21784131824f22560c3420d92f1000353240004269a4ce11fc74042038c4a157c0e1923d0c52138c46485e10ce6485472a867509c211cc21c84410f7e4b54370805501820c3410192f1092e237c0e481ad1de2370413482471e3e32f648f891b121624642b4872284d3347474d908f1a3e3e7478f8d152036215c3578e0523b234c2101c8c924ce072ca1982b923d507ae6e98e6d02ee382a0e1c6690bc211cc31284e109c619d40f5820301460f5c2e580a51a2e12349958d5f04d24d941268d2323fe026c65e8ca50386329a134ce17046209a270bccad009d357e2718ec50c0a0c9498f4d1791923fda101c1eb09c618a427086250cd2178493c92b325f6080c1fa90bb09ce345ca5e8e6887eb4a4c8d342038a3619a42f082031abe4d941fa4d5fa4f2531a101d31d04a6343c24b94cf064507ae101848d03d610a61eb938a83d710a410181eb09c613846668d5f04de42ec15884e69abf013c10c92932252469a214c20309c65342101c5e10cd2146c27086290cea080c0f58e5f1192095412e824b0b520f7c1eb92f11a1e125c1708815287d07ae72f867509c619a42f0842911923fdc0f544299d8a165c30285a529b24c7a0f5c6290c4a146c33485e111924c1421492d50832107403380c10abe07dc8958e55047239b474e8e4105220d2470b81eb1c4d15ce13a827b1abd10a6314866929bd080e31486250cd2178429885c50a92080c12b8f7d1cd1080e31285c50a9214c493391eb297e138c28d92ff22ae18a433484731cfa17142a481d1039614c42f08203083248ac1278e5e8407397c28d85e1049e15cc2d4831103e210a41014e7d9cfa397a995c0a3014a4caaa6fc6251cd1536e170943ea9b30b6c13554d19972)))) (q (q (ReplayFast.packedGroup 6 0x41e01a81070902053c67785e101d23564845937b1fce059415888e7010a3e14a82843a820f00d4246848b0002080468b8417090213840838203056251aa100c001006a03763348675090250ec2d2804da08251aa01accef0bc200d402680dd079208041098f4308b24b6433983d70bc20c5c18c90cf1f2e42dc22042138402122423e80dd079249ec02680350bc2000431286290ce60c3418b8a1f053a18247ac92691d8508062f08035009a50c433940dd81ba3d0c6778035009a178433985e1219e10f42d183df0d3d0376677804d006a1784270867301ba11f418b81078c123e1410940dd8bc22324138937b211605944738df0809b013433a84f9009a03741e48f43006a33bc22c81070bc219cc05f921300420074043887908e2278c7408e5e820f00d42f0804d0cea037433983c909ca052c0008f4308b233bc31486252ade336c100832f077e34ac50f87be81bb00d42f08cef009a19d43128f4301ba34440368ab90bc213d41eb9095086e02fc010801f05d9037602680011e862ae41528c96809b19d4000829d0c4a037401a847d09f60f8424485e10ce6138c270862919de11cc00081351caa013493d83ff08ae041c38f8421017e02240fd80870c0a0e941968320820f0f5c2f0956f0092336c47983150b51013668b8473115a4ab430490411d0242d4695804c81bb000406e92d70c5233bc31293051caa23242f084e108e6325c069842108b202241f083fb1c820a5c14981068403441c8ff40dd9192178401a867309c218a43128cef00020374100956f00920efc5dc84970c12148c1fd83151f2d0efe196830919f508062218a990bc219cc982832f1e3e1c744fb89f313fe27d488a89f081bb18943148cef260a00d40008d171e3e425456d891f122e24544899115121d00d606e80011e862ae41528cef0cea18a431280df006a17847f3937b09f208041e484591cbe219c18981d710f2459a100d37b1fce33fc13894b311ce10ec0f883be81bb19d4677803518e6080420e83c921164dec23984ff00021894314855f1caa138c216847d091213ec8b383e108ae01c40fd83a524d20a7406e43a5a0820e9404d442d8bc223241388165269a0a742d5844326ce3902100c675006a0004216829d04011abe7368dd3030235b229dc5431d3a39446e98d6d1a6e083c174933f109910b6a59842d25ae09c42cb809b11920da4108c41109f5080627184e1006a33bc314862521164dec7f384ff0bc200041fa827102ca239c03f934d0876036c2d58e13264e08444338e351cc62b2ca3085e3204906de71b81771bf500d63348cef000200d433a8f4309f22ae431482a5036e10949718d01040255f448342019c8239b410091072875080672a8e510fb2347c84791251c1506de01a80c180023d0c55c82a50cea18a431284f90cd239a201accef000200d4221841d084a0f2436a927b091219a427f84cb0c4a18a433a86af0abe13ec69591670182340465686da8183247c48b891b123216bc2e885691db902061eb875e806b33bc00086690c5219d431286af08e61784694847d091213ec45680350db64ab490983f4806b00d414e8d01242634ac084853a806b0a7468e8d2b195a48243048081036e3dec03380c103e2075c10091af006934a633486290cea1894357829d28993476483890d05264aea68bd2d70bc210f484a83df015534561e484e49a231394a2383d709e924d62b4893499f70b84a6990b699df19d41a29392992f1894a63441387ae171c2094683827a1a0a1edc41700420f6c8904c91804e11c263fc3db011d2e5e15894e295b73cec7038d3302ce3bb2206c5970b461032560c66913f7392472c83491c69278e2cb85a308291b8637082de9207524c73147cb91c249441b347119192521a370c9e305c91b6614882468d5f1abc2d2943a8dab000431286290cea19a44648e5f0d5f0cb41589557287641048f594db0b362f1c7b5930e8d3f09c4a4f44a58c0a180ca0942b5856a48aa06fc05b00ae1392000c0df00021292341c2eb0009129633a83fd89f2397a06fc00101be0ff494a95990b463d0c55c8683029e044c99084a48d07037c2ce86830ce60004299862507fa14d4a8285a30c06181434f83c909ca11040a586b1061a03e234fc25b252a13e467f46838002037c1fe92952b32168c3348f430c521a7c341814f0226129600e84a48d3f4b542008cb88d07098494a85a30c0a536c03f84a589f2526a23fc533197632ac6598c93194e33ec25282eb172d0ff606f8001252a56642d1859707fa10a627e8cb887fb13e420a4389829e47721b2c03d1aad0ad61e293c4849b4dec19281d883eb010401e8dcc81bf000406f81f504a6099412685e105690d7e1e2836123c10ad61868672849b09c433285a906220d920fac2b50002037c7a186750c4a09342e585e124ba0f5c96e912b2ade481493181f4849b00047a192d504990ad63328ff705690bb60f89326856b00047a186290cea189496a8ab9054619a415a40df8bc200047a180df04a609942d482ed25ce189412d835f07ee531a1afc0011e8602a2176c3f325a9037e2f080de856b13f473440df800219d47a180df056a4b5427c8428856b000406f8675056a13e420b42b5800209363128ab90cea3d0c15184fd298d07d627c81ed9d96105a0e2c25d20f901d638880751d4e) (ReplayFast.packedGroup 6 0x120418b8f58838309bc27081510902123408391c7029e000431792e9059609cc20682cd0db6333c7c290b7038248041f28ccb11f22fa20e0c1c119ad10360a88951020d09ce16c894084df05440a78107000209bc315840d0cd6103c24b85970b4a5624643827325f209aa24bc001020e05442068481258d103e335810702a203a429885c511351036137862b09c240cc33785950b4252fc8008fab253d09be31792e9081a4ac4137440d9f2612040a78609059a0c1a101d1df0b510546000815104063d0c2f092d5020e19bc186903507f9080e0008107293a0c5c1868e5f08fa32fc30441c19996164a0a8c51b0406041c0a883cd0382139493883c584e245520e0c51b0406054408381c100fe45547bd958904e1070608382030a360004a4e830d081a01fc8aa847d078a09c4052929303820fd2206c107119209c4101851b22a9080e28d8001293a054408383cd040613949388271062e44e4304420381ba041c10183170069080e06e810700020c34101865508fa0f12101c30d09f6397a002ce471ae6080c6ec80051c610e7e0b18201856e00a20a8c39f1e862ae410083d7081a00042f0862f02a2384c9b0843a881b041c0008201293a0e7c186903509f23d0c55c83d70002514c15280c08403084c1cf8f43157203743358201020e000420684f50ca618bc2cc81511c26433c21d440d8546125a1cfc001211203741008107073e11f496383f503fa33ca1e2c4fb062e42f21cfc66b119209c49bd8497113652cc18b8fb30d322222109c0dd061a041a100c201020e065c109807f00020f147a1839f21e63dea1e2c66f0b3a168484488ad09c60f1431787d915b611f48208609060e0c4497680670f690e7e55c8fc3073d0f161e2866f0b3a168445684e323d618bc3ec831125da1ed47d78067060d084e10081070002065c3379043241a0f1424484e502a218ba100c001020e065c337859504022ae47a182a304250b3e27a8e9e842713dc328839e8403041c00081970cde16742ca820108fa182427d83110ca5080e72b8dd905d638c2083c20309fe00041678213020d0f6e05184a504a5084e20086d4836706cc0f84107820e0b3c1e484e5088a041c167842525c6000410184ff1cca037c1e484e5029e092c000949d15720f8410983db211a0c9c27c43dba9fa0f6ca7e8f8719423acc9b684f884270f5c2f090ed04250f6e48482911a8d094e2e582530b510b3e0838f43157200041518c730002041c55c8f4305460b3c10183db081a40d42e3865107ee178497391b90b51103608384ff0002527427c953887b700040838ab91e860a8c167851b04060f6c2e3862f0bc20f5c0448411230e10ea1edc10715723d0c151851b04063d0c000839f09f217841eb83cd081e0f6ca33439f89f2125a127c7df1c8d092e302860311e5084e127832c820f080c1eb85e10002041c2458213083a109422b824b08060e7c0868d0d297e123427184e10db610343178059008e482a206d1ff25ce441c1178366873f122c271839f21751026ad58c82873f0004686424b8916123427184e103da278c2cd85c321761b6c7d884e718fe18bc159836721d2016490542138916123427184e107ae178420b840d2656020496b90bb0db63ec4273843b0c5e0acc2a6839e820f080c28d8001020e10742128213226e33ec22b83d70bc20ac427184e1081231fc125862f060601c4391936b0fb91c8e13185a907fe3282125d0e91ffa092c2b28fa10b51084e28d8203020e109420e821301b9092e94184a48427138c22b8001226e33ec391862b060e22b42af8059023e17841eb88d71a56092c9c28bb9042623ca67dc45707ae1784200840311924b9c7cc8f7a8e471784000862f0ace047c1eb913711ae34ac89b8001023e1c8c9c28213064210262cd85a523d6182423e81ec8427178430282b9062a3fdc2048c7f0426212c3e548d7865a172c7cc932f094a016494190988a9b019c2bc854d1ef50e7e46b857f01420e7c69f47239216247c391890899df3acc7234c738c5603023afc5cb28a612242084107820e1d7a204c5e11fee0a72083c0dd0406146c2f08001023e0c2401a8c73006a000489b81070c561dec0604107806a138c270811f0c5e0b847fe840926ca46c49b581071d6611f477f4c7387ae178419685cb1f324d841fa4adba79e19ba4f8c5cb04d9167e2ca859e8813098412982e10c0a48242048d0e909b35c470781751bad1f6606a8fc300b202da3dfc60511920b74088420384061d7e0008e6485970b2c7ac4711a3320a7236dd0bb059a139a2a6c0212a090b2e933854d0596086c87346d5aa7252720bbce111bb205dc73945ab81520994973452385ae18ba24bcf291dfe178c796442d829e343476243bf84b64f421d2cffd24150bb627f953885931824164862e859f14cc298958b19e5080e101800109ee3a7a14bc21d21cd084e6fd8d6102ea370a101c001197e0004a4e820108fa3a02100c0011d3d041e19694d720820ac42998cf31ffa15fa06ec001293903067c58e46806b1c4423e8489255a1822012c2cf21cd000601a814f0002345406085e1000200d40a78113004a03b40758f852a0a10dc2d188be81830304000c035029e122c24080011ab232e48204001806a041c2458cef091a000406e8e5f079217840e185a319b6080c4f192130881)) (q (ReplayFast.packedGroup 6 0x5612029d2d500ce0b22020c0410d1a014c390873306b10dbe02086e286b30d641b78394827706bc47e852309ba126c35480c11bb249ec56183f9192e20ec01e8d3d1b5a3a947238e7f02761ea410680c92af5325e639818307fe0c4c20d46a9835e23f429184df09b6137424d80c11bb21aa415a842526d51aa6060927b192e349c6fd8d970f521ad435c869b0d521cbc65e80c31d0e0fe42108e39078638ea65ed30b07c24b5406992e11ac1325e7088d3d019241fc41d8d3d1b5a3a943d4813b041a1ad435c92b705361a6c1d98e89261653ac73f45238a4649b2639c4ad22012c9e3d490452615291e1eb95089213417421c4901948e299247ec1af11e7193481b4253914e094a46bc5c327e9229e45389bd0a2226a2453c5050a1626ca420c33b108121a60658ee4856744c4159439f82c20e7a427c5b31d791e4e19c92308ebb04ec90743f587ea2b6a1ecc3d9292d14ee10d8fea896b063443441d18afa07421eec3dd114d125e2ea940080c70f2403140e1805a0382201c60f12010fce198879287b71acc3d44253922a24842818916849b38dc4278d60835f325c26d81af09be32e48fc41af9d3e18940d794c684972c9c00c93a2835f3a7c65c84dd035e49e41f9840301ae084c211824b0bc219da125c6751c823a6c194889a84274b9c12941af89b6189426e81af0426092c1ed85970a621814acc82e12096019c126931887b7092c0d78271042618941d692f502ca41041868085092d092e26d84dd07b6165c30286032b32412c02a80d3049612d447943db9942084c15d81af09b6132c24d83270cee14541d682cb1222245448f845f0b5e1d7463943ad89be53a2109c4dd04260f6c22c80d319720eb224bc4af1caa4f9429d43db8426136c0d7890904e223f426d890904260eb631280c3061a440425884ad095e00cc1d64213835e137c26d862509ba32841ed8677065a08c424b845901a64a5c2f0918f0a2a084c1238cfb1979125e11884db1212172c20d84db0cee24241f084df09361454650824729d23c7c14888d687b7136c0d7864b07b6034c21392d5121202221edc6750c9606bc650844309be344424b8cff19e6092e2d1859d07b6092a67fc4ad096a106421188f3049633fa688c6750c9606bc26f84db088624246888cf399e63454a748d009a2b245448b89210a061b82679c4df09960cbc67d8915122e24842818cf29a230f5c687c4231f5233fe18785a899f753a478f4cf3922e42e44904cd79d121cb473f41af835e325e3148e9e8d63047c97d41af835e3a7a216c0410076362a0d7d23d035d0f6e25b8440835f19dc64b84db085a4a1c1e4927907e6229c28b864b035e0f6c02284b1096e04b466b81a700fa1ac401492270835335e0cc83090882167430443db885a035c2528517035e0f6c0d144a5829e46541958ff087b70f24213804324f20fcc1ed92d6885b129421684a50c4a335c67f81c299af12940d78cd725aa015406985170346039c47881c299af136c2528909038531ce322860d29312426acc89e291bb145c21c84b7034512962528e9e8b274f34931846d0991129628b81af094a0694312812d0962164c02180bd272623743258609061e106c73444a58a2e12946398676894b164c0cc81af02e602f402184a50c96137431284df190e0c2c215810919421b644844c878616106a2c9c1af194205cc0d385170346164c258812d11e23a0263fc61b12a931ce33382a0834f068425a81a69283353c6dd8d8d128237da611cd6d1b4e374c69b89419dde1ea20d7c1af1d3d0d7e7758de705d23b620f6c18f049d06be26d8941032651744a086770c4a192c26e818d032a06bc0c98e68835f021402180d308b21f7c21081ed09924ccc1af88fb035e106a5f4c43920e62b6e2d1859d087901d6778807492830c344a0475d8eba374a4a0c517276a06a4258893586223aac30449099caa3eb47228dc31b2e501471d48d79a8a37946bf8db5264a41143d4489ba8c22b34281934a90af391c6b980c500090eb66f58d831b723c2c7838f09075a215a29dce9d018639b474283ad0a751f7e194933084a7094c7bd47d9957e0a3459147bfa162456c55f47b5a39238541038e328e4709847c1806703ad1b86a258e528db7308c8db959718bd1b567e58fd523791a6629a85330b461674a83466b97ce2f6c2868bd28b9b3a8472185e31d1d167e148829314dd164e02281a30fb915362a689bd2102269a2a6d169210249ca159cfa303f20acc16e449780aa4b541d042cd84320b320e8c1d12409103e91085e8881b16b42d98a7487cb24d453a42cd8dc20772165ce0b1ba605e474d42b59c2237640bc8ea284e7034c867426f95720a8a11ec1cb0a9d060e6ec8ea3030635ca109c2b524cd07062f687dc82a316bc2d88988818708f406140dda42a068a000c00101ba09f2083c54f0afd0376000810702a203a406e807f29fa059206ec0dd020e05448e3814f03823d2427283c9082d0706000810702a203748e3848d0902278c2cf8609062e19ba06ec10702a203a40a780dd0222486c9cd86db009e1f8a06ec151020e053c8ee826f0002041c0a8821304e6173406e866b01d20704299889a8427471c32886550b2e070a0e0c151020e03740e0827309c215fc10e866b0c5609bc8e380e9029e173410987bf113509ce08380dd02a2) (q (ReplayFast.packedGroup 6 0x136c6068c490c76117c63382a1149e2c7c19b84f9137250d49dd42a18c1a14641a282a1163e15ac2e78bad18c20cc430f81e70c8614ac38287c316d23ee419291531575164e0f6950b03da136c00284cb0b26306c601923d146e1414929876f0d3b3fb4340857c8b2707b400284cb0d3a189491e86a926123a0422d85930d5a418481489cc8d5b40a453046a9a612463c1978e81023a116c3568c57148a2c5c6298637220a079c295861f156a1c1435446ad8c7614145308a5b13fa4604295861f0bb2079c3e187051f7228348a9832513cd1aa61928b5e8d3b4b4c0f6459398ae3e048c0458d8d0245122bec6451556190a2adc3350cba3fec58e454f83520c340d144dd8c72185c869902288f30c0c03841ed89b6001426581ed0cee18a432688bf064e11e48c58b77177e0be46dc43c58a060f120f6c4dd03da136c00284cb064e11e623c8545a99a2d345c6852385f23da223cc523137231245b48bad08be185408084788a47148c2a28b5f174644d417c83350df1151628185250eda1a1c7998ef32a3e0ce45774523935e259426fc3ad12f113760028c59000a136c60e89cf03da132c22f832723162ddc5df861508f311e489a44b7971a10a6345951e878b14943438ef2875b0cd42c643958f9a1e521acc10121bd04261b4905e81a3421c5c740638a062912002c0d1252a034426d80050852026c1b485a30b2e53ca002c0632a16001406c83c901a2180c03185152ac633dc04d8369258218142cb84db09be13e4825825b1fe20b841964063800a03449609295078e026c1b4867719960f1c29885330212018c02488f911d5034606881f5000906aea6a865081a3136c06893090591034606881ab000a561c33b866706b219dc3348439095e3a021c9c39d00510d6696d91ac81a306ac002851706b224249c980d086df0f5c3af4359800a0d6406881b5a47a19da068c0d1008606d21acc1ab061a2372164c4f9049f19dc74f41b589ba137c05b41af8b5e3f6491141ab800a0f2490083d70356171c6878005079248041eb81b50356171c22280d9035e31f446182191f8a018c32684db0b2622dc20a41af80b20a8a0d5c1b5000a110c0d793090cee0b2412784ff084a23040d5424f859200140d793090cee06d412783c9261219dc460920107ae0d64221836e83570a2426581ab14ca2944a9290b880c7137c031436f834e19dc144827512023a8a1acc3a30bbe1102164c005035e4c2433b81b50a2e06a4127c445049d06be00283c924020f5c0f68677035e0a7213ac5af1fae488a127c0d90792010c05b41b5800a06d40fac329053906d60da93090cee07b681b8e9e836b12c474041afa5a6199c0e241ab8b5e19143e187c50ed61a1c2f485210ba6294a0d3c5d30ba2297a09dc17d1acd00160d788f300090426667862e800b32fc00240b99b1209d413d8d76813b21dc6db40418746442a002c0410c561894002809d03da001404e80410c56189405c809d000a12c474081a681ff034c96a40b98332093a04ec09d18e6027400280b9013a0014020862b0c4a064c12740b9861a06a204ec4db035e13dc02083cd035e03fc93d84db117e00143158625093613e404e84b31f5202e468c84071caa05cc7498e471bb207d473a87b5019a424401b40ff835e136c27b81af09b6010445f800502e6189424d84f90c9e03fc084842501860f841644109834a321c0d140ff87c205cc08440b9843a0984012409d83460ca496b40378f52049c0718d90800b001426d809c800b0104315862509be136c1e681af006e02e41ff88bf000a15fc38f813b18e64ee49a6855b23f603fa09dc3ad008202e426f80050e3e18949b580b900820f3426f8005035e49ec38f80c309b622fc1ac400589b6010445f862b0c4a001463993b9010a47ec10b80ff9caa060c42b4005835e02e40208625042e019c26d88bf079a49ec31583ad01fe030c72a936b000902e602084df079a04ec05c84df29d200dc02083cd027615fc31281ab056a12cc0da8fa8835700dc02083cd027615fc26f81ab23620e34259910a8357010426d88bf07c20426312849b02120b2209dc3ad0082189409d83c524264dac09d84db008222fc3158e55042e189490983a9000904ee020862506de04ec26d8041117e0e4c10b821d0c5618946d68e571a7a38447188e232b0a06aa1b7c10909b6010445f862b1caa085c312800509b622fc1b78393810a4ee21b7c10900820d661f0862509360b220dac5df03690b266d68d3d1c222c9c6ec40b9a77201fc05c4037875a010401b857d079a137c2e181af080e153c13095b301424ee48d8862526d601043128cee806f0eb401b40b9a77202149794037808215f4315862509be136c1e680370e3e115c8749321017204ee0c184ad22024daa05cce5510ad00de02086250afa0f8431584db017222fc01b40b989be0f346398d4d04e2036c05c8164806f395441d8e931c8e36b472b8d3d1c2237647b9820b007a1a7482b86ad1cfe00dc2a240ff884e0ffc044409d89ee06ba029c7a910b21ae2020c8fd09be13740d7849b027612c425b80c100a6148c060927b07c20fe404e80c31f3a20ec69e8dad1d4a391c7448e7f1ae608340208cd7072603fc8f6409d81821c7c0fd8f9d107634f46d68ea51c8e3a2473f8cd701920e4c1b7869d028203fc72b809d0436) (ReplayFast.packedGroup 6 0x4ce44a88c2283eb13cc5e983d1172613b45b993a0816f2c2c1488339016e515477541a5810603742e98155034a528c0fa426fa7062e7a0fac197053a2c5419483391cb106962e981552946065c58a8291067202dc7758edb09e64e3206ec15501ba30c46348c490f461d9c3e987c518ce31a46188619010613fc32d85810c890376041815509fe069404184ff02aa03720d2cc3518d6313423084eb0ece1f1491140dd8ba603746108c330b5e191a06ec6190ba6528c32d88d5189502de14883391dd1020e91e8083016e26742a689a901ba132c4de8619051226e42e990770fa21f3c7dc874f203204640d281a3065e02bc4a485f50b22414a06ecd31016f02dc7a1826f010502de05b8083059a03741728f75053a4a5412d81f485cb138466d829d23e20efc0fac1c31941037616684e3016e020c24580dd03ea34aa166c2cd148202da166c083059a02dc893829c859b02dc04182cd0e22020c0fa80b6859b13cc335848908fa471c1b784e109c618a4312864d0c92434473185ab0f7e0b3404a82e510e641d22d5cbf50db615a466d860902aa21dc2d58d2325d6347462394a5185d16ae033823105623a449ea40dd89e64bec94a80dc86df4d5c06a8f7523ad02de33b9587010619dc25484e309c2154c5fa85ab20a202dc74f82890b8a09d4221836e816f174c47480b68b8b138427184010d5202da2d5c0d901aa3a7c27d836f86de0a72252ce011b3a34b2083c7970345020e35880830996041c4de899d132226e42a689a90ba61864a3b8fe90cb626ec3e887cf1f721d3c80c8119034a068c1978ea3015e26142e389b90c4a398432684a513c6173420d822712920a4414244a5a24e4b5a083c6b101061714ac38c911e9a155425283cd09ca49c4ac38555094a0f34272814b03462ae47a188bf1d46171c1eb80bd129637e420385ab1f06177c08344a5ab0e171c55c8f4318c23d2499084a528c931867518bf5018210044a58df88b8b19dc2e28cad0c9a341c4a58cd8920305c448080ad2b5d171631286290d62020c55c88bf1922318433b864d1a56101c693860705be39842e2894b235241d2693ce6121a2252c8cb8d26992313dc630ce4112963a6a370c30d0dc11ac669986b11483120475146b19a66020c3588e47129734bc5fa46b197ea0e2455c8f430c5218943588d3907ae171c3268cad04e2233471a8c611a512336998840721a23e3c50f81d919223a42358c4f725aa531a240ce9b01ff193473040839a66120408f8083137a26744dc89a914822612041c4811d4634cc240811f129619ac3588f49091619442ca85c91a52020c466925b01fe068a358c94b1a662fd4240811f0d6213842718cdb01b91ac63588d2f1bf11206240854d1a351206699894b09c6120474d84f31a751206699848109e62fd469ccd2f1c8112064a58d3309c2138c69d8d390902336c85d81c3232d336e2d1859d0d32336c90e4d39919234e46504d3b891619346958cad1a734bec06e4d338aa62fd433b8d2f1c8d34c64de899d02aa26e42e994a31351252e4a58e65129634c423e8e9e9a630c349da8934929718a4312867702c609246988f752736252c8e389510902195c2cb9040929719dc31286291cbe287c71a864908fa12247b59269129509267c792950b920ca41189127009e287c7ba826d08fa12240549267049134c633b864d1c8234a474d494b9a5251844a54d2f852221da341cf050d0637ca4a5c94b157533ee3038cfa8d070bac76640c5818a1a0a694cbf510ee0a343df435f86be3bac19c8bb09a4f41d47488ea89a3f26e46248be52aa22aea1b3c8e706cd3476ab98c6491cb236447288d111c623a434594f88b5734742d580ac9a3b102c1094d1b937a26e49bc894882f337fc0bc8dc69a2f37146e183491b9134566e88da4820b082c06281049a23488c8c08a369a1f180cad1809a99ff026c1b492ac99f72f1c19142bd9ca2369c15e8e1e99ef1814301903e91b701bc03588da99e7086c0ea48739a3621cc6a04cefa7665714110c2210c65335e298827093c7026c1b489e291af31f474c4385870a235c87748db91b64c9a65ec17b1c1509de7718d8704ee3b2264bc6570ced321e2d7916098fb3a8c28f8e92824b0ba40924c73845e46c487481c70371092e1bf85c304952fd6ab48c6890ef457c59145c597ea30442868bfc8a9716bc44e423d8b8a08f21b9c0d706e6441c8f7443f9e5637dc2518f228787382c74a8dd310ee3a1473d80e3078610fc2a54c61a91e3e62629c6190c3625ba60dcb4f099a2d62593cf410cc12c7630c861b17252b0e1498aab853a3902484cabb15622aa45208a9492032aec5588aa9153a1efc54a85d30c323fa247ec9b912be23ce9c1897291d7118479c48dd925625b44ac9383132d230e5598197267121de6e98e8509463a5242cc5d329451b4e03486d288f30c1423c48579d2a3a6c28f8e8c8f97072417146a5888a430a03cc0792366038c352443da7c2065c8274083a5ae02ac1b9808308791ed605187ca8ebf0ce46ca94888e672f9c04a8abe82cf36a469c81671c1900ce0198e508e0b170c9d145878a06117c2c346f9aa721b8e705817d1ad91ab672080c91a6d07b63568cb903d91ab60f6926b03da136c59440638a16018a354c043009210e22c9c33b1cdd0a86186930883db164c0f6950b000a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5540e9823109ee1e1c0e48429294623445858c2d10e21d0c617442991b20f9e46f904084df1f3c3e694790f7103b60768c3116a62e4c2e992d105222c2a076c0ed16d255a42918bac81db0f9c076826f20ea4de456c426f8ba610a4137846120ee1f443e786eb0ed61d1c37d848927060a4c7f08b890ace0a3c82983690b22459c8548ba889132a7489a8a8681db0f9c2e986190046122483a8a7d0cb61f443b591a30ace03b459b448987ce10a42e9861929024b442548a8715d641dc2d9822906721f4436a86eb0ace42a44568ba88853174c484938316fe450c137c26f15610f9e2e9861901ba0ca411885c907ce10a4286846120ee528c82987d102aa16447dc83bf240e0c8419782a7057251ec2448615111e2cdc56c829105021d0c0f38b668913174c9b944298ba612a21f3c0dd0652174c7ba84a920a60f445bf8b4126e22be206ec0dd186230cc91187bb1e664e845c940dd8c320f9c06e8c672ad22aec2de8c4908c243ecaae40dd87ce174c06e8b2120a24de206ec619208e03721f3c02307ce413c21e93e1064a0cbc0c7867704922c747e487cd0d0210a46189223186510a67888def09423c521f3c42907ce30cc5c98b53066a0b321f3cb1d07cd10a66339569189210a45d643e784920f9c286901718ce2ebc5b5937116410f9e12484a918910b9617c82c284974e8437b913481db4f4c81d40bba10a19042de8a74816f49044da40838a364e4c33840238106146c011808309fe346a03ac4f31352450c4c240259e8a26a2011c02300ea3d0c55c80bb157e009463482a52af9009605b802500ea03b401180bb157e2ae47a18c69054a0a4c6fc80ad1ef6441c20384010b8e0b9400f8f9701821e2c382958a817701d401280b701062ae47a1824a80eb008c012808309fe01d455f80bb158631a21b2d4e5053a351205dcc3509e631345f38461071e1d943759443164501d60118025016e020c8938c3509fe13cc6268be708c20e3c3b48689087a0efc5b68bb1065e3dc2012c2c9049e02dc24580bb1a56008c03a848908fa31ac0b884fb189a0d947aa85c31d6a00943044365986a05c45d8862108c22afc2de8c5f0a5222748208b6c817701d4048802318d62afc2de808309fe31a46268b230fb208a412186e50dd6404c3e1857c80eb008c6358083087a2db43078bb1055230d431084ff18d247d49258c4c804702ec05b808305922ae47a1824b054a52047208e47010602dc1648f431572092c01185c707c20a9407686290c4a19340fa9207143e100420392d7220e07541d4807507ce0c7c68c842f033a0d9472a94811cb63abc3a2424b81da10f48798329252a449c125862503ea481c7fb8407262a0a8c9a844d383ea41ea1f3c4011ef60fd4973402395723d0c15284f7015a32847a4814f022622fc43d802303ae2402172c6250c9a07d4200890281db053c8ca8113064e03b48cb424b887a465487983290c4a07d490380a91f8600847c793fd262907d6650864d1a5502ee05d808309c613fc0fa84f307ae449c461824b053a092417287d10cc2196c19c861916150b9637582e5163e2da455d938118b907d605d8083016e13fc1f3832f0492020c27f84cb0cc21f443e787cd0dd61d3c7f684d3121207d4a3f91d10b56186480c8461071e2be45bf82eb0f1116ae5e994431615134e124808309fe449c2e490f3065210f4118848909161894190920721a234ac15382b925661d0c8a085ab1862312423084d28b5712a4269846116162d4c9b88b9289a70e3ca3d8b410c262f8a254cb1516b64dc45cf43e7877e132c484824903ea12a45e98b0b07ce17f2254c61908c241dc3e887cf0f9a3ee43a78fed20320e3c08c8af903420ce4057902a83eb308430c81f4877f0ca48c94389865e0dbea8a835f8faa1a249fb42e5a8c2390205dc6770106138427180b709fe132c4728e6509520dbc6198c67189618642e990770f9e1d3c80c811901760cbc5908baf05224b448e88b6b05d610f43c48abc817719dc17281a1065a2b2c14e80bb164211e41af436f89fe0dbc19782490cc21f343458681244631221b7c2e528760cb42d28bc720810b9621e82310b9650fc3029215086a0682166c60f294d09262e984d2816f02dc69840df82aa528a05bc0b715723d0c041815509fe132c06f8c3518d2304462691ab22f21d8c3b387470df61f141248c6b059a2afc15282931c6a0c9c7af8b6c859b10f45b69135176109263ab85af22ba0b3206fc083016e2ae47a1819701be09241528e6d05ca3902124d127049d037e04180b715723d0c06f819709f213dc2e381611d560a8c124933107122ae47a183d70546037c75581970f1e104421185a906260dba1c4d10106df38d472c82e5a8c24a3a124c38921e60ca47fb86290c4a2334a4741f597b62ac458a954b271e510a06ecb152aca2ac205bc08301ba02dc471819702aa13fc0b18eab0492347c7ba84f305c902de06e8083016e30d4626846103e90b365b6843d157d07d60cb816304922afc14981f504522c8a0facc4d02e2055427f81f5059a3dd4172c5c707ae0c4418985a923d6108c9e74249887a172411890f3224e0ca4314862509e612243c3910d0492086498a41f583ea3132166c4f303eb13aca2c8be6834b13cc20940b781ba020c9728195032e13fc0b981a5184202dc1b7815503ea) (ReplayFast.packedGroup 6 0x6eca6e8c50885350dc38e41e1885241d40f08b5526f22b520f0c42920ea18640f08b5f08c243ec389876d0a4a13345a68add0bb60ce45f6914314fe1e8c5a141e1885241d42e994fb0fa21f4c7dc86870f1e216482991430a4a149c0ad81590b220f4c26784d1089a1e5c445888715a20ce4148828103c22cc23cbd4fb0fa61a1c29284cd0faa1a243cb833526f20d4456993750f470ca47ba4797a6f22b3a214c4290f4655a43cb47a388521e8c2818b090ba61eaa3d7c4470f151eae14892d117211e8e214852326f22b9a214c5070eee148c3d187ab0a0e148c5d18b8308522bba3d5c5070c322e8c23090fb0e262e347ba832915160e6c57747a38a0e148c9bc87a329f61f4c34385072732149a3d1d4fb0fa61a1c3e886eb0a0e4de42e985230eee149c2218ae509e6449c5748a6920a60a4c0d2859127bd1e5e2918b988f1f4de456b478ba66e149a3c4cb07163614043bb4787a1f63f4a3bbc7af099a271a3a1cf21094637d239fc28d04e91cce23085010f591c464568f3501011c0e29985df28563e5c1878bc70c110df62bd837c8def08bc0e5916a895312a461346b181565384056466b803e007404e81148c8f0ce447b463f95f62a5a2fec28b155917d657f8bef17e22e142bc8b468b9b29c45748b1727062b5a2e2cca1061a39b22d5c33928ea3edc835458f83be4f222bcc2f905220cc40f3834d0e0641b22bbc61d0c422eea201c403163513be19c833515d113760f3833105520be438444a9954e2d449c18b90889f2d6458980931739100ea8d8ba701262d8a1f3c3310bb2454a1cdc33917d90d8e2388fa306c6158a1b2d22315690b962ba90e2858714ac26e405d887201740d142bf8bbe0e6c2bb40ed8af207bc97540df8c321434005c461001503767fe958a816f172c404409d8b8603b2011d23d0045024e17c917680eb0be4201402587aa0f4c33e4023804626f44ce86191372174c01289490a9a26a432d80930fa224c47dc876b109e159c3c481df12e6507497589b6804b008c01289b9137a174c4ce895f0a9a26a404e86190cb61f34230863912e60aa43d589b5106a01d41378990813b23f44984025804a008c4dd89bd133a18644dc85d30a9a26a4a7c863f22861f443e68991130a1dac340809312623f8484280b68127037c9f04025804626ec4af860f004626f4012899c80470374049809d064e2c8c634829100464f84081c29d1c69008e06e809d01260c9c59181030b8e248c7ba8c690baa0a4461a91ab18223134474802302aa05840b194af03760afc55f829d1dc2203c37286ed20261e9c2758fe10942159c6f08d43031e44348e042bf83762c8c0b888e903a6072462f922f176218443bb85df18c9027606e81030126027461a82bf189a2afc5b68c6905260b946088101053a2ec431082a905f20b0c645928b19a10b9655f8c6905262db45d8862105520be459182290662453c2ea870918be079c456857518c90afe5b6832904623dd41908c4d182245bc5d882a70202323431082e4813b037461a81030126027455f8c6905262db415f8c112556040414e946c857f037461a81030126027455f8c6905263dd4279830d16460a747748331176102766268b6d06523dd460892ab17620404646862105520b92049c0dd00460afc1b28093157e2c8c1148c6b0b7a31a43ec92230f861bac3b5824322b202440dd809c8127037461a8103057e0d940b1816102aa31346358abf0b7a0f84474817318d2488c3e187bb0fb21bac7dc876b202613bc2c88589048617a42f38093076e113c2b3873f1a862c8c8248d1d2602177c14181df0ac1027655f8b23051631ac6348677053a4d0c465809d0ace0b5c31a436581ba31ac15f8abf0b7a040c61a8b6d189a11841f3836518d10f9e2c78bb10c4222721b2c3d718d62afc2de915d0f861bac3ec93a5215245640488c5f0376170c7aa84f9182210541b490e4857f037463581030462172c15f8b6d03a6317c59185b50c1619043e1876b1f2e31a49be8c64857f040c2e5823101ba30d46268bb10c4211846358c690b5e22747cb94b48207037461a802302060afc1b28c4d0c762f9c1e8873318d22afc1498b23053a337444f4365820603746348023186a0afc55f82930e662f9c62683d10c760f9c326836487cf31a455f829316460a7466a889e857f3134230817111d20ca42e48657176213dc31082bf16da0ac49f088d302c607241f342bf84622ec46268c6911d20be415f9193240e0c841978b2305720a441a687170e0e41b40f3874318c90afe1188bb1055218ec5f388e902aa05840b193d527b606ec3b186fb207a0afc62f80fb26ee237c01483790929040e06e8023189a31a45f38c3509f612a455f87330cee0a4c08144a998d6118463485b10cee342c79586451e261eec192901316da3fcc24f889d176112263078fa68853176c8a1424985f21eca076c37f2745037606e80ed085230c4ab48619064e2c7c124865b0f9a1f547f6868906723124230838f17ca3dd4606917902aa4f845f68aba88530374076832708520a74a408e3488530374076832704924a5411885c9209e074c9f092cf065e05540b08163163a3f2c3e8906708523dd4a5781bb03923e8c24494a3161630b44388f97185d122646c8b15188a2ff401485ad10e241a462385670ac60d8c8204429a7c2)) (q (ReplayFast.packedGroup 6 0x3a340d2849b02e6075442b8033033e06742a1802d9b4e3a546e9802d0e4e1acc01b41d5834a050402192d7019e01f4019819f0332130c48284c702a6181c1e08c728283069424d814080bf3a342168d6d04f6369c74a805f005a4f5a0e3c05d247a071c33b8c9703a317242e3939a838f017491e8677061a1f7c15e80328283027c1d48e511b4e3a347208e951ada082c01683b5028103166b68e2d1ba639440628e40837337547218e531c5e03146b7416f8a3e38fa096cdd11a2a04fc6c74061825a018479383b31e31050601d930c82730ed41d78e78825b0ed409c409fa3a6050202ec1a50f0a01740b784f708ce53bc4248703025a04ac96481b90c9a027c05580ad27a2007c03382bd03aa4c8c2c78e348373017427d409f86ba1b5c95981d126ee4cd404f802882df069402e8785247a19dc27b846729de1c0c09692c90e1207d20a0ce4f0282369209cc3af076e3c72030c3b107723c6a02ed23d00ba05540d283e10f0a126c0b986770c9a3dd40948219012201fc9a984070d520e341ee929504e200a41cf910d046a18240c781932412116c21c8be90b9e0e6403080a50dee06e49b28fa3038e0ea46aa80710afe04e40a982f71cc205bc0fb86ab1f36147c74b8e3f1cf208342f18c3883ef2da45b68ad916ca21c45b3416f8cee113c0fb863909ba1734154855b0c364b440b787cf23fa0a4460945cd97562eb44388ba889bb2bac58182a902dd07de68e902e80c319dc9988067057a07dc730829d0d6a113ca408db31af237840308ee084331e140d2923d0cee1934730864900ba173494a83d71eea05840b184dd0462352c10c82a300aa115c9c88947073a498c37b80288b9b0a7471a9481159a226c28185cd05162ad20dcc2311f1e06e438bd35d088a348a0d8c5751ed501761f08785034a0f5c0da864d1eea04a4695840708021aa41c6824f240e254c0fc82b90b7202f405180a1034610e402e829d036204ac1cc83a91a3201c40fd844f0e2d1d1619a861b209a496238bc7170f161d146cd81431cb91e2e1da83af1e191c5e01f803b1ae91c166bd8dc48d6b3c046f68edf0e2e36120d8d0b503621c12355cda31b9e39dc3d48e8b0d6a1aac90847858a2e06923bbd28b022e4654940941082df04040b788748e3b4a5426e471b843a075238bc0c51d8d1c2626d84671aa6058c64e4703a4ca49b42614129822e04548ca81288d170d24728458fa6ea50822bbc75d0f0a4ae226ec2310b92523c89d85a889a3123c20844a9888a42ea1dec0d5077a482215ec067204d080e922821d0b86080a12ac03304aa0af2227c24f0737110c42b864d1cc2147c72e424f9d1a193472d41a5849e53fc0d2424f834a0d1404141a5834a0e6c1278b7916ee488c3e38689167a2b84201c29127dd093e1cd81a5049e310c2278c40849f0694011839b049e140462d91450f8e1a24254424f834a093c0d28403085112a6a1b8f71174d100e0d2832d0b9608c4011839b095245143dd8f3320263e5c2688155253a100a268c7c70d121eec799860f0aee100c23087ad054e0aa41918af3177e0cbca14440388063162254c1a508520e6c0d2802318b60cb459784a917e6418c3b4868917824f0c7b844a98462172c7cb8c7918ee18742bc8bc087370694011839b20ea12a426884dd01be2cfc7d287bb1e66547c59a44dd968a2d8483187670fa6547c59d44a98736069483a8b5716a21a2c25444d180460e6c26880df1d6e2d7a268c619034a008c1cd907516c2118487d876d0a4a149c1da84d116c2186423090fb0e260f8459d889511320cd47b482fd06a2033459c937915bd12a6a8f8b328737163c011839b0a06141c254439b8b1e008c291839b0c1e1374542879315cd13767a284dc873706942918b9b034a163c2918619174a2a3423090fb0e260e6c578458f834a163c127c4fb049d1bd626885248b1f08c40d280230b96163c281850718523e5c3078b09184a55a419c86f48b1f06942e582310b1e3e5c38191450f763ccc593902306722c32381cb1126f230fa2c7c1a50a46172c11886191f2e3d0432d87cd0d0245145de937915e1137675b8ba2885319dc73241a5834a008a0f0c61f0bb213720d2c1e108522d645bb907516c61e245a38ae10baa0a442c78a810b661e2c2218b3d06622fb438c871b0dd61a1ca7885250122069460d458f83c210a45bb8b6316b21e245a38ae1052217542e39075065208c47ba8b3d1f2e306c1988b750a4a079c3b9876f1f723fb414085910f3510a60f08429188231642c78bf120c61da43448b2d177e17d617c8331069d163e0f0842918b231042808777183a3dd42798329159a2aaa214c1e108522c4c2c78bd90b62111c9d8871c8b1f07842148b130522171c5ce82a905f20cc41aa87190e2e3ee437d887517f63dd41948703155e506c61e442983c21c24214863b08c21e2457f8b850522188417c833106aa17d438b85df0e0e47f45f5858f20d91e2628084471c1110a658d8be10b62111c214470983c21e3c28087770f2e2b3414e870909e63902384c789154a2e3c2ea85b30452188415482f90af20cc48f987091832159c0ef92ea8f2f171c19482311eea3e5c3c48b8f183215dc2bc478f83c205c458d829107ae2e9ca1b86210af20d4462a87190bbe1e3c7e88ab68f1f16cc14885d50dd61dac40793810bce) (q (ReplayFast.packedGroup 6 0x30c00786250c56165c1d990a11651030e272848b1971023e9368cb880fb003c30285310a6601f406e802c80fb003c312859d007e32b413181ed00bb0c349bf403f801e484c1fa400f8d52167429985370a6a030c00780e9110600fc3198adb115e0f2c02c8029103e4a8c7559150807f1aa400792e91959003e02e80c30d52168c30185a5197632dc65c8cad00fa193427d84f919fe11cc20e8633115e07ec10b803f001e023c210909d0982051a01fc09b0762180c29985350986003401f9317193214ea20ec5a50b2e053495882d70d6901f6354859d0cda18c416b802d025241c202ec0c30d5216742d1805d110642ac93a405d81861aa402e863300fa1bfc65c407d80fa107202ec05d0d6101f6007807d15b51ac62d286050641017665c860301861aa404d83690a6a3f7467882d70986017401691e5255e1074316864d09f60cb40528ceb2426236c78f8c991479107630184c30b3a168c2998535262e10da061c6a90c0a1ac438187090c66030c65c929509f633fc45792710263087416e8d5881871c2431986a90c621ac4381888301d2026c1b485310b2e14cc3ae83cb078e22bcac49271083a1b4c06181fb209647741f084f3061a11cc33b8131097609a23aec7090c661aa431886b10e0603a404d83690b46165c208938d19ee49c408947098d521ac438188830b4a18142998537029a4ac49f18ddf25d211cc67b925f190a1c243168cc9196e0e6404d83b101d2454425f800d0cd2454428e849b0a77026c018853b09551c262d286050b2e189c32984fb19fe562442f839921151c0e07492a92b9210f48aa41ff83fe151a358d2950d611bfe200955a8daf146c33b46b18d6218c42d2860506461ac433b86308d631ac465c46b5865a430c13546b1997e169430286b10c9a0c82358ccbf0d5232b4355c14d0c0a0b5c98f86692b7d088e316822319d51aa665c868b997e343ca038cac8b9b169430283238cd20c8a2adc1451955151ead28cd28a7704fc649403f807e00f464a44dd84c214ea0ffc20503fe3302268c01700ae044a25fd1d51f5d12f66658c8114e912ee655813d192512a68f4875c885b3acca114409897641021e0c4fb09f2172c26841b383660ba46bd41b3836637221dcca19066227da0dbc1b71b8505d66fe8d6302ea37121c9c3ff07e251a211ac3d70875071e72581b385d638a2029d0d500a5069608f81a48353085c0d941a58a8e436a0c6c4fb0f6a13e2083c0050001027e46f838c80bf172c22b93f5091e519202ec01d21821252016c1a5005a017402f81ed09b642ca02fc02d1d3e069481b805d834a00b41c98785035204a402e8107031a18b4111809f098e130c30190b3038e021402f82351d3e193c21541c78f0a01741dc418d996206340e38e9e835353bc2549574820f06943c28393005a10b4083862d0446027ca7781a9061a42ca083c02d034a0e4c083812b24ee55d4ac34107885a06943c281c7286206a202ec05d0726069401684091d3e0af408391d7078213e2083d3310fbe466202ec785072600b402e92d7020d01761c981a50f0a00b421692fb0b9618b402e84a9825649da216c3930f0a00b4083c107044618b2029ce831b5a35cc6ec80531d1110260d28393223e4a2a1fed0b307f90f6e0b0870925910f06233893e877300b40d28e9f03aa41ea1c9c393005a0ea40d243b384f6194a1d4d0a10c6207b48594399ab720c6a1c9c02d034a09ec0d2802d214213e4789438d86fe12521c0c40919510d763018467282109fe05c8eeb1d8209fc6c0427b83da18c2110c6b1023e07da02ec043098e130c301805c841b035410641d583aa1c0a10cc4c50dae1242106c3bd27b100be104802e83ef045c08a8065263504a693294ef025107562338128838f53bc27c41a188ce13120cdc51f1a69064617c8b8681f311bc15c80f8828300a447d950e817b1aa41c9843880bf131c024890480bb02f4215822f164900b602e81a5005a017c0a08e5f03da49940c8842126b5064693285170345050602e81a51cbe07b4016805d00be32849438e5f247a069433b80371c82145c74d8499224e226c5668c892999017e02e8e5f034a00b40f6805f24ca4aac95184672201017e91e86770c9600b402e81a5112207b41898329278233bc2e28e4100be4a8c880846d0d16571c15e904b10f2107c9ad405f9c82064474d889b0c8e2b32016c02d00ba397a016c02d00ba48f40d2867703da00dc02f81f50eee33dc254405f834a017c3bb846710fe24d202fc30d034a00b402f821f013e48f433b851703520ca48d0409f82560c1a02fc1a50a2e0174016923d0cee06940f680370c662244209805f26b60e641ce83a307020a7478191231f55017e0c6843915b612f4880403784b61dec11086fe805b017472f8037034a447c01640378eee00b60d281ed005a01740d288911c823a34650849b02e63a5401b86271d3a08342f1809f10ae06540c8883b1b4e150c6e88dd307b61c9a01bcca1006e215c0cb8032806f32840a08193006500b602e8e5f034a07b40d2802d24ca443c3bb402d838e01740d28891006e189c7208e8d034a126c0b994c7013e215c74e8da71d2a08340a1802d033a066c02f402d805a00f46e9405f9cda3a546d3814310ae05cc0d084bf00bd027e60691a516d100de0e3805d0c663904728820b013e) (ReplayFast.packedGroup 6 0x24044441d8012425a1fac0091f610f260048fd0878f002425c43c180123ea21d8c0091f310ebe00485a8874f00243044149801242840a494ee874b19744b843839806505c5804381a7e6488a1b8c1571eb502c605887748693046c5304323867248fa13cc091213909ae2f794b084d30024963413382663962131c5d32a3a488a0eac1d5213d097e0ab922c844b00240a690cd0c11088e00490412175084659a81e716b907fe14e93e10d4904ce0998e6083f73f2c4a1924e832b4bac4d0418d8666400a0bfc893183105c6aa78b8e828f0024820413b80124d8a099c1851ac904c6098813302fe06146ad4133826238340bd8d6e826339bc09d8e00821b3f247fd861b12ed03a612f93d081bb00240a440cf8bb616aa064c50b0b25030e198915280bf029402f409b8a1244f2047cfcd2a023efa03ec03b1d7d017631d923a807f4fc468b4037a21a4a22018c6110e7900260048cac801b2ae41524009997232fc3268009006207b42218037007e003400089b9134614044d7403f888607b43268037001a153201bc4cb001a14c401b8171000226e44e089cd2a5e148201bc531006e14cc81189bf136e26844e485210c32182c87e40378f9a1f4c34086870a4251c2018c037001200c431781ed0c9a132c0068531007e00044dc89c1139a42143e286870d3213fc292403f806200dcadf862e806f0e0c00440318a6614d400481ed2a0a18ac31480dd001a026c1b48531199e23e466589be8013023c31980090d5200c401f88af006e32e201fc60500d604c201bc6a900124a5401b40319972023c3198031078e00243548883115e085c0068381048d00de006809b06d2168c2cb81330421002665c8cad0d16023c319863100ba026c2d285310b2e14cc8e6864d006222bc1e386ff00b207ec36980c904d60f8419680cf08e6043400488f1084232ca018c08f0c62193434586330b4600c46378037078100c604786310c9a1a2c31991cd00ba003404d83690b46165c03e8031082213f42398c7b10d232d2018c08f0c621a2c32680e9065a0aec31991cd00fa030c01f805d013600c496b8147255e320c01d901b0e1a32ac6548301069232bcace8f9504f1051e047868b01d218cc8e6807d018600fc02e800d013600c429889b512621ff43488741196e32d465484d905260dac22a40e98d16023c31991cd018600fc02e823901d20aec65288bd2b3a329a074c03f01861a2c0478633239a01f4299853524ca32dc649803d019e11cc29d849b09464c5c65940cf811e501c318408f819e023c67b8cf119cd033e04780e9195a337c0a682d70446193486180ce826749d438192af0ffd03a665c808f2562003404d83690a6232fc31395bd136a4abc656864d0d55037604d83690c0614c410d82d51d21032665480c918f5033e2d2859724fa4a32047ccb9197e189c687800d280e023a061ccb5019a32a2047cce519d22234647407d8a8e56941028cc480bb156c65b403f81360ebc1d88cfc801f0cd44b6400d995a003c02e814f007e0f240f684e5011e0434099809b0a6614d400781ed2a0a01740a7803f0792139424580c319ea0e9c04782db05ae0da42d18597082a11cc018800d254a12ec03e8625199a342411280cf0d1a1c841b840cf81360da466340c3801e01740a7803f079207b427284730a6614d4a82809b01ae030c93a8ca325d24d5c8eb8c9f008e003425d83e103fe09a2061c05d001e053c01f83c903da139424584730a6614d4a82809b0b3a168c06192f7243a0f8467a8c9b0e59030e94a800f00fa07b436b85a50c0a0c8c28e407d80ba003c0a7803f079207b406e405d995a32e400781ed0b3a01f465d805d0c9a19b4061907080bb017403e8cbb04c614cc29a800f03da54142ce8605019e18a431280e9005a008c17081470ce6063c7d1847e828f13e423984fb07c214cc29a9505013614c40b886db0a0e140c3968c27184a15a467c40e9861a19cc83840cf80ba01f465d82630a6614d400781ed2a0a16742d1866d20e211040218eaa80fb0174131800f03da1674186807d0c9a19bc28e80c3864e00b203ec05d04c60c34657800f25ca003401f85330a6a07b4a82809b0c0a13ec27c807d07c211cc31486250976030c01682e1117637a413440c38a3a000408d9427023901f6299830d001e07b42ce866f0a3a00b429b81f90a6a541404d83690a6213ec22b807d0c5e0b5418182a3087a12f203ec59d0c0a14c41d2405d8a6614d400781ed2a0a00fc29b91e519c6005400e9295031900fe01f800f19724a547ed403f801e030c0078699001e030c01f800f00ba01f4131405d807e003c02e807d832a0fd202ec03f001e4a4c01686050a6214dc656805d0c520b84130872325ae075c00e806b157204cc464945f2b7d0176656807d01360da429885330a6e18bc26e877b24be030447c95bd18d900fe00780c3007e1a64007403f801e00fc06780c300b9033e04d83690b46165c6568cb908224e3202ec00f01360da42d1805d00fe03a4007803f00ba026c1b4807d0c0a14c428e83f5000219a406792d70236446464f95bd14a9017601f805d0cea147202ec03f0b9a19da01fc07d001e165c01f957503da194cac3403f8b3a00fc656805d04c503a6a4d88c91e850376272848b1a1901f6007807d0d32030e0f68cac80fb003c1e6807d029e)))) (q (q (ReplayFast.packedGroup 6 0xf5c4db83af03ce0a1a35fc023048e26f415386070f52008c15b948a867f0cfc4dc828d0046091c14885850ee60f8427b933b23e226d435f829d28151ea64db940312e50cfe146802308ce091c33a89bd12e6186c19f865d0f9e1c1c28b94ef028e0464899895e8ee71dcc33a89bc8ee70c9c4af8973065224c49c189b8851b0a3433a89b9137a1ea43268ab30ee51ea64de919f12e6257c9c189310f270d1c1df428d9352013c0aa8675137226f4453833b2a2a1f347f68793051a155c4c2428d9eea0a323c9c3270ee70ca44af88f3126119c633a867087f70c9c8cf43b99e3e45441fd404f87721e4c50c804f149e27dc2ea82911c8e0a748798a51012606bc5058567028e1dcc31643b98f26013c52786750cd2294491187a91416413c9a783b9201d1ea650c8a4f0f2619d4528809313ed1e8e26d80008f2727dc5278a530ba6286414887a3068e4b443c9428da2f21612027c28d13c2013c1948a431432293c48b870314a6174c19a861b27421f3c37d8707285a282c89a91330b0a04647ba94ef1456450c51e404f94320a344f08a4f14a216bc32287c30f8e1dac34489f707720a449a18093069a159c50582f705620c9416e8a1f009e18ca3d1ca4f052608e414e8e470cee294c4fb833927060d1c50583271db50a36527828d14a616cc1498a190c3640ec9c183350f460bdc50586d5064e051c2b38a1f09ce18ca3d1ca51149e1e5e46a93a0851b293c11c829d051a2944149856b8cea391a146ca4f052608e44fb829d1c8e0a342c2860d0eae1f0c7dc925d149e17541978667229641aca568a18851b293c48b85b324461f0c375876b101e4d0ca5b81bb14563d545258569149a17742b5832f0519052627f814920e11e4e4f0904f14151e460118916883310647ff8423075d1e3e5658e468dbb0ed436e478b80aa016c22c83a08d1f0ed40a2868e8d7b00b412344ef8942147c35e449789de50da14dc20f05350a36114828d092d1e1e6a489530e7b0cbc39e475d8c3645b22ccca3316921c245c344af8a22061a256c167061a398221bd5a924be18ca167c4af095a07b426d84370b320f5c32982ce877b12f40b2420d81e63f02074c20d077a03a237ec3f521b11bbe84d81348dcb01148534663a19218ca2c2c3431606161454e828b0206198c1938b4a8cc72e242c282bb01ce30441a18b03153a0a2c11482a905f207842fb8c0b21d630222fbd3810dfa1e422c2c0e718221c0c1a1cb03181e161454e8343209e2d2c60685f7146a4fcc8fa45f78b0a2a741a1904f0eb9161611c829d16060a2c0738c110bee13fc3318f870b09198e28c80228bef039c608834324b9161658192a714690d0e6068c0f1606039c6088345070228d2073c343146a039c3ae42b3851617dca0740e785620d0c51a88c700461e1c607832701ce254ca578fa31ff1039e1a18a3500461e1c60780e716062e2419f85db0c36198c3e88fb9064e231c60582b301862a749f0938702c61a32073c8c7068628d40118991005a1e1c60782b1064e1e2c54e84ff1606176c1458585246a0b74a5783e301ce38d410f940c8b0b2c0c1458229171216140dd8fa3047e3fe43728c0b0dde030a3c5c32727c2058c37f94ae8f0f0d0c51a8b890c3626440168b030f0e2a740e98c090c16458a3c3cb031712186cab2434386862642389c88123822aca1a1cbfd0a22055c58183432aa61c4ca0b8c0c8f0b116c0a34773895a00022b9c5b305261bac3b585728ebb00b44c8473f852629aa290c5210ee61dbc3b58fed1d62513a39ec15525311c26307864306821f1c3448f7087370e6c5ec870915ed0e6e5e98981073600b439e8a930e7e0ac49f0815517a23ce422d83a68e7f0cbc827473d97a61cf439f879517a11cfe3ea86890e7a4fdc5ea473d866a2df21cdcbd3144e0cec1cd8a9317aa0d7e1af8a9e8e5b0cec00391848737289c19d8bd317aa2a7c3e6868124462f5c8798bd3144e142c19d8a9f0fa61a1c29284cb1082196428e839a8e47140c3c347098e462f5c5ea863d09f61c243968381144d1cb61a28e6c8e472f5457b872185221c3633a8e470e060a72384c33116f91c0e33a90f28dff072434646d788ce136c44883a7098a0b4493246b58cea5272358c485074d1aae19a89d68ae702640dd912e807315cc01c43fb9b5235440be8d9087df0fec1f783ae8d530c9450f469f84e2059234cd1490b451a462ea873e8d1b23ec0a3468ba696507a31fcafb14d618fa337c291248518467f3937b2751180e0ab93dd0ed21b2479886028c1305548cd4605940e276c9c18a128c071e345404393a7c22832004c0090725102600484088407002410145cd801251a21dec00907790836004820c8b57002490b404d801201322d4c0092951169600487ca86e700241b941c38012070a109c0090425168e00491008b3b00249ec41c5801207122cbc0092881164e00492188ab7002434f404f8012013a2a3c00928d514ee00493468a6f00249304535801248ba299c009291914c6004903089fb00246d74435801210d2273c0091045139600484e689bb002445f42e380120b8a26cc00929d113060048ff6897b00249a644878012121a25dc00925cd106e004841a8973002485d4271801209c2215c0090855122e00491f885e3002417840f3801203ca23fc0092411115600491ac8113) (ReplayFast.packedGroup 6 0xb400c80570dca153c278862907f9015e041802d087a0de402a8059054a391c72095bf1c69006e041887f09a20f7c02b8055008e005c00a805900b620fc41781651066117c00d956b106e2084415852b0c3e079c69295b30e064f84421854b1049006e1ef883f000a015402c83a109f2208415183cd0522550a00cc515000a005c00a8019008602f2002c0b92ada171c00d805507ae020c00b8015000a108c28b81650042134431e848f04263282002c0b92ada171c00d84b107be005c00a93b50dca20fc002865702ca123a00dc3df0036015402d8821106220fc02b805909ea2114269850726f1006e04184b1017255b4016801700364ce42798471028d13d605c84b10d6902e6ab6844307be02e491e85e1107e210c41084c10d22207205cc0550962011c02180590cee02e433b808307be00b427a40b9a09e0a7c72380b9109621f2258c4b10a36065c3a6830d0d0a10a238fc485028d1a1602a80592ada016c1eb80490962146c0cb808305460c340218441215e00b400b8019124644747ba927b07f2134491a948f143e189c9af451ba11612c2247c083002a4794279848e89630cbc258851a8c7b020c6958e5f08024aca28dc043008a068c22183df0106015c02a801700b2016c28d8111104a1c7c342863d05491a1602d86850652449c93d871c8e3f0f7c41f884323ea16bc3e1876b289e2082342c3df107e020c02a80151ef620741498df88a37010c02281a307be20fc02a805927c2207415282931c6a0c9c2ac88428963020c02a80590a361a14016843d05460de471a832709611a1628d832f07be015c02a805900b621141ef883f0ba613fc221808300ae005c02d95150fa21f343b586811f8e20749f08111104a47d4421863da1e6449c93d81f48a370f7c1a2866909eb20fc1e6882087bf0f7c0b9908b02e6010c02283471a010f7e00a801702e60594021804507be13d468044e5809201143a18f2487bf05cc021804507bd0b7e27282de89e321fcab184d10c0e0b7a269c023009d123e26884d2887f0ca4190440f8ba6103a1eec0210a390de6425885d051621f2183cfed09e1078e30c81e285bb16dc1bc42358092011421f41c18092010c11a4175a3ea183c154873282271e74a614083810620440ba81c1233220340e087f10106204402b80550092016402d867510324e842e987cf0e0e044c94882dd0f7a43c440292490fc90b7602a80590d09044e0ba82dd0106204402b8017143e044c7ba887f0fe61fec8a187f885bb07043f880831022015c024804700b20c1c92a936d1032189c40691570ac6200c40285690ea21f920e0c7f107ba206430d87e102ea0704197880d27420a4c2d993830faa1b543f686890ace0ac421a80831022015c00b801900b2287c16e811303ae4cec2e0848f1ed50f7604188110cea0f74406417582ea0704041881100ae015402c805b068a0ca419388190fe21f849489383101905d60e0830d0fba146c02a805b00ae01649488043008a1fc418382f902e9146e0418327102113d6334936a838307043ee93b522ca05543fd84f50a36206227ac517048e52943fc41c1808601140e08d008107020c406863d048e19dc1e644b18cee391a1efd08b1e3d07060b9908a8107203431e83dd048e0a4402a80590546010c0228083068a19a40e040838086011412680830fb90f763f283cd80aa01641489202859f187c80f42018cea18c20a5c0f5040103ce2ef942b231e0f347fc8217059e52e40a580710c4a1afc26d84b108ae3d9490e83dd07be03cc10083a689634e4426c42cfa31e0f347fc82170bbe50ac3d580710c4a1afc31581ed0962119c303849b059e036422b871f01ae4c0c8ed826d07663d4c27a818305ba46544a047ab8962424a3d4c29d159a391a3c5c28b126d17f62fe8b0e8ee719243258e5e8bb300b44bc44b38bb253bc4248119071612ca331c5d909650afe1eb866283df344c1d3412ba9163fe41d182bf03de3be409590928e9b010c02495708d7f0e8c87846638b960eba2acd00f2445151e9b7874d1125130e8c780010c6512ce30f81e70ab1124e15882f0891b18cc21ac2f706a507762d881dc86f3117c1e890e0861f444ca8941dd8baa0a443d741a78a061d943e8906509d1045e53180ed93d6283c149811714b206fc92b8a5f034e0c3c70a81db01da0772187cfcf0fd1069e7238fcf1c45045e53181170b9e2b140d3411794c627ac149804f061e0de450789211eea38d451c8f2f0202045c6cd437994c627ac1498a01053a08a472385730e324eac9fb430f93d6248451884472012280210cd1510a8e130a107c20b041e179a0d2c0870869008628a802105e20ae415b81a50c9a0c3c327846709b621fc85088e701ba0ebc21784c4834b0bc415b82b908ce136c43f834729160c7c11b802907ba0e741bc84c509b249bc331402185e22acc0108f75267622448a8854708ce0862010c48d046e0f7c01082b91566119c36b9175085e12cc1d7864b0349123615b82b9091a228c43f8028891b0adc15c91271566119c35f849300520f741ce889122a21234262449380b2015402b822309251afe15b82b90b824e8c1bc878b00510cfe14e8e46850f25244dc8287051b0a4472390f305390a1e14680230a2e26e41468675137a091c19f89850b8e1afc19c829100461ffc47a89731f2e)) (q (ReplayFast.packedGroup 6 0x55c8bd850520c20ccc3b49013099a1b443b68b590312061c29380af05d6110c02081f9068e38a228dc3291eea08c48b7851b1c9114ae0168b8f14720ccc7b0451b86525114313802d0652283c5b68b3d02ae45ec28283330ed2404c36886890eda06240c383530a4e02bc08c82890bc6213438e84fd84e2455227ac011288a2d8a0d2c1a5265d13a62858ea2845f08bc9f5422b8bf213a2012c02509d101ee03d822b0cf913c6ab48c590a023102247c66f067d0e0e2d086671f5d094e509802d001d00e65e58af500722f3c2478a910672174c12987d11f721dac83591a303be159c97583831791123e2478bcd09cb0ca42e4948484a72f2c01c8253179d123e5bd8bcb00721e5c5e74039979600e45e686750e061cfc19f40398b0a48f4512848f178614245e585af002219143dd901312fe00e2247c48f247a2892247caf525a60cdc5e582910cea15645e64417805a15321c1c0c316f5094e9d08b7a84870f442239236832319d432a401180220644893824309ed064658084e518060a4408140119602094c54d828b180a2a6c2de8b010452064415884e505c606ec008915884a706440e98bff209e301484287c70d12094c6038345070628ca129c19103a62ffc60290850f763ccc12941918322105c602848f180d105e20b8b86832313d45808b4903221d7a272c98f09e213946038b01064e0c946028a9b2aca13d630d8b8689e313946038b01005a28cc2cc8c0506522a6c396858489cb2e1c580833118060a4427286750ab23012272c58518062c041488e47053a4d743818243240213e44508bc489a31a2c19f448f98061c845804243970e090c24787031809123e20b904f065e300c7698b00882f2d2420b858d0e29105e20b898e8487300c6038b8727421f54344898f0486105e5a4802d05f251245194243980e2c040e98bff0462090c60188710f623002129cb870cba2c02121c4f9064a397a079c3a301e502262d0859b01a6022204cc1bb0131052e1298243123e0394490814b0f763ccca8f890c8487039449082470bb6090c485841702aa1e4c247441781ca2484123804f1f12105c48892991229105e0728921048e176c1298f890cc21f443b582431216105c247c90705164b444864417809e039449082470bb60ca47ba891d121e0a44a61425381ca094a121c0e5048650b44834241a39e0902121c04f01ca2484121890f123a174c14994c30f3a3ccc9d0890c84870ac40728921064e3dd40278911122a548c07289210c124a620a5c14b1f4a243a0a5c799210a241c48c814b1eae4604488414ba28a242a072c0e5065e123c483814b123e404412340e5809e052c48f848f120e16f492e8515122a13fc48991150c8a243c3e187c10f761f14375874720261a1c3cd859101ca244427c860d2a2e3db41b48443082e24740488293048503960a5891f091e241c2de804f122a19143e186eb24ba13fc3e286870a2a244c3dd90130f361644a9383d50b12445448787d70fb6039448d84d121ea246448e82930dea4d1449e93a5089615bc8e544d18c1643d448c40e5a4ba1454489804f122a052c48f848f120e16f432287bb20261e6c2c487c30ed6445448784610c3a039444b8919115a159c7f0891c81cb497428a89130296247c24789070b7a013c48a864509fe1eec809879b07aa0f4c23084eb01ca05543eb87db0cfa0f341558147121512c625e855a891f052c48f848f03a6246484287c70d121f0c3b58247209e0cbc486891d0a8e0a449a1891b069a159c17b84c2891f052c48f890b123a2434146c093048d052e48e8675051a091a002c005029507be00281ee88f300143c343fd800a1a321efc0050dfd027e002809e828300140a04367800a0d9a1e6c00519f50e8600287b4873f001423c4379800a0e7a1bbc0050a690db600284fc816f001405b42a5800a4a82141c0051a9109d60028d12846b001461b41c7800a2f1a0e0c005177105d60028b24817300144a940a9800a23fa041c00511f501c600288f480b700144774059800a23b202bc00511cd015600288e08093001446f4029800a00a2023c00500e10116022942f038d01163828dc880870bc427c4039a53a13b41e8839a803718840ba4019802e288402786752a16000450a8a170032284c2668e988033047c3c48a10802f27bc14885d5009e209c41485e10036284400b8019098213fc28a829d13ae285450b82290f3211840d782750f861eec3e287c70ace11343758fb920261a1c34493ff29e213ac0ef809102aa0a0c69086a70a4a0db41aa401b852217542238274803328742e882910982275c3cc81af0f86159ca6286eb22ce22b41be880f06ee06ec8f0401793de1784339832f098240444eb40159c8605bc71e4005808601240028439002a020c016843d00b2015414f801706f2391a00bc083002a00b41588017000a01240218677064e0e642d085a70875005e3348015010600b402a80470086011402c904f053e0de471b80391c4a21ac6e140158036005433a8056802b006428e808300320f7c2698055000a20fc000801b0092005c00a804300b222242f081c102ca194c054882d088e080467594828037015c2f0801a80af006428e401b803600140e084fa803700641ef84d3107e20c400283a1000208d42728665088e070441640198106010c022887f0036) (q (ReplayFast.packedGroup 6 0x12e05a81750c2614a431d83d102be117c0f9836b05e621bc11689450ef21e04809874b27ba11ec147807701fa012c287849d093e0d6c34b82ab102e19f2025c15f02ea02d431d845f05e6251430983d10096032c22383b5045a1de480993dd0f021d2c23d81e106d60a3c07e807703e614a426b87530eaa1cac34d809702e21a5c15482ab04760e5c1ad88b90cf108ee11687790b5a08ea0b8c22d09ae1d6c3bc85ad0bf61dfc0b886230477174499e823b246505c617d88172619057e05a8175133200b451c8171000e307a05ac1750c26057c01c85b70486307c32087bb202626640168a39016a1a52121c00702bf2fc422f81750c260f441b582f310de08b44a2804b0ef21e041da851f20261d2c9ee847b03c20a3c03b80fd04861d6436084d70a1e057a121c0cb0e62114a0f0c45f06d611ec0a1847682eb2d3c0f08b470a722dc416e817516ed07865a38b4f16da14e45b8836b07a213345ac81e10a3e2a3c2b3918f16ea15a45bb41e196da2d3c5a3873516ed070623582b9074d01f6003807b00f905d65b68447168d01f603e81c102ea051c016417580fa481c0e08f75048e07841a289cf1366262c2ea863b052216c41e8824304624f8414394c3088e07743cf824b0e6e136c0ba827907d5090e4e78247052225f4903829d12760fcc4e58147127625f44b482a905f217dc76889c519e63bd20f0c07d048e481c1df914d063e166c3298675159a078449d407d864e00b403e81e5a47a273a03ec327005a0ca436c829d00f90786114802d247a25a44be82a905f207842fb89cb138a15d497585c11f2101f64428e4680f7001c03e807a81530cd47b393a080fb079419480a9005a05cc12386d9048616cc2e983390dce09243f389550c364e8481d86d50fa20bf417f86eb1f721daca78902b289e0edc03e42498452174c9c18971050e140c8c187d10dd615cc40089748487174c49292d1124d07960548329005a24dc4b289790486253a03dc007015200b40b981e50c8e001c4a785db1eea196403d8965135e261c4bc82f904860f4432e82a9050e1d1449b90530f9e1f3428186a10df61c1c7f6838f249217c490f82c5037655e203dc94f0bb63dd431c828712ca201c4d78987101625e44e087950d2601741e885290b6e1f44231846500f61df2121c61b0491079600380a9005a091c19c8007015200b40038f75050e090c0f287d50d121f443b58efb12ae0be4499424392e225ac28181dc83cb1e541d240a9864e07040a340078022003c0548191160a0ce40f293e115461614003879483cb003c0c880a902fe2c1419c801102aa07944678bf883cb0c9ca578163160a2e347d183df053a2a8c1458ebb03ce3fe460b419181520c9c0078c1d206a4e720bfc0a9001e004451b817f183a0cec2c28ef30ece1e141b8899682ff0c9c33a81911246046ca6a41219db619a477140a9801e02a42a28c1c81cf171472f40b58a0a1612054c703001e00442c2899715462c1414e802d051628dc72085050236390a007c0b50e0602a405a85c9065200442c2865709ee194c0738041133225644c987f70fea25b42e9800f24b20be415487cf0e8a1c1cab3817f131a078c852905302420f4c1ea867d03ca091a0bfc2470ba625b492c87cf0e0e492435f899481cf17241948653008226644ac896d0ba6017492c845b08c21f3c4c68707074e0adca4589952492091a054c0b504620ca40089255209e4f8496781d30b0a0cbc0aa94af09ee02a4073817f17f656d41ef417fa53a1d943d8876b02fe2c1a073c7851e7102a60548c14816b094c1b780e704860dbc07388dd00220dbc0738585016a1812121c02d11b9069e2e983d10486069a1b7caa505260a74aa287a8850300b44cc40e780220c9c0738281154a0a4c08142818b0a0ac414081552a523ce422d8f5885030c9c158831d0642089c2d0866f0a060cbca8a87d11f72174c1b78a6d0502077c54193c903ce2a821b7c50306dd039e00880e705620c9c53a8c150b0a140c054815507120c72054c58505620c9c42c8bf7028e02a422d832f1e7112362818447081d039e2c280e704a719d424740e78022039c5528293053a1b9c58385d50452094c5e7848d064e38d2246caa50baa0a4c29c957f169e4e0437486ed0e521e9c7a38fc70f620da4221943d282a193499442538b5a14a431d83d1272e530a073c01101ce14e412984af0faa1a243e986870ace140c29285270996178ca94848c895f140c2e99515200e4e7c1978a13001e00b419382b10a622a2417142538a06174c2d684af0f421e743948f331f7e545480385ef0a7e06ec9cf825309ab0c9c15882e2895f174c33785e6886f00b44d74063882e018c62444178a06144402742eb897a0012125c41720e108461eb8fa1075d07e6223852720161dba09fc5c51ada061474d4041805a0ca41188f7522de4e1402085d3027e07e4a90824b288a2cd45ad861b1ec6132c3d8834715ae10dc1088e28849700b450b824b141107e61948f75046245bc016845f05d651140fc42eb9f3e4e7a0fcc04f14060cd494c81550f2504fe01685850022140c05a8a130a46281a05ac5030ba60cec0ab88411de622d4226844b0ece1a1c36784ed0a4a12bc0c483d5027e13543a9904926f202d2020c329005a4e147ba823122de13d4295845f0a3651145078b6d167a) (ReplayFast.packedGroup 6 0xf2c22b8046814322b42bd837f0b8651947aa81cd021e3ad445680470142027c02486250a663992087c24504923d5445683cb0b860dfc75a8457008e043c14b86b084070f5c2f082028493091424285c306fe3ad47aa9465049236c416983a684930194087866b1ef509162e1837f1d6a22b41eb8415203a035c7bd83cb2b66007c27193a3021e1262121c14d05ae12e2120c0dd214108b602781fd867606461998bb0814f542c053415f862e0c3417890b2814f48f40278075014e055c625822d1891029e05384f90322319c625815f247a013c03a8291066e4b4c9dd8e6d1c8219a422281fd04771d849f240a78322319c0af923d009e119c17887a3054e0cdc5d78515014e12cc6314191832208b60af923d0702013a0c8c15f247a013c19b90111576045c27d953682bf2c7c0af950b1641057e91e804f00ea16bc58a86450f8a1f1c3638689283203ec984832f15d60d3c1a8954f05ee51843548ad881cb0a74774407592e601d43c880e51262057c4dc85af032226f4000879905260ccc3e187c70ed61a241a682f70c66159ca2b824680eb039449889b9045a057c14380750686183407289312612091c197953e80eb0394498828702be119c0a3895f047601d4964836920be26d41bf84fa80eb057c233814712be0bc41538973137216bc03a423b82be119c0a3895f05e20a9c4b989b90b5e224403ac0fb00e908b604b89bc83f7119c26d889121ba07040a3822324ca43041bf837b00d6440c2bf8632832303944988097137103964dc815f01ca26f40fd904f032107ee07289bd1372057c0c880e5137a26e42e989730c360cbc7e487cd0d02057c0e9946e81cb25cc4dc828702be07ec1978345048e039436f85d50522257c0e993e1136a182c2a389b70bba08b4181823b0ac2159c8e1423ba6f607c2116c147271217749f08271064a0ac41a287e305be287c0e486330c6245441bb80290a76096433480850bd907ee0af904f12be25cc14689b883e704a485141e180fa1e4a0cad04f09624f820c8c0c912bd05c63e187d104d63efa095c0971255043633a8e9e819347d43dd86811e660322067c247274205c404b89270ba60ce41489183021a13fc35f85df231e0e8c26089750ace21244b5923312d903269d085d30f3e03240b8824706720a44086927f0bd5032606785d302964e7c06440cfa742174c064907712de033ca448246819f4e84221861712ee145c1d19391025503269d08970812f030c0c880970ace03241238c5312de3ee419c80cf2836077c0ca41bd8c9a104c04894f1048d064606181910f2253ec3e88fb90dd616cc14986190a0e103c12380c303221e4422385b30526174c19c82291d5906460b982930472196412380fd853a0d1c07e40c38cb20a4c04b85670186052c19d81911ff61f5434481bd0c2e0a1c1a982f70c66132c7b141bd886a564a0c8c0c30296025c2b3918f136e05fe19d835e82eb0ac423c40c3812e159c8c780970ace030c191817f0fa23ee437581730b660a4c2e989772706258c15882f1132a26b41238229050a0acc0ba8287064e11e2061c51702fe1f442e98fb90322030c123419182fe1f443b583230ba63f1c2218fb90526091c1148285015e4d640bf87d10dd6185c04b856902e6159c2d9829312ea25cc2a48971091a09020bfc2470ba6025c2b38339231e04320bad18f139105c64b794a112e1057e14389ba812f16cc14991bd012e1e74799824706721edc0ef85d31ff2043204bc79d1e66091ca448619012d00e601c89c4822f178426040fda54e052a076d04f065e03b43e881fa81db1dac0e9899f0b5a4f84192904f0cb2091c1a3945710e205840b185671342051c076804903923dbc2428e5e81db051c1b1923481a3256c4b782470ba64dc2064c7d1012f4e844b7404b868e0322020c51d1d4500e64d982c90072012c04b8041048e25f411885470f62272a020c04121e5025e8c58231065245bc6cd404b809601dc04b8c69139e462c01690df022d025e3d48077159a0a740688097009603f401693bf01da4aac9e340fda4ae06fc29c8247139641bc2b392eb1f6a21b499440d181a22afc04b804b06b224ea068c9eb005a24ea04bcb7715c22db44b4802d141e012c8bd87690d12505a03bc6770f51012e0258b4f00ee064460f8999154a16d48ae8157217e1eec2b39013245a2fec8c7928480ef064460f85b5169e00e42e5823122ba1f0c8168f97160e307460c856901a1012e1408a38807301dc01c804b02ea2e3c1548191183e16dc1e882f9222e1f0c3e087c70e761bec34482c107d2307404ac5e306a901de07e836b07a202540ba823100ee1d943b187670e8e1f1404b911702e2274203bc09501fa0f4422f8239009605d47bf93dd02be05fc0168817102601dc27289d082ff08c41b585b702960a3c872874914ca05c619485c91fc5057e0ab88a681fb012c2b38175131600b4518815702be48b45ec918f01f9057e3b486c90f1903f65f7856917e102d61e983d50cf1025e22f828e80ef0dac2db83d10c261904a8887c30f82419c39d87470a820fb49a481e1037a01dc1db80cb20b102560ba8613012a26644c5893b037e216c3c18701237d02560168175012e02d4552817f1472025460f815721fd02d601682450c0627aa025c04b02ea262c016809794622f3c08090df17cd))))) (q (q (q (ReplayFast.packedGroup 6 0x17449c860b126e44fc79f405d816a171c0218075223a010c012805d03f624b202eca750096118402e8926816b010c122409d86e61052025c1b3135e02844d5808f136619d44d8860b01761f1c344804a811f26bc04b892e8097023c4b8404389e6010c4d8892f009626cc4b887990f8e1a244d7808f925e0a4c767923d0295010e047804b12fa023c025809d0562010c49d82f1134e1884230854d1026205c31d80750f321eec3e287c720261a1c344929d0f361bd405083d507a6271430588970a5e0abc05a867d24a65124767852705fa1c9a047c043013a0ac40a3824708fa023c11485bd034a12143cc87c30dd608fc0dd82e105ee1e643e38689220a0d2c00c8978811f069449b808f0baa1f1c0d786890ace48f4319814b124e0bdca24409d8086009404e8927051a24da04ec043004a02743e487c70d120be41a58246813b13cc196809d004a48f4050938512ea076c079409d89e60cb4214404380860094279893900962744196923d270a02740ed89c301e706fc70c404389e6012c4e880750562010c4d28501247a13cc02589d1139a24e414982b1008603cc14e8f8681e7052c4d2897b0b520632047d223126d012e079808f00ea012c0b880a122fa042453a4171814201d4025808f01e616f408485030c3605c4005899e82e3119c0a380250c1e3cfc4e041098c1630ac3ae40f3811e186c0258659125e03cc27f854d0142119c26d89ab028e0754084802481e73cdc2e989ae811f249c04b8978809713cc49c80971399002e30c800a804b2574109896900ea140c012895b0c32118487d876d009641544ac404b848e084c4b4895d00ea140c012895b08c2023c30c90fb0f76176c829907707a21f444ab902d09e6259c842896121ea22b44b18567210e2552012c075042625a44ae850301e6259c01285f10bf23cfc4b240258096023c07984fb1146259c0128517029601d4109896912ba140c17881c1054e0adc4aa80290c360d043ba889702aa25840d080a1a1ea0282079c04b004a145c03a808f12ba084c4b484f30042255c0aa869312a9012e0128517029601d4109896912ba023c4ac84f906764a640aa8793124a025c4b2402580ea084c4b480250096052a012c02501e6258c109896912ba01d428190230fa240b43e986870a4a132c9ad838b0f4a159c3ea86890c66091c17b8965067224ca012c08f004a258c7fc918f029a06a423384f90f6213da012c21312d2257403a850320461f347f687cf0e0e255408c81730fce1fac30d8503048e30ac0f382f50bfe0abc15680251e7103ce1d180f326b5023e03a821312d231fc4b2821312d2085c4b3895d0a0605c43b5808f12ae16bc2e994f7042a3cfa10bc965042625a404b91271249085630589590e222582109c95d03df084c4b2867512ce01d40f7895b0bc248f40a5878912ae130449282930f321f1c3448ecf12a9084e4aa94fd029607bc4ad81230dde37620f7d23d029625740f7895712ca091c03a82078a0a07720f7d2d30cea14541eb923d027a258c08b832d034a0a741238955270a079c98841c3853a1e3a0d9c29d1c8e069612386d90f1506862e581a4829f167c2fe4017a47a005a00cd23d00310136273804c806316dc018414d81e6489209ed18f1ff2085c1d180f30bbe11040f884a700ca4b2a093c44f11ad049630f8578820b117c137403b80760412071c63b0b0d034e1e08be88113084c2ce405580aa0db2043c0570b7101be1dd859280db13842718046805709d40f782f10b4a020a001c00325ae484c9f0802c8007382c6508e5f048600ac21280870936397c01580031ca2049474a814519423ae46e9803d1d1a10c474284c503420d7411b82db00da387c03782071cf64c1c39586dd1a6d021e0158003033e0bb428e406f86c20e12015ce51024a3a540a28ca100063ae46e980e31cbe3a6c165813d0942049c74686b90e5e053c69b802b08423a141d5808700de0f2c95a814c810f034c75c82cb08b2109c1e1839107de0d5c0438089005a0b440f783f5090e11c20a7ceb90842131a0a6ce9d0d5a0a6a09ecdd31d360b2c27741158112106a001cca11cbe000c93282d10365000e72f81151942049474a813d000634da09ec21519d5049672f81c31941000e65081151cbe39440018dd301c607ac73681250d6604f401e86dd1d1a034c38b80328007081c1058e1f0006390208ac1151942397c71682d71ca205341738e6c829b053c65081151cbe0b6c70f82d71ca2081c168814d1ba606ce95e82f124b505360b982bb0299053e65081151cbe0b5c72882db1c3e081c15d915103d6374c0d9814d81c61aea08acca1005a499472f81eb1ba60964032814f029a094c74a8e51022a06cc13586d7086204a2135ca150942128c74d84311d09096625c8ca084a7007401680be846f119c245420384721b9a0e6c0552871043e16c90d68143043c2e18f5507ae028410181cd09c6027c12985e1046e0eba129c203014201b4032839f048a138c31884f30ced080e0508065021e091427985c306fe3ad44568f5523be02749268203003e3dec14f92c928ca092c20c841b04a600b49bd816684a7091c125832d04ed0286087824509e6170c1bf8eb5115a3d54124946525ae02848f1940904064b2498b84390a3a3d544568297065a0e62050c37f0b8622b475a80a10493) (ReplayFast.packedGroup 6 0x1405e82bb0496015c4d3897d021e01f42668f0e821f01d4002814b01e2330a05ec045017904261258e60817b4f840124087835a18ca034c7030c3245fa02bc05708e61c0c0f04057800a3d0c55c82a3008a43cc31484dd041e009489382bb000a2ae487986250c9a13dc38e92071f1e101c98a4045a1e64f843818005049600b428e84808057449c08784f68027178415f400f81d234aa002c00f00d2449c15b82b9065208c401580050b9213fc09480570762004c18f810f09ee0114219841f265e02f2022c6070992066421c932f07f2021a009c2b70572058c1bc83db0282021c1ce84f7096a0fe421c400f8652001428b8e60800b01a410c8317261201a410c86070b463f9c0028085062e003c730813302123962007c069043203d42e48231077a181c2d18fe7000a01fc13680131f460c5c0aa802b09fe10bc22286a509b2011472c84c503ce08b424b84cb09b63fbc00742198e061e4a041c21900421dda034d50b05e200ac135802d09ca09cc4d7802b005a01a41d3845b136618e406789710f9e0cd417c861b05521c1c81e82ef1356077c1378fe5010509ce015802d04e600e41d3832904de20d437b808382c6020a139c02b005a01d41949119000e1cf4137c231087d09ae1948347223108d603a89af1e72273a015c5c9259e0cac01582b124aa0bc400f83a709ee14c4237846d04d6020c11a92b5265e0d1c25f426b86564b3c237846708da007c01480a309ed00ae195801f004f4f840b183fc803f009c00f802a801b3d0c00642678cea44b2114c9a30452269a12cc42d2902142c5664253a7ca10b207ec247034a03f2089c5d1267a044a122c675040502ee12286750472094c0d9870d04721a2c31f80bb0859094e15d802d0365091633a823909a219d47a684f3057608e400386fd036608e414e82bb005a0d64080842d1b2d06c62e08245262606c2122c5750ac649347e2408d8b8e023421184bc847f119c2d18020847710b47234229812e24b2111c08f136504ae0958996843f0a743f742179316025c494421586761aaa0d5c327270a1c4a0bfc2150202449c109817f14fa2b0c5b4417f842a03ec109802d224e05fc08081ab042e4eec8bd90130eda3f9c27f847324a6149c2658443191209c40b2807f082604ec1c34217805a283456189d483573a6c20b8505141e19d40d54215842611cc3bb8da682ff04048938213005a2d6c5048b5f14f63a7c0bf867516c5084e1938e5e8277449c2e088810c21013633a851d04e247547f3937b009a0c9c1ae85a2809b01343039247062e088c22289fa809b0134138802900fe0bc43bb848b02760b8c222863323ce1c7438991c109ee10640e6420f8656287a0fdc1571e2e48b20f3c5d902390766216868b15960c3c0a741859c6e390c0c28d6083af09c48ea41d5a6f60dda0d1cf1f0346052a0dfc4fb008613e2081c18f02aa0d1419781030d162b34a409299037e53bc00341c98c520b7a0dfc68b159a23ac0a741a9838e0e9a0c6cce311ad012e025892a83131884300929c82e306fc018415f9ea246640eb40af9766005e5d0815f176e02bc2ee8551002e13fc45288a90a2a2ea45ca8789170205c45da8851098229d41498799204a1f0c3dd87c50f8e11343b590130d0e1a243cd86f506aa16241078571035d05c600b815f176e14545ca8ba90f122e040008675023e3a642668b8a815f057c5db923d1436005c0af8bb712ea02bc33a8bb524461eec80985151742097c5ca40af82be2edc50d897502e202bc5ca80010dde18b431890c721a905c65da838115d9005e5d4815f176e09f400b86751769005e5d0815f176e005c2828aed220a077453a8117170102be5d48ba12a162edc19d850b02ae3bcc94c87670d9e001c34a818703122e0408c80af1eea13cc846830d0d5d057e5d48ba10a064de4576411187321472087c47300f9042624b8417275501768dd805c81e7087c77b40eb848e0c8c198897c81cf020401690b302923982040c02d1fce3d4428e90b321420bc40af957509b61554040894d1a0902ee28286950d8643da05ac2b100e20e62035c5c7206a1ad418583ae80d300b401240518e3a0144214406780c631a2028c23104ce3cf4a47871d13e219cc0288321068a0cbc0338f9301ba09c408784fb00d6039c0a540679e7a523c38e823113e2099c7d18673068a19b4028832100ce158431283a70aca14dc27d827100d201ae0b2808527c901a6027885704e60312033d48f0462099c79e871d13e219cc0288321068a019c50f81c922a213ec1388fe705be00a431980850da601aa033d48f0cda08c41338f3d0e3a27c4339805106420d1403386250da649bc0348761219e13ec035c85727d2013a033c231064219cc1a284fb00ce0bc40e0863302ca138440f40678ce60d1419792ab270a039c0ec814b00ce01ac867823a80a30d1418b82b905620144035812f022234ac0a584fb059502066ef90c101d60c7202ecb1b0a022c4a025c93700ba24ec02183d70bc2012c2e1837f013a0202025c05d127648f40a580750096010c53a80bb1272421405a87bb0ace0f94809855f231e24b4261929d247205548468431059502ee02e893b0cea047a05ac40d14ea24ec03a90850a7a1f0c3dd83690ed6404c3d190dd125a1e6c2c486d90bcd0176025805d0a0601d202ec0a114ea)) (q (ReplayFast.packedGroup 6 0x5c0028927075a009419381748063005c002893a802f00c400b802b00722634a8589988073010c01c806f0049010e01c8031002e00ac00289a7008600c401589a712fa119c1d382b71366262c1e885bf008a522c4e54045806226cc31d83f3048d00e601c80310056124c4d3403980ea00ac249899b064e3dd4123839b134648f4103814a80631964018803900ea025c022404380863dd402bc4671122168c03e8082808b0094281852312f100e601c8075002e00ac02b899b064e3dd41cd896f0d26055403e804480af0ac41788038808b19641fd4039800e005e04c802b008a001433a8229006201d402b80170b8e00e419382b1223a0a0c05a8175159a0a7403880b9031e131c00a83f1083e0eba01cc02b008a001433a8229006201d42398025015e273c01c897d2212091c09289ca813300ac02280050cea08a4018807508e607b426e8629143e009404c80af8186137a04cc02b008a001433a822908e613740f68629143e00944e7897d05260be414e8ed080af005c2e380570132248c012806f0061026600b8057029601d428285c70ca2080c03dc11b1d4501be05d807480af19d401dc00501f9005e00b803b000a19d4268403b802e00c60028222802f00ec03a8057002e00c403d89cf0526272c22385bf07a218ec2e881130bd2089c3cf8fed27ba055419390ca8063015c239939d00ae0ac4193803b00ea005c239809900de02e40aa93dd0ec61d1c4e2803108f606ec07d83e2813300ac4d3406f8b820b9200bc02b00de005c04c81e8802f117ca5d87670fa6140c39a9007002d02661978283011f0cd45cc406f88be52ec3b387d30a06196423985c1034e408c1728ac680af01d401d845f08e601bc28194bb0ece1f4c0128171075a02bc811805712ed01be012807500de02ec4e7406f88e601bc122803880df01bc2e08005052619d43298e47020e3cbc861820080df01d401d85bf07a20a4c012897d00de1c6417c8354807700ec03dc47309ee0432037c6eb0e760aec0028447246e0fa42c585cf0ba20da45628ac901325142034c44b0ada179202bc005036100ae022867501d600140158037044500ae022867500ea00ac01d90630ece3bcc3c489ce80770014037402b8056186403a8501000a06947b3865e80570114015849b000a273c49d82930076015c0348e6b001b001400640699dd23b9c326862913f5015e00280431cd900ee002893b139e0a4c03a802b099a266402180e4805701d402b802b1de61d9c83180050076446c03c403b805601d488d8069005601d402b8ef30ece418c04b89870b8e195c01d830d00f501e6025892880d3015c03a802b1de61d9c230861920c61c8c03a84cd00f100ee015861900ea141c32f87d50d12015c779876720c61a1c32c849b00d2132c26784cd007601e632c80050256010c037c217130d00ee28e8ea3029601d442b8e5f0c960c341a8834f1c1a057408a8d6f00760ee2034c07524a6052a02bc02b000a023a015c02b13661adc01589b300ae0176002829c80af19a4002892f231a091a015c02b006e126c03a8501000a24ec123828b02aa015c14e805d02e6273c230807d12fa11cc2668521089a01a40ce819f00f218a4037864d064e3b5417c802480df481c03740799afa01e46f1406f800a0a74123828b157218a40f890ac80d303fc77e405d8a3a390a02bc0050f51011600281b2806f001433a81b28057118403a850109d61da43688247005600dc1a2814b1eba25e201bc461048e08d4015c46100ea140427587650ed61bac00285d50056001c01b893b03ba06cc7e38217088606f47ba4037800a0a740d280750a023e1a015c0750a0213347f78074800b0014381802b02aa0ca4022805700ea091c03780bd00ba3dd400384cd08ba08d40348037068e065c0c980d913664a7429080d10ec50366a7d8c3b0f9e0346221874f18ea10e201bc703017a00ac0aa8057000a01bc194805d1eea001c22e8247008a08c42e4904f28b6009415380f50c2a034446782c3006e26b2068c329000a1c0c879805700ea01bc05e805d1eea001c82780250c2a516c153802b02aa117426689b312fa18ec17c818919c218a467640bd80ae1c0c075406f934e268c07680d080bb015c1238075008a1c0c02e89b3135e260c30c8291088e16c4207405d80ae091c03a804500560554381846103c608d40ee898a80af01743818005005a1474194805680bb001419482b104621c0c08880579cc20116194823121e600ac38180050b9213fc838824b0046058482782b103a613c402e819303921b6c14885d50b5a0114a6188930bd2110c0b7843901e601bc7e19465045e0e6c944850117b90116002870320e2008c02e90f309e20a442a6832904960ac40e4904f065e13fc015823102aa17243cf87a70d8a1a241a982f7143e1f8c07d81cf02d20244136812701b20a8a015c703000a015c28e802b017a011403a81050e06001415d824b00ae091c8c187cf0e0e1474118826f00fa1ec41538c530c2a038c4d6924912e104163818057008a02f415d85c90652195c08281a109e60f5c01c83b10dee09bc15c842f0c0e0f6401441058e06001402b802b0a39015e1df832f008a01d43818005017a0aec125805704de0a9c087863918a6197c0f087cd020a266c4b884cd08ba340ca7a410f84de0ca402280750e06) (q (ReplayFast.packedGroup 6 0x9042d1834702ed01068388040818f05f470540718472399474f803b016208e462c82931c8e3cbc15882f100e21e642ac87c7002e1a245d392fd06aa0ba46ec40b38a0a31a2039c0db067d00be0b99151211900ae0178197005501860a38467016100be06c830509b2199433482bb0c52189c0a38607021e0b5c16a812d0162010c239841d038e0f3440a83e10012346423f808500e6031c030810d0a860444089802f1b5602cc6b841139aba364c059c4a9016500be104802f0cfe1a8c6b441119b7e044c6eb410d81620f3440a80850086071c23f8009018e0f84303841d08e60b5c09682d5021a04446ee85431b7e044e0178dca822300f40c08ddd1aba00bc6b4410f9f5e075c8a6410d8c0e0b5c16a812d0162010c239841d038e0f3440a83e1001211fc04280c71ce2399c6e4803d005e386a084d4830336059a082c1791cc1040e0d28e40800b00140df40ff800a076203bc00500ed03f6002834881f300140a840f7800a4f0a07ac005153103ce002918881db0014a1f40eb800a219a073c0052995039600293e681c700149d340db800a2b2a06cc0050ced035e0028b1881ab001456f40d1800a27fa062c0051441030e0028c66817b00144bd40bb800a272205cc005131102d600289cc8163001427c40af800a2992056c00513a102ae0028a5c813300145904097800a2982046c005165d020e0028c3e810300145de407f800a2caa03ec00518f101c60028c5a80df001462b406b800a2cea02ec00515f9015e0028a2e80a7001453b404d800a27a2024c00514ad011600289c28087001427d403b800a0cb201cc157016100c6001908c80432a2c5348021007200c44eb4039800a0cdc7698a8c806300140da402b800a4e4a010ca8b043e29a200bc00505620bc49f0867700ee0a74268800d1c8e037c0a7400d800a19dc0e140078a3a41c42a98005801a0c9c1588021000a2acc19084f7038e051a002c021002e001400384f702fd00160068213001a0c9c00b8031000a00e4081802b00422e5c01d90710e3e12b201dc493001900e6018802b001a0ac40cb851d05e20084006800509ee06aa018c00d064e008415893391f5e06a427b402b801a0c9c015831904cd00ae002800d064e0a741588021273a0bc47d792ef068a00ac0428031070619a425e864904a63902018c00d064e3ebc1a2938500424e7474f871f001a0c9c50f8f6f0436057a015c00d064e0d149c28021273a01241344021801a0c9c15885550392001414e8021001a0c9c7ba80071c6a39740a784cd2901008600682b1064e155405c8f75000a171c88e8021270a051c07b83bd00e2135429881c900560fe420f935f0c4e287c95e82370832131a015c00d05620c9c2aa80b91eea00142e3911d00424e148e0837d0392051c02d829d0d3e01fc04284d50822036c241839f0c65008600682b1064e02e41418005016a040a006c00d0cea00aa006c021001a005c016802b03ea00c4326877708e60f7402b80428063003400b8021005607d43bb8017001a00b4010802b03ea49941ee94ef021100ae74f86fd002e0084006907a80430084015830d0d6900ae01086751cc9008600b802d26f60014010827102ca00ac018803905ee00ec3b98e5f097a108c14e8e35085a163c08d93230e36240a01dc02b0042005c016804c807300c40158017005a00841388165000a1dcc72f8e49097a189c211829d1cc6093c71a85e3023610b2018c02b002e00b4010851d04e2059418881ed0b461934178835d011a04ec00392cd191100ae0108017005a147413894b302ca0034040830d062209ec0f6823f078e377c06e8031097a108c06388c100a5008600280211ab2377c0948f2f04961b8473040218042005c01680e7061a00ac423808502ca00de07b85a28057001414e823a8043005c0168005090209c40b280850ee60a74010864d04b238d2010c005053a003400b802d0cae390409f842c801b005c01684fd001a19d40158021057a00e2015c005002e00ec055802b0072019401b837325ae00b426c80450a3a0f741eb843b03ee0d1c1ce80f9275a00a2022c00d006e005c016802b0072019426c8005007602ac02e92d71e3e013c022864d08fe466c18a89fa808b001401d80ab0b8e00dc01583730cae215c0f6804384963a6a01dc02b001a1dcc25d4039800a02b47bd85c7097500de33a800c8057003433a80218042005c0168346804300342d0805d063e193400b802d000a39047368acd067610b2006c017005a00ac010851d0bc2003400282bd015a0f5c03540218056005c01680050442008411f81ed000e00c432884f7080e11d2018c0070b82171c3278f65191100860158017005a42cc32981d1004100361d48017005a0034015803101ae001496b851d04021784431862f1e86047c81c8e650b2e4e6c444864f26d615740624031800a02b47bd85c709760ecc2f0851c801b00149e880d5277a171c08f85550ef618d41d9800c805700ac00b802d04fa013c00292d7006203740c140319cca3a8c13d90708057005c0168005005619c4336829d0b2a194c186856b1c221a2c0ab842c8057005c002802d1d4639940a48a3b000e07b40c6817e802f00dc00b802b000a24b400b8005125e01d401d8031002e001401c892b05e20ac400280171256012c03c8937034e145c0f940398062) (ReplayFast.packedGroup 6 0x1f1434385250a4e110c02380d91d3e046c63e404788e6011c0589538808f011c23980b11cd9011e0b984488063007c266850902e614943b8874f0136047200fc075008e00c402784d3003e00b2018c04700ea11cc62480b10096413c5b481011b4e4aac39c803080bf397c08d8e60808f2c7c0378abb0eae1eec023804f247a3ccca4a8c68808f01bc03a8abb0b7a18340b98c49292207ec03380a71861004e1eb805f025601f47aa88ad043a0dfc2e190f506fa02840e5804709c60e3424c809f08d608cc051821100260734040808508323de40b1807f0b5201b203fc6270d4a0d1c03c827f13f9011e0238249014a5192036c4e302a5017e095807d1eaa22b410e837f0b8601fc93290f50142072c02f82a5008e042c036946504ae09441d080830396170c02a8117085610bc7bc824b1e3e06e2041c1550e4a015401681e50b9e268ca5189ae80db02847aa88ad043a017c03680b7090a01fc023810b054a072c87a812b24ca03ec03e81bb06fe020c1188055022e106420f8f7904960d9c0b181e700de0e9c1538317058e1a0c82d8b76810702847aa88ad043a017c03680b7080201fc023810b03960f5c1bf84c10103107c213932d06cd01fe2bd88ac80fb124c233837f25920bc425c81290382089415b907900aa199406c406f818602cc03780b500fe01f406c8083005a0204a8f83350fa60f143438527001a110c21e8c7c8107030c03f807d01b2025c74f80fd09d101fe03f80b5018602cc0378083012e055c28a93092a323a6c18b80bf85e202c2041c02d0a3204440308082816702cc073807c816701bc91e80970a0a030a041c29d01b63bf203fc08100fe025c041923d00f9020e03f809701061964037850d01b2003405a802d087a3a8a057c1730b5101fe03f833d015e01f405980bf023619a473640bf8106048c0b980c30a1216a46ea40b3815e01f413e811b1d3d02be03780830a2602d40ab8f5d1e9e1b342c4830681570c44178806981623a7a00ec01d017d018e0318c590166298a02bc0690041013623980ea809302bc027804901ca04843b5809701a21754a61811700ad012602480e502421dac04b80d10baa530c02b85c30dd6013442785670a9206ec407404981ca04843b58fb9012e03442ea80490b5a224c2f380ab0ace4ffc0ef804f2986015c08b804d01c61bca090c71901a2025c20180c481d702c472f40df8cb20336058810e81971a741ca4079a4ba03640b981491d4501a6198833514f1014601c8069126e488c3e38689282e091a01cc0eb0071012ea1893ba807301a401c8051009601e4063c585016254f203cc05102ae46043dd901322f648b40538aa8807301a403c80c706762ac42888038818f2afc03cc07900d202c472f803b018e50d419d8071154a46047de917a80f301a4239807901960cec285919d0ece3f7c42a8853019a1f1c3ea8f4a819b142c19d919d0d0e149429383b50d9e098c3858689069e0d440a280cd04161a3c25582990e1e18648b185f30c1e049c18040cb80f201a403881570a0a03fc34e86c90da21a243b7941902da494c2938143076a032c430886508e6037c24d84ab00420bf4a2440df80e214140ab8aaf1eba008203cc04b00d22afc03c80df14f901e6249807881bf1c24010407980d2012c55f833b1552144c1318aba8097037c0348079155201441878a9508e62aec91187bb2026097c025407980a201a4282807901ff1da43e3857c80f31a2436880df00a201a4239802106663b3c07f814f00f2055c09240eb81d601a206fc06925a600841998467028e014414e80df027e04842828abb23ee29f209fc58f023f047c8a240df88ce02560a3803a80d305444ec814113b601a484280a114e901a64f380df13d601443dd9013027e2774027879b07a616240a889d90282276c0508a750c1614043e286870dea45f43e386890f861dac833881b02ba057c03488b1245214f44f2856709860bdc04a8051027e277402785012049057e226852682bb182c14a856f2385054609f89dd00a24454027414180a204fc4ee90c5009d04fe09f85af13cd04fe02789e701be27ac32287c30ed640b428a8021027e27948c7856728ae274a09fc9e70ba2274c216944f059e530c221838b148e276206fc9df01be277401082150c3604fc4f285d7082e405a09fc0210c361afc4f38a750c1651ca08fd00d26d103ae199802080a30084028833114e1014602887150d020d92028c68b06a100d69f282cb24264d5402840278a0a07e200fc01f004d00ae334859b023e181c18d8043016203cc01d83ff0b86102c01a802b0c6603acaac923d26f5047e0a38665053a02c40e085a3074e010c0028ac1218218a408f413b828e071c0584133805a0012096c0030dc63a6a081c17327c202c4063812d059613647978102825b02c4096840903d60bb4087412d82e614742d482ed03d5031e0b98003006235b465e8e6d01ba031c74d84090a3a44dc334863082573d5c05040b786fe08f405b8490824f0cf4091850903164082092c1230a12061a08fc495127e0dd420282eb1a5504566fd8e3702f63582089d4610b3e036c3459111253904461a2904f0059007e192801e821b0c940124071936603640388ab7021a00b41928e64821f036474f410d81b20432017c003005e3282086ca491cca3a7c02080b108ce)))) (q (q (ReplayFast.packedGroup 6 0xa7491e800b085a15647208e35065e02c404a93ad00120f32008c011247a00142f082470a0a055c14e8015003e391c6fd8e410036390a008c00b053a48f400285e1048e0044053804f14e652040ab801f040637ec7208699061a01e400dc02b0b9900460028b14801f045c0084009801e5274004925c8023003c8278659001600442f0867309fe48f40278049261216bc00c9025088e28141cd801b145100462f08173008639b4199800b0ce6004400e81eb01ba454412a401d82e6009c00e86ae804f03bc06e9395038a00ca008cb37166a01ac0138b30801f002c002800f006a0554014904f0bc2004433984ff006e00e404c8b1509122be201cc03915d2047c06b40398072017422390050aad00e6013811f15c500de56c80d515ae009c568401f853a007a014c29d0052003a01ac00f23260a74014c173003f38d400ac00b01b60a4c028400fa21a00140058031001e00548c9831f063a0a742d082b900aa076c35e89ed1d66274c99489f8802b17840aa910d000a1964005867309fe397c00a804924461eec809851513ea4a6c4f94011a21a446415c8376801f44340a38faf229a413c138805b0b361684045802906c204ec04e9414800b00149ae8445053a0044005803727c248f4352800f009e029c01c81350cd2199c78f810504ba1152007c005053a00dc9f086a5247a4d7422282890016175432c800f232600e4083801f0091003e01a8005088a004414e803727c212e400586690cce011c01f800f1cbd00fe083825b021100d6002829d006e4f84352923d002208c49ae84450016052c01c86690cce011c01a8321020e097442b8455007e010a01ac2b706120ae426c8377008600d201cd3e1232600e40838086807f052c9f080390cd2199c0d183c9041a04d402c80bf10ad00e60768d01057204ba01bd23d000a0044222829d00164d5401b86690cce0c3418b87610072011c01f93e5009d011e9ae829d0982480201fc85701a6000201cc23101d2010c2e581d51a964dec0ca8cd7238900de0028011053a00e412e925d0cca173401b939480730014008829d04620c6c15c925d0cca0754018c0431cbd00160058291000900560b081630052010c058837708d2051c09940098cca0c44189847f0b461074004846b00b610441bb802a802703b40a383cd020500160088013000a0054334824d036e007613894b2802b001400993ed24ba0c3471a4005802605cc008915100620074333820d015e029c00a8e41007e001418c8039075d00fe1f88042800b010c1e484011bf2001201cc3ff008500760b9801d030900c600886690cca004c0b99151003a04547bb80ef272a475472083af008602c420292c8803b4c2409a813700ca0072009c01300161754005801f020e38d200fd223035e1f1c2b38689202a18ca009c659247a0122008c00b00220a4472381ff00264284034401383fe002c0008630802345cca4e400b8022002c0b980d900c601ec74f4011801605cc008806f023a004c00f8157007200c4053864518621eec28786cb1eb900e60058011003e055c0378173023a004c28280ff0d9205ac0b680fb012200e4199953a8073002c08d84ad00f1007e0378011001605cc08e80750666141408f805f2a7607bc19280048027002c008801f0666031a005c013247a004400f806f0016161460e8503096d002e00584930016004c01689cf005a009426d803f005a119c01c806e807f004403785810b0616ec2da8031007e011c28191450d3a1eec3e690130456196a01cc60f00ea004403785030c821eec79990232982487a009c013023a002c0319309065e007c51b846709fe053452d94ef02320bc442482a70716198c4fe4013823a002c037801101fe1a2400f8a3708ce051c50685f513f9002e03780110096013c51f85010026002c5314013809628fc027814b00de00442808461107220f400f8a370c6e445407f869d145a1bb43b780130a4a149c52a84cf0b6a182c84287bb2026045c275879b007205640ad859107a6549c08e84510c421d04297867a809748f402589cf005a0364732832500ed012e011801109e201bc0058023002213c4037808f0195011e00f8c1d17e2004c638403f803e011c5a64011807e29145d18011068a01343e38689162e012c82795351569012e01f8066802331645d18011184e188458b94890f9a1a04026403f989201340088ba30f763ccc2968c5902e616a43e38689184e142409194491d9e0bdc144803e80232e8c00f806f0022119c0368a45028e2d7c30782f9009654b43e3406d803e00442338147086d019e21b8a448097007c008806f210a190462785bb0095013600f801100de42147d28c4f0097004c5ef40479686004c5b7403180de16d4643801318b9007e025923d0096011c0aa8031148a27f4018847300de007c68887c70d12431451f9309065e2fb41a7811d13ce0be41c9404b81b211cc034404780ce011c91e810e808f01bc02395110062007c23989fd145a344445587bb0de2404c94e9179276e28fc27f8063079e1784260813d023a279c1f38a5a808f11cc58b80b100de183432187bb1e66011c62c865d1745011e0188a45068a50947364031809a019c00f80470a0a13fc018812d135d00c600f804b008e141401882a1184d019e23980b08097011c0b98062808f01bc00f860d0c86) (ReplayFast.packedGroup 5 0x2432c80d90002001c186833b1ce50006004865901b23a7c058800108fa168c0074001802200b4004865901b218c418292fd001e000423982bb02e636b46ec830d0aee0cd473940118012196406c80011d3e0f6c0584009800a003c00480d9015500260078009000a036407b815522e10026002801101b201042d786450f8e1a243dd901302aa01c494e8b9d08060022008c00f09a60074002830d0021007600281908003003c9748001000a03643184001a38e003c0f680011d3d003e002800e802f005c01d401b8016006400282470366007400d897d1cca024c086401b803a006400d81b2803b00640d98231003a172c00f8f970175007e00280ad019e1f3c38380bd003206cc1238871249201140e98024803b001405680cf0fa21dac12382910baa03e405c85e9088e01d200dc0c9021a399200bc0170205000600080d88027004c00d820d0036454401480270086008400f9213003645440038075003a16a4252930903f9009e01380298162004a013c01b08ce2312010c49507f2006446b401f800e04c400ec005068d006e003800501b20ad200cc00501b1005613280b100860fdc20380a5259214742f080888007000c6b68cbd1cd90036003800501b2087c0044007801600540028007141e003451180931401005600685af000e00543078a0323224e8200ac00d000a0364732804f0ba616bc00394b111661f0c3dd876b1e664e8450a80df2aea4284121856724ee4b248a390f924de0dfc5084007800e004e002810e800f0184002800680230364739400d81ca031400580a900910026002800900320034009800900320014005801514f2015c01094a70022183415882f114d90056002800b01b2080a009c0090032001400a801300ed00560048019000a023400a80528033413c35e40158026001411c800c80271af400280090016413c0118eb701b2080c537401194ce0b340104009848e00140168009001f03647324009800a0c9403b8325000a0034005832f064a488c3dd87c71e661a244a193f7004100160028011053a0024088824680130014004800f00220cbc12380431cbe005445b802f0031003e008800f0539004691e8011001200140218013065e091c0018e5f0df2006600286590016012400c855923ee10b419289ec8027002400880430cb2002c98480130092003cabe8050802707ac07880128023004400ac30d001200c2008c1550012002c021800f01ea4c240898e408013001432c8247247a178426083d7053a002406b8049013201cc06d850502ae390471a8e43003637ea004c5e1098200141eb800b00120044345855906662ba2004c5e10982)) (q (ReplayFast.packedGroup 2 0x364303863109ce0b84004907a801b001c00284670199001e00383a68013000c0b9800f04c20032003c003056200b2002d23d000700040098005001200443348003000d004606c80099d3e0016000800901e64544003800f000a03640bb8309074d002600c80050002001c83d8013001e005400b4001801e) (q (ReplayFast.packedGroup 1 0x36474f8043000e0b5c16a85ab20f6101c200877b01823a4c723862b089a04e47088dd91c463a646d68475007a081407040078002000c0168007000a) (ReplayFast.packedGroup 0 0x1b0016000c0068023000a00b415d8001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33390 : (runProg 6 (evenMask 217) (s33390,get4 s33390 0) p33390).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4063 := (m.poolC true [14, 26] [2] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h64 h78 h80 h87 h91 h93 h96 h103 h109 h112 h120 h122 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u29 := (R u93 Z1447 93)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have good : Claims4 f s33390 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4026 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z978 4),(R Z4936 u87 87),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1965,(R Z5763 u109 109),Z1965,Z1965⟩,⟨(R u57 Z2929 57),(R (R Z7298 u16 16) u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4250 u87 87),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1151,Z5087,Z1151,Z1151⟩,⟨Z2166,(R Z6026 u64 64),Z2166,Z2166⟩,⟨Z3331,(R (R Z7468 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z459,(R Z4719 u120 120),Z459,Z459⟩,⟨(R Z1418 u60 60),(R (R Z5269 u87 87) u109 109),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2402,(R Z6670 u64 64),Z2402,Z2402⟩,⟨Z3570,(R Z7691 u30 30),Z3570,Z3570⟩⟩,⟨⟨Z722,(R Z4840 u78 78),Z722,Z722⟩,⟨Z1760,(R Z5448 u91 91),Z1760,Z1760⟩,⟨(R u53 Z2721 53),(R Z6981 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4056 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R Z4964 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2010 103),(R (R Z5789 u109 109) u112 112),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u57 Z3015 57),(R (R Z7409 u16 16) u80 80),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z258,(R Z4334 u91 91),Z258,Z258⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),Z5152,(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨Z2196,(R (R Z6234 u16 16) u80 80),Z2196,Z2196⟩,⟨Z3378,(R (R Z7486 u16 16) u80 80),Z3378,Z3378⟩⟩,⟨⟨Z509,(R Z4750 u78 78),Z509,Z509⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5296 u87 87) u112 112),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6767,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3629,(R Z7819 u46 46),Z3629,Z3629⟩⟩,⟨⟨(R Z752 u80 80),(R Z4871 u78 78),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1805,(R (R Z5482 u91 91) u109 109),Z1805,Z1805⟩,⟨(R u117 Z2745 117),(R (R Z7075 u16 16) u80 80),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4114,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1099,Z5028,Z1099,Z1099⟩,⟨(R u103 Z2029 103),(R Z5813 u120 120),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7430 u16 16) u46 46) u80 80),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z334,(R Z4498 u120 120),Z334,Z334⟩,⟨(R Z1310 u30 30),(R Z5179 u120 120),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2236 u123 123),Z6350,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3446,(R Z7577 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4772 u78 78) u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1572,(R Z5356 u112 112),Z1572,Z1572⟩,⟨Z2585,(R Z6796 u30 30),Z2585,Z2585⟩,Z3691⟩,⟨⟨Z885,(R (R Z4890 u78 78) u120 120),Z885,Z885⟩,⟨(R u68 Z1854 68),(R Z5508 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2784 117),(R (R Z7189 u16 16) u80 80),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4185,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1119,(R Z5052 u120 120),Z1119,Z1119⟩,⟨(R u57 Z2095 57),(R (R Z5843 u112 112) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3235 u64 64),(R (R (R Z7450 u16 16) u30 30) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4656 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1338 u122 122),(R Z5207 u87 87),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u124 Z2282 124),Z6497,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3503,(R Z7647 u30 30),Z3503,Z3503⟩⟩,⟨⟨(R u93 Z637 93),(R Z4793 u78 78),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u65 Z1694 65),(R Z5395 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u123 123),(R (R Z6934 u16 16) u80 80),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3735⟩,⟨⟨Z922,(R Z4914 u112 112),Z922,Z922⟩,⟨Z1924,(R Z5686 u109 109),Z1924,Z1924⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7228 u30 30),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩,(R Z3980 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4034 u78 78) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R Z4944 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1969,(R Z5768 u112 112),Z1969,Z1969⟩,⟨(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R Z7302 u16 16) u80 80),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z214 65),Z4266,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1182,(R Z5096 u91 91),Z1182,Z1182⟩,⟨Z2173,(R (R Z6110 u16 16) u80 80),Z2173,Z2173⟩,⟨Z3339,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z466,(R (R Z4734 u78 78) u87 87),Z466,Z466⟩,⟨(R u93 Z1474 93),(R (R Z5277 u87 87) u109 109),(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨Z2408,(R Z6694 u46 46),Z2408,Z2408⟩,⟨Z3577,(R Z7727 u46 46),Z3577,Z3577⟩⟩,⟨⟨(R Z729 u16 16),(R Z4847 u78 78),(R Z729 u16 16),(R Z729 u16 16)⟩,⟨Z1764,(R (R Z5466 u91 91) u112 112),Z1764,Z1764⟩,⟨(R u53 Z2728 53),(R Z7008 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4063 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),(R Z4994 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u103 Z2014 103),(R Z5794 u109 109),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u124 Z3097 124),(R (R Z7414 u16 16) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4347 u91 91),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1239 57),(R Z5158 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2212,(R (R Z6302 u16 16) u80 80),Z2212,Z2212⟩,⟨Z3386,(R Z7502 u30 30),Z3386,Z3386⟩⟩,⟨⟨Z523,(R Z4756 u78 78),Z523,Z523⟩,⟨(R u93 Z1535 93),(R Z5306 u87 87),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6782 u16 16) u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3641,(R (R Z7839 u46 46) u64 64),Z3641,Z3641⟩⟩,⟨⟨(R Z756 u80 80),(R (R (R Z4876 u78 78) u109 109) u112 112),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u4 Z1825 4),(R (R Z5488 u91 91) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R (R u117 Z2752 117) u125 125),(R (R Z7079 u16 16) u80 80),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4122 u87 87),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1103,(R Z5035 u109 109),Z1103,Z1103⟩,⟨Z2045,(R (R (R Z5819 u109 109) u112 112) u120 120),Z2045,Z2045⟩,⟨Z3198,(R (R (R Z7434 u16 16) u30 30) u80 80),Z3198,Z3198⟩⟩,⟨⟨(R u4 Z346 4),Z4566,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1315,Z5186,Z1315,Z1315⟩,⟨(R Z2241 u123 123),Z6394,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3458,(R Z7594 u30 30),Z3458,Z3458⟩⟩,⟨⟨(R u68 Z580 68),(R (R (R Z4777 u78 78) u87 87) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1611 32),(R Z5374 u109 109),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2608 u122 122),(R Z6829 u30 30),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3712⟩,⟨⟨Z895,(R Z4896 u78 78),Z895,Z895⟩,⟨(R u68 Z1862 68),Z5667,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2788 117),(R (R Z7193 u16 16) u80 80),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4194 u87 87) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1124,(R (R Z5058 u87 87) u91 91),Z1124,Z1124⟩,⟨(R u121 Z2117 121),(R (R Z5849 u112 112) u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3247,(R (R Z7455 u16 16) u80 80),Z3247,Z3247⟩⟩,⟨⟨(R u65 Z418 65),(R Z4672 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1347,(R (R (R Z5214 u87 87) u91 91) u109 109),Z1347,Z1347⟩,⟨(R Z2316 u46 46),(R Z6562 u30 30),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3530,(R Z7656 u46 46),Z3530,Z3530⟩⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R Z4798 u78 78),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1712,(R (R Z5399 u112 112) u120 120),Z1712,Z1712⟩,⟨Z2667,(R (R Z6938 u16 16) u80 80),Z2667,Z2667⟩,Z3741⟩,⟨⟨Z938,Z4919,Z938,Z938⟩,⟨(R Z1945 u46 46),Z5693,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2883 u64 64),Z7242,(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z3986 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4044 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z999 68),(R Z4954 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1973,(R Z5773 u112 112),Z1973,Z1973⟩,⟨(R u57 Z2954 57),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z228,Z4290,Z228,Z228⟩,⟨(R u32 Z1191 32),Z5128,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R Z2183 u122 122),Z6142,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3353,(R (R Z7477 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R Z487 u78 78),(R Z4741 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u93 Z1479 93),(R Z5283 u87 87),(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2417,(R (R Z6716 u16 16) u80 80),Z2417,Z2417⟩,⟨Z3613,(R (R Z7762 u30 30) u64 64),Z3613,Z3613⟩⟩,⟨⟨Z744,(R (R Z4861 u78 78) u112 112),Z744,Z744⟩,⟨(R Z1787 u39 39),(R (R Z5473 u91 91) u109 109),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2735 53),(R (R Z7053 u16 16) u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4088,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u93 Z1058 93) 117),Z5001,(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨(R u103 Z2021 103),(R (R Z5798 u112 112) u120 120),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨Z302,(R (R Z4355 u91 91) u120 120),Z302,Z302⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5165 u109 109) u112 112),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2219,(R (R Z6318 u16 16) u80 80),Z2219,Z2219⟩,⟨Z3418,(R Z7511 u64 64),Z3418,Z3418⟩⟩,⟨⟨Z541,(R (R Z4761 u78 78) u112 112),Z541,Z541⟩,⟨(R u32 Z1558 32),(R Z5315 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6786 u16 16) u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3647⟩,⟨⟨(R u65 Z845 65),(R (R Z4881 u78 78) u109 109),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1833 4),(R (R Z5493 u91 91) u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2756 53),(R Z7091 u46 46),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4150,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1108,(R Z5040 u112 112),Z1108,Z1108⟩,⟨(R Z2053 u39 39),(R Z5827 u109 109),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R (R Z3205 u122 122) u125 125),(R (R (R Z7440 u16 16) u46 46) u80 80),(R (R Z3205 u122 122) u125 125),(R (R Z3205 u122 122) u125 125)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4596 u112 112),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1320,(R Z5196 u87 87),Z1320,Z1320⟩,⟨Z2249,Z6449,Z2249,Z2249⟩,⟨Z3467,(R Z7633 u30 30),Z3467,Z3467⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4782 u78 78) u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z5382 u109 109),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2613,(R (R Z6886 u16 16) u80 80),Z2613,Z2613⟩,Z3721⟩,⟨⟨Z903,(R Z4903 u78 78),Z903,Z903⟩,⟨(R u53 Z1879 53),(R Z5672 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2807 53),(R (R Z7197 u16 16) u80 80),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4218 u87 87),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1128,(R (R Z5065 u87 87) u109 109),Z1128,Z1128⟩,⟨(R Z2131 u109 109),(R Z5859 u120 120),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3260 u123 123) u125 125),(R (R Z7459 u16 16) u80 80),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4690,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1364,(R (R Z5220 u87 87) u91 91),Z1364,Z1364⟩,⟨Z2321,(R Z6626 u64 64),Z2321,Z2321⟩,⟨Z3538,Z7665,Z3538,Z3538⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z4805 u78 78) u91 91) u109 109),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1736,Z5407,Z1736,Z1736⟩,⟨(R Z2690 u60 60),(R (R Z6944 u16 16) u80 80),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3760⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R Z4925 u87 87),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1952,(R Z5704 u120 120),Z1952,Z1952⟩,⟨(R u57 Z2917 57),Z7259,(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z3992 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4048 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R (R Z4959 u91 91) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2005 103),Z5782,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u57 Z3011 57),(R (R (R Z7401 u16 16) u30 30) u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z250,Z4307,Z250,Z250⟩,⟨Z1205,Z5136,Z1205,Z1205⟩,⟨(R Z2188 u122 122),Z6214,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3372,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z493,(R Z4745 u78 78),Z493,Z493⟩,⟨(R u93 Z1487 93),(R (R Z5290 u87 87) u109 109),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2446,Z6734,Z2446,Z2446⟩,⟨Z3617,Z7803,Z3617,Z3617⟩⟩,⟨⟨Z748,(R Z4867 u78 78),Z748,Z748⟩,⟨(R u103 Z1796 103),(R (R Z5477 u91 91) u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2740 117),(R (R Z7071 u16 16) u80 80),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4105 u120 120),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,Z5020,Z1076,Z1076⟩,⟨(R u103 Z2025 103),Z5806,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7426 u16 16) u80 80),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u103 Z311 103),(R Z4367 u91 91),(R u103 Z311 103),(R u103 Z311 103)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5172 u112 112),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2226,(R (R (R Z6334 u16 16) u46 46) u80 80),Z2226,Z2226⟩,⟨Z3427,Z7567,Z3427,Z3427⟩⟩,⟨⟨Z546,(R Z4766 u78 78),Z546,Z546⟩,⟨(R u32 Z1562 32),(R (R Z5323 u91 91) u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2560,(R (R Z6790 u16 16) u80 80),Z2560,Z2560⟩,Z3674⟩,⟨⟨Z859,(R (R (R Z4885 u78 78) u112 112) u120 120),Z859,Z859⟩,⟨(R u4 Z1838 4),(R (R Z5499 u91 91) u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2760 53),(R Z7124 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4174 u120 120),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1115,Z5046,Z1115,Z1115⟩,⟨(R (R Z2082 u112 112) u120 120),(R (R Z5834 u109 109) u120 120),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨Z3211,(R (R (R Z7444 u16 16) u30 30) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4624 u109 109) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1328,(R (R Z5201 u87 87) u112 112),Z1328,Z1328⟩,⟨(R Z2268 u60 60),(R Z6478 u46 46),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3493,(R Z7642 u64 64),Z3493,Z3493⟩⟩,⟨⟨Z606,(R Z4789 u78 78),Z606,Z606⟩,⟨(R u1 Z1663 1),Z5389,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2639,(R Z6916 u64 64),Z2639,Z2639⟩,Z3729⟩,⟨⟨Z914,Z4909,Z914,Z914⟩,⟨(R u117 Z1903 117),Z5679,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2819 53),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z3974 u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4236 u87 87),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1136,(R Z5072 u87 87),Z1136,Z1136⟩,⟨(R Z2159 u46 46),(R Z5871 u120 120),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3317,(R (R Z7463 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z436,Z4708,Z436,Z436⟩,⟨(R u32 Z1395 32),(R (R Z5251 u87 87) u112 112),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),Z6646,(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3564,Z7676,Z3564,Z3564⟩⟩,⟨⟨Z718,(R (R (R Z4809 u78 78) u91 91) u120 120),Z718,Z718⟩,⟨Z1746,Z5417,Z1746,Z1746⟩,⟨(R u124 Z2701 124),(R Z6972 u30 30),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3775⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z4931 u87 87),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1961,(R Z5757 u120 120),Z1961,Z1961⟩,⟨(R u57 Z2921 57),(R (R Z7294 u16 16) u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4016 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4028 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z980 4),(R Z4937 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1966,(R (R Z5764 u109 109) u120 120),Z1966,Z1966⟩,⟨(R u121 Z2942 121),(R (R Z7299 u16 16) u80 80),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4252 u87 87),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1152,(R Z5092 u91 91),Z1152,Z1152⟩,⟨Z2167,(R (R Z6042 u16 16) u80 80),Z2167,Z2167⟩,⟨Z3333,(R (R Z7469 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z461,(R Z4720 u120 120),Z461,Z461⟩,⟨(R u124 Z1435 124),(R (R Z5270 u87 87) u112 112),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2404,Z6677,Z2404,Z2404⟩,⟨Z3572,Z7699,Z3572,Z3572⟩⟩,⟨⟨Z723,(R (R Z4841 u78 78) u109 109),Z723,Z723⟩,⟨Z1761,(R (R Z5450 u91 91) u120 120),Z1761,Z1761⟩,⟨(R u53 Z2724 53),(R Z6988 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4058,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),(R Z4965 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2011 103),(R Z5790 u109 109),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R Z3024 u60 60),(R (R (R Z7410 u16 16) u64 64) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z264,(R (R Z4342 u91 91) u112 112),Z264,Z264⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5153 u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨Z2198,Z6250,Z2198,Z2198⟩,⟨Z3382,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z512,(R (R Z4751 u78 78) u87 87),Z512,Z512⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5297 u87 87) u112 112),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2476 u16 16) u46 46),(R (R Z6779 u16 16) u80 80),(R (R Z2476 u16 16) u46 46),(R (R Z2476 u16 16) u46 46)⟩,⟨Z3633,(R (R Z7829 u46 46) u64 64),Z3633,Z3633⟩⟩,⟨⟨(R Z753 u80 80),(R (R Z4872 u78 78) u120 120),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u103 Z1808 103),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u117 Z2747 117),(R (R Z7076 u16 16) u80 80),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4116,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1100 u30 30),(R (R Z5029 u109 109) u112 112),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2030,Z5816,Z2030,Z2030⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7431 u16 16) u80 80),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4506,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1311 u30 30),Z5181,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨(R Z2238 u123 123),Z6354,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3451,Z7582,Z3451,Z3451⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4774 u78 78) u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1573,(R Z5359 u120 120),Z1573,Z1573⟩,⟨Z2599,(R Z6819 u30 30),Z2599,Z2599⟩,Z3692⟩,⟨⟨Z887,(R Z4892 u78 78),Z887,Z887⟩,⟨(R u68 Z1857 68),Z5663,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2785 117),(R (R Z7190 u16 16) u80 80),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4186,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1120,(R Z5053 u120 120),Z1120,Z1120⟩,⟨(R u57 Z2100 57),(R Z5845 u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3237,(R (R (R Z7451 u16 16) u30 30) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4660 u112 112) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1339 u122 122),(R (R Z5210 u87 87) u91 91),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u124 Z2284 124),Z6522,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3505,(R Z7649 u30 30),Z3505,Z3505⟩⟩,⟨⟨(R u93 Z639 93),(R Z4794 u78 78),(R u93 Z639 93),(R u93 Z639 93)⟩,⟨(R u65 Z1700 65),(R Z5396 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2663 u123 123),(R (R Z6935 u16 16) u80 80),(R Z2663 u123 123),(R Z2663 u123 123)⟩,Z3737⟩,⟨⟨Z924,Z4915,Z924,Z924⟩,⟨Z1931,(R Z5687 u112 112),Z1931,Z1931⟩,⟨Z2878,Z7233,Z2878,Z2878⟩,(R (R Z3982 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4035 u78 78) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R Z4945 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1970,(R Z5769 u112 112),Z1970,Z1970⟩,⟨(R u57 Z2951 57),(R (R (R Z7303 u16 16) u46 46) u80 80),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z218 65),Z4267,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1184 32),(R (R Z5098 u91 91) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2175,Z6121,Z2175,Z2175⟩,⟨Z3341,(R (R Z7474 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨Z470,(R Z4735 u78 78),Z470,Z470⟩,⟨(R u93 Z1475 93),(R (R Z5278 u87 87) u112 112),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2411,(R (R Z6697 u46 46) u64 64),Z2411,Z2411⟩,⟨Z3579,(R Z7728 u46 46),Z3579,Z3579⟩⟩,⟨⟨(R Z730 u16 16),(R Z4848 u78 78),(R Z730 u16 16),(R Z730 u16 16)⟩,⟨Z1765,(R Z5467 u91 91),Z1765,Z1765⟩,⟨(R u53 Z2729 53),(R Z7018 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4064 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1036 53),(R Z4995 u112 112),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 Z2016 103),(R Z5795 u109 109),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z3098 124),(R (R Z7417 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4350 u91 91),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1244 57),Z5159,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2215,(R (R Z6306 u16 16) u80 80),Z2215,Z2215⟩,⟨Z3413,Z7504,Z3413,Z3413⟩⟩,⟨⟨Z526,(R Z4758 u78 78),Z526,Z526⟩,⟨Z1544,(R (R Z5308 u87 87) u120 120),Z1544,Z1544⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z6783 u16 16) u30 30) u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3642,(R (R Z7845 u46 46) u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4877 u78 78) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1827 4),(R (R Z5489 u91 91) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2753,(R (R Z7080 u16 16) u80 80),Z2753,Z2753⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4124 u87 87),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1104,(R Z5036 u112 112),Z1104,Z1104⟩,⟨Z2047,(R (R Z5821 u109 109) u112 112),Z2047,Z2047⟩,⟨Z3199,(R (R Z7435 u16 16) u80 80),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z347 4),(R Z4574 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1316,(R Z5188 u120 120),Z1316,Z1316⟩,⟨Z2242,(R Z6398 u64 64),Z2242,Z2242⟩,⟨Z3460,Z7599,Z3460,Z3460⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4778 u78 78) u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),(R Z5375 u112 112),(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,⟨Z2609,(R Z6845 u30 30),Z2609,Z2609⟩,Z3713⟩,⟨⟨Z897,(R Z4897 u78 78),Z897,Z897⟩,⟨(R u68 Z1863 68),(R Z5668 u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2789 117),(R (R Z7194 u16 16) u80 80),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4196 u87 87) u91 91),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,(R Z5061 u87 87),Z1125,Z1125⟩,⟨(R u121 Z2119 121),(R Z5852 u112 112),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3257,(R (R Z7456 u16 16) u80 80),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z421 65),Z4676,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1349,(R (R (R Z5215 u87 87) u91 91) u112 112),Z1349,Z1349⟩,⟨(R Z2318 u46 46),(R (R Z6566 u30 30) u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3531,(R Z7659 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4801 u78 78) u91 91),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1729,(R Z5401 u112 112),Z1729,Z1729⟩,⟨Z2672,(R (R Z6940 u16 16) u80 80),Z2672,Z2672⟩,Z3756⟩,⟨⟨Z940,Z4920,Z940,Z940⟩,⟨(R Z1948 u46 46),Z5697,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2884 u64 64),(R Z7244 u46 46),(R Z2884 u64 64),(R Z2884 u64 64)⟩,(R Z3987 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4045 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1002 68),(R Z4956 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1974,(R Z5775 u120 120),Z1974,Z1974⟩,⟨(R u57 Z2955 57),(R Z7342 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z242,(R Z4298 u120 120),Z242,Z242⟩,⟨(R u32 Z1197 32),Z5129,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2185 u122 122),(R (R Z6174 u16 16) u80 80),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3355,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R Z488 u78 78),(R Z4742 u78 78),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u93 Z1481 93),(R Z5284 u87 87),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2420,(R Z6727 u46 46),Z2420,Z2420⟩,⟨Z3614,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3614,Z3614⟩⟩,⟨⟨Z745,(R Z4862 u78 78),Z745,Z745⟩,⟨(R Z1788 u39 39),(R (R Z5474 u91 91) u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2736 53),(R (R Z7068 u16 16) u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4092 u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1059 117),(R Z5013 u109 109),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u103 Z2022 103),(R Z5800 u112 112),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R (R Z7423 u16 16) u80 80),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z303 u39 39),(R (R Z4356 u91 91) u120 120),(R Z303 u39 39),(R Z303 u39 39)⟩,⟨(R u121 Z1270 121),(R Z5166 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,(R (R Z6322 u16 16) u80 80),Z2220,Z2220⟩,⟨Z3422,Z7520,Z3422,Z3422⟩⟩,⟨⟨(R Z543 u91 91),(R Z4762 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u32 Z1559 32),(R Z5318 u91 91),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6787 u16 16) u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3651⟩,⟨⟨(R u65 Z849 65),(R (R Z4882 u78 78) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1834 4),(R (R Z5495 u91 91) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2757 53),(R Z7108 u30 30),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3856⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4157 u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1110,(R Z5041 u112 112),Z1110,Z1110⟩,⟨(R Z2055 u39 39),(R (R Z5828 u109 109) u120 120),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R (R Z3206 u122 122) u125 125),(R (R Z7441 u16 16) u80 80),(R (R Z3206 u122 122) u125 125),(R (R Z3206 u122 122) u125 125)⟩⟩,⟨⟨(R u68 Z367 68),Z4602,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1322,(R Z5198 u87 87),Z1322,Z1322⟩,⟨Z2255,Z6450,Z2255,Z2255⟩,⟨Z3488,Z7634,Z3488,Z3488⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4783 u78 78) u87 87),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z5383 u112 112),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2623,(R (R Z6902 u16 16) u80 80),Z2623,Z2623⟩,Z3725⟩,⟨⟨Z908,(R Z4904 u87 87),Z908,Z908⟩,⟨(R u53 Z1888 53),(R Z5673 u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2808 53),(R (R (R Z7198 u16 16) u46 46) u80 80),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3885⟩⟩,⟨⟨⟨Z175,(R (R Z4226 u87 87) u112 112),Z175,Z175⟩,⟨Z1130,(R (R Z5066 u87 87) u112 112),Z1130,Z1130⟩,⟨Z2136,(R Z5864 u120 120),Z2136,Z2136⟩,⟨(R (R Z3263 u123 123) u125 125),(R (R (R Z7460 u16 16) u64 64) u80 80),(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z428 65),Z4692,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1366,(R (R Z5221 u87 87) u91 91),Z1366,Z1366⟩,⟨Z2391,Z6634,Z2391,Z2391⟩,⟨Z3540,(R Z7666 u64 64),Z3540,Z3540⟩⟩,⟨⟨Z705,(R (R (R Z4806 u78 78) u91 91) u112 112),Z705,Z705⟩,⟨Z1738,(R Z5408 u120 120),Z1738,Z1738⟩,⟨(R Z2691 u60 60),(R (R (R Z6945 u16 16) u64 64) u80 80),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3761⟩,⟨⟨(R Z966 u87 87),(R Z4928 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1954,Z5707,Z1954,Z1954⟩,⟨(R u57 Z2918 57),Z7262,(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4004 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4051,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R Z4960 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2007 103),(R Z5784 u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u57 Z3012 57),(R (R Z7402 u16 16) u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z251,Z4310,Z251,Z251⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5149 u109 109),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2189,(R Z6218 u46 46),Z2189,Z2189⟩,⟨Z3373,(R (R (R Z7483 u16 16) u46 46) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z499,(R Z4746 u78 78),Z499,Z499⟩,⟨(R (R u93 Z1495 93) u125 125),(R (R Z5291 u87 87) u109 109),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u103 Z2447 103),(R Z6738 u30 30),(R u103 Z2447 103),(R u103 Z2447 103)⟩,⟨Z3618,Z7806,Z3618,Z3618⟩⟩,⟨⟨Z749,(R (R Z4868 u78 78) u109 109),Z749,Z749⟩,⟨(R u103 Z1797 103),(R Z5479 u91 91),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2741 117),(R (R (R Z7072 u16 16) u30 30) u80 80),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4106 u120 120),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1079,(R Z5021 u109 109),Z1079,Z1079⟩,⟨(R u103 Z2026 103),(R Z5807 u120 120),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7427 u16 16) u80 80),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u103 Z316 103),(R Z4368 u91 91),(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1288,(R (R Z5174 u112 112) u120 120),Z1288,Z1288⟩,⟨Z2228,(R (R Z6338 u16 16) u80 80),Z2228,Z2228⟩,⟨Z3428,(R Z7568 u30 30),Z3428,Z3428⟩⟩,⟨⟨(R u4 Z548 4),(R Z4767 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1563 32),(R Z5325 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2576,(R (R Z6791 u16 16) u80 80),Z2576,Z2576⟩,Z3675⟩,⟨⟨Z864,(R (R Z4887 u78 78) u112 112),Z864,Z864⟩,⟨(R u68 Z1848 68),(R Z5502 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2761 53),(R (R Z7169 u46 46) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4175 u120 120),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1116,(R Z5047 u120 120),Z1116,Z1116⟩,⟨Z2083,(R Z5837 u109 109),Z2083,Z2083⟩,⟨(R Z3232 u64 64),(R (R (R Z7447 u16 16) u30 30) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4634 u109 109) u120 120),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1331,(R Z5202 u87 87),Z1331,Z1331⟩,⟨(R u124 Z2271 124),Z6486,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3495,(R Z7643 u30 30),Z3495,Z3495⟩⟩,⟨⟨Z608,(R Z4790 u78 78),Z608,Z608⟩,⟨Z1680,(R (R Z5390 u109 109) u112 112),Z1680,Z1680⟩,⟨Z2646,(R (R Z6917 u16 16) u80 80),Z2646,Z2646⟩,Z3730⟩,⟨⟨Z915,Z4911,Z915,Z915⟩,⟨(R u117 Z1907 117),(R (R Z5680 u109 109) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2821 53),Z7220,(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z3975 u78 78)⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R Z4238 u87 87) u120 120),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1137,(R Z5080 u109 109),Z1137,Z1137⟩,⟨(R Z2161 u46 46),(R (R Z5970 u16 16) u80 80),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3321,(R (R (R Z7464 u16 16) u46 46) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z440,(R Z4714 u120 120),Z440,Z440⟩,⟨Z1396,(R (R Z5254 u87 87) u120 120),Z1396,Z1396⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R Z6650 u64 64),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3566,(R Z7678 u46 46),Z3566,Z3566⟩⟩,⟨⟨Z719,(R (R Z4811 u78 78) u91 91),Z719,Z719⟩,⟨Z1749,(R Z5444 u91 91),Z1749,Z1749⟩,⟨(R u124 Z2706 124),Z6976,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3776⟩,⟨⟨Z970,(R Z4932 u87 87),Z970,Z970⟩,⟨Z1962,Z5760,Z1962,Z1962⟩,⟨(R u57 Z2922 57),(R (R Z7295 u16 16) u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R (R Z4020 u78 78) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4032 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),Z4940,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1967,(R Z5766 u109 109),Z1967,Z1967⟩,⟨(R u121 Z2943 121),(R (R Z7300 u16 16) u80 80),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4254 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1153,(R Z5093 u91 91),Z1153,Z1153⟩,⟨Z2169,Z6050,Z2169,Z2169⟩,⟨Z3335,(R (R (R Z7470 u16 16) u46 46) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z462,Z4730,Z462,Z462⟩,⟨(R u124 Z1436 124),(R (R Z5273 u87 87) u120 120),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2405,Z6678,Z2405,Z2405⟩,⟨Z3574,Z7702,Z3574,Z3574⟩⟩,⟨⟨Z725,(R (R Z4842 u78 78) u112 112),Z725,Z725⟩,⟨Z1762,(R Z5453 u91 91),Z1762,Z1762⟩,⟨(R u53 Z2725 53),(R Z6995 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4060,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1018,Z4992,Z1018,Z1018⟩,⟨(R u103 Z2012 103),(R Z5791 u109 109),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u124 Z3095 124),(R (R Z7411 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z270,(R Z4345 u91 91),Z270,Z270⟩,⟨(R (R Z1234 u96 96) u120 120),Z5156,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z2207,(R (R Z6294 u16 16) u80 80),Z2207,Z2207⟩,⟨Z3384,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z514,(R Z4752 u78 78),Z514,Z514⟩,⟨(R u93 Z1531 93),(R Z5302 u87 87),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z6780 u16 16) u80 80),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3635,(R Z7833 u46 46),Z3635,Z3635⟩⟩,⟨⟨(R Z754 u80 80),(R Z4874 u78 78),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1815,(R (R Z5486 u91 91) u109 109),Z1815,Z1815⟩,⟨(R u117 Z2748 117),(R (R Z7077 u16 16) u80 80),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4118,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1101 u30 30),(R (R Z5032 u109 109) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2041,(R (R Z5817 u109 109) u112 112),Z2041,Z2041⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7432 u16 16) u80 80),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z340 4),Z4510,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1312,Z5182,Z1312,Z1312⟩,⟨(R Z2239 u123 123),Z6358,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3452,Z7586,Z3452,Z3452⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4775 u78 78) u87 87),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u93 Z1595 93),Z5361,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2602,(R Z6825 u46 46),Z2602,Z2602⟩,Z3696⟩,⟨⟨Z890,(R Z4893 u78 78),Z890,Z890⟩,⟨(R u68 Z1859 68),(R Z5664 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2786 117),(R (R Z7191 u16 16) u80 80),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4187,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1122,Z5056,Z1122,Z1122⟩,⟨(R u57 Z2102 57),(R Z5846 u112 112),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3245,(R (R (R (R Z7452 u16 16) u30 30) u64 64) u80 80),Z3245,Z3245⟩⟩,⟨⟨(R u1 Z404 1),(R Z4668 u112 112),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1340 u122 122),(R (R Z5212 u87 87) u91 91),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2290 u112 112),(R Z6550 u30 30),(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3527,(R (R Z7651 u30 30) u64 64),Z3527,Z3527⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4795 u78 78) u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u65 Z1703 65),(R Z5397 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2665 u123 123),(R (R (R Z6936 u16 16) u30 30) u80 80),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3738⟩,⟨⟨Z928,Z4916,Z928,Z928⟩,⟨Z1937,(R (R Z5689 u112 112) u120 120),Z1937,Z1937⟩,⟨(R Z2880 u64 64),(R Z7234 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R (R Z3984 u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4036 u78 78) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z989 4),(R Z4948 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1971,(R (R Z5770 u112 112) u120 120),Z1971,Z1971⟩,⟨(R u57 Z2952 57),(R (R Z7304 u16 16) u80 80),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z219 65),Z4274,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1186,(R Z5100 u91 91),Z1186,Z1186⟩,⟨Z2177,(R Z6129 u30 30),Z2177,Z2177⟩,⟨Z3351,(R (R (R Z7475 u16 16) u46 46) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z476,(R (R Z4736 u78 78) u91 91),Z476,Z476⟩,⟨(R u93 Z1476 93),(R Z5280 u87 87),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2413,(R (R Z6698 u46 46) u64 64),Z2413,Z2413⟩,⟨Z3585,(R Z7743 u30 30),Z3585,Z3585⟩⟩,⟨⟨Z742,(R Z4859 u78 78),Z742,Z742⟩,⟨Z1773,(R (R Z5469 u91 91) u120 120),Z1773,Z1773⟩,⟨(R u53 Z2731 53),(R (R Z7033 u46 46) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3792⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4076,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1039 53),(R Z4998 u120 120),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u103 Z2018 103),(R Z5796 u112 112),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),(R (R (R Z7419 u16 16) u46 46) u80 80),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z4353 u91 91) u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u57 Z1250 57),(R Z5161 u120 120),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2216,(R (R (R Z6310 u16 16) u30 30) u80 80),Z2216,Z2216⟩,⟨Z3415,(R Z7508 u46 46),Z3415,Z3415⟩⟩,⟨⟨Z532,(R Z4759 u78 78),Z532,Z532⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5309 u87 87) u120 120),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R (R Z6784 u16 16) u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3644,(R (R Z7851 u46 46) u64 64),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4878 u78 78) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1828 4),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2754 53),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4126,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1105,(R Z5037 u112 112),Z1105,Z1105⟩,⟨Z2050,(R (R Z5822 u109 109) u112 112),Z2050,Z2050⟩,⟨Z3200,(R (R Z7438 u16 16) u80 80),Z3200,Z3200⟩⟩,⟨⟨(R u4 Z353 4),(R Z4576 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1317,(R Z5189 u120 120),Z1317,Z1317⟩,⟨Z2243,Z6442,Z2243,Z2243⟩,⟨Z3462,Z7602,Z3462,Z3462⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4779 u78 78) u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5378 u120 120),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R Z2610 u122 122),(R (R Z6847 u30 30) u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3716⟩,⟨⟨Z899,(R (R Z4899 u78 78) u120 120),Z899,Z899⟩,⟨(R u68 Z1864 68),Z5670,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2805 u120 120),(R (R Z7195 u16 16) u80 80),(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4206 u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1126,(R Z5063 u87 87),Z1126,Z1126⟩,⟨(R u121 Z2123 121),(R Z5853 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3258 u123 123) u125 125),(R (R (R Z7457 u16 16) u46 46) u80 80),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4678 u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,(R (R Z5216 u87 87) u91 91),Z1358,Z1358⟩,⟨(R Z2319 u46 46),Z6581,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3534,Z7661,Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4803 u78 78) u91 91),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1734,(R Z5402 u112 112),Z1734,Z1734⟩,⟨Z2678,(R (R (R Z6942 u16 16) u46 46) u80 80),Z2678,Z2678⟩,Z3758⟩,⟨⟨Z941,(R Z4921 u87 87),Z941,Z941⟩,⟨(R Z1949 u46 46),(R Z5698 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2885 u64 64),(R Z7251 u30 30),(R Z2885 u64 64),(R Z2885 u64 64)⟩,(R Z3988 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4046 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R Z4957 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1975,Z5778,Z1975,Z1975⟩,⟨(R u57 Z2956 57),(R (R Z7399 u16 16) u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z248,Z4305,Z248,Z248⟩,⟨(R u32 Z1200 32),(R Z5131 u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2186 u122 122),Z6182,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3357,(R (R (R Z7479 u16 16) u46 46) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z491 u78 78),(R (R Z4743 u78 78) u109 109),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u93 Z1484 93),(R (R (R Z5285 u87 87) u109 109) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u103 Z2444 103),Z6732,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3615,(R (R Z7767 u30 30) u64 64),Z3615,Z3615⟩⟩,⟨⟨Z746,(R Z4863 u78 78),Z746,Z746⟩,⟨Z1789,(R Z5475 u91 91),Z1789,Z1789⟩,⟨(R u117 Z2737 117),(R (R Z7069 u16 16) u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4096 u112 112),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u93 Z1067 93) 117),(R Z5014 u112 112),(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨(R u103 Z2023 103),(R Z5801 u112 112),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u124 (R Z3103 u123 123) 124),(R (R (R Z7424 u16 16) u30 30) u80 80),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R Z304 u39 39),(R Z4362 u91 91),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 Z1271 121),(R (R Z5168 u109 109) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,(R (R Z6326 u16 16) u80 80),Z2222,Z2222⟩,⟨Z3424,(R Z7528 u30 30),Z3424,Z3424⟩⟩,⟨⟨(R Z544 u91 91),(R Z4763 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 Z1560 32),(R (R Z5319 u91 91) u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6788 u16 16) u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3671⟩,⟨⟨(R u65 Z851 65),(R (R Z4883 u78 78) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1836 4),(R Z5497 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2758 53),(R Z7114 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4159 u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1113,(R Z5043 u120 120),Z1113,Z1113⟩,⟨Z2056,(R Z5831 u109 109),Z2056,Z2056⟩,⟨(R (R Z3207 u122 122) u125 125),(R (R Z7442 u16 16) u80 80),(R (R Z3207 u122 122) u125 125),(R (R Z3207 u122 122) u125 125)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4606 u120 120),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1325,(R Z5199 u87 87),Z1325,Z1325⟩,⟨(R Z2266 u60 60),(R Z6453 u30 30),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3489,(R Z7639 u46 46),Z3489,Z3489⟩⟩,⟨⟨Z599,(R (R Z4784 u78 78) u91 91),Z599,Z599⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R Z5386 u120 120),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2634,Z6904,Z2634,Z2634⟩,Z3726⟩,⟨⟨Z911,Z4905,Z911,Z911⟩,⟨(R u53 Z1891 53),(R Z5676 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2810 53),(R (R Z7199 u16 16) u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4228 u87 87) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1134,(R Z5067 u87 87),Z1134,Z1134⟩,⟨Z2151,(R Z5865 u120 120),Z2151,Z2151⟩,⟨(R u124 Z3291 124),(R (R Z7461 u16 16) u80 80),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u65 Z430 65),Z4702,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1367,(R Z5248 u87 87),Z1367,Z1367⟩,⟨(R (R Z2395 u109 109) u112 112),(R Z6638 u46 46),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3550,(R Z7669 u46 46),Z3550,Z3550⟩⟩,⟨⟨Z716,(R (R Z4807 u78 78) u91 91),Z716,Z716⟩,⟨Z1743,Z5411,Z1743,Z1743⟩,⟨(R u124 Z2694 124),(R Z6961 u30 30),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3762⟩,⟨⟨(R Z967 u91 91),(R (R Z4929 u87 87) u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1957,(R Z5754 u112 112),Z1957,Z1957⟩,⟨(R u57 Z2919 57),(R Z7279 u46 46),(R u57 Z2919 57),(R u57 Z2919 57)⟩,(R Z4009 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4052,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),(R Z4961 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2008 103),(R Z5785 u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u57 Z3013 57),(R (R Z7405 u16 16) u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z254,(R Z4322 u91 91),Z254,Z254⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R Z5150 u112 112),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨Z2194,Z6222,Z2194,Z2194⟩,⟨Z3375,(R (R (R Z7484 u16 16) u46 46) u80 80),Z3375,Z3375⟩⟩,⟨⟨Z500,(R (R Z4747 u78 78) u120 120),Z500,Z500⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5293 u87 87) u112 112),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R (R Z2450 u109 109) u112 112),Z6740,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3619,Z7810,Z3619,Z3619⟩⟩,⟨⟨Z750,(R (R Z4869 u78 78) u112 112),Z750,Z750⟩,⟨(R u103 Z1802 103),(R Z5480 u91 91),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2742 117),(R (R Z7073 u16 16) u80 80),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4107 u120 120),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,(R Z5022 u112 112),Z1088,Z1088⟩,⟨(R u103 Z2027 103),Z5810,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z3158,(R (R Z7428 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨(R u103 Z322 103),Z4474,(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1302,(R Z5176 u112 112),Z1302,Z1302⟩,⟨Z2230,(R (R Z6342 u16 16) u80 80),Z2230,Z2230⟩,⟨Z3430,(R Z7574 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4768 u78 78) u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1570,(R Z5326 u91 91),Z1570,Z1570⟩,⟨Z2581,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2581,Z2581⟩,Z3677⟩,⟨⟨Z879,(R (R Z4888 u78 78) u112 112),Z879,Z879⟩,⟨(R u68 Z1851 68),(R (R Z5504 u91 91) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2762 53),(R (R Z7173 u16 16) u80 80),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4176 u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1117,Z5049,Z1117,Z1117⟩,⟨(R u57 Z2086 57),(R (R Z5839 u112 112) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3233 u64 64),(R (R (R Z7448 u16 16) u30 30) u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z387,(R (R Z4636 u109 109) u120 120),Z387,Z387⟩,⟨(R Z1336 u122 122),(R (R Z5204 u87 87) u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u124 Z2276 124),(R Z6489 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3498,(R Z7644 u30 30),Z3498,Z3498⟩⟩,⟨⟨Z612,(R (R Z4791 u78 78) u109 109),Z612,Z612⟩,⟨(R u65 Z1689 65),(R Z5392 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,(R (R Z6932 u16 16) u80 80),Z2649,Z2649⟩,Z3732⟩,⟨⟨Z916,Z4912,Z916,Z916⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5682 u109 109),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u117 Z2843 117),Z7221,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4240 u87 87) u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1141,(R Z5081 u112 112),Z1141,Z1141⟩,⟨Z2163,Z5986,Z2163,Z2163⟩,⟨Z3323,(R (R Z7466 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z450,(R Z4717 u120 120),Z450,Z450⟩,⟨(R u32 Z1399 32),(R Z5256 u87 87),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R (R Z2400 u78 78) u112 112),Z6654,(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3568,(R Z7682 u46 46),Z3568,Z3568⟩⟩,⟨⟨Z720,(R (R Z4812 u78 78) u91 91),Z720,Z720⟩,⟨Z1750,(R Z5445 u91 91),Z1750,Z1750⟩,⟨(R u124 Z2707 124),Z6977,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3778⟩,⟨⟨(R u4 Z973 4),(R (R Z4933 u87 87) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1963,(R (R Z5761 u109 109) u112 112),Z1963,Z1963⟩,⟨(R u57 Z2926 57),(R (R Z7296 u16 16) u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R (R Z4023 u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4033 u78 78) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),Z4942,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1968,(R Z5767 u109 109),Z1968,Z1968⟩,⟨(R u121 Z2944 121),(R (R Z7301 u16 16) u80 80),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4265,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1154,(R (R Z5095 u91 91) u112 112),Z1154,Z1154⟩,⟨Z2171,Z6058,Z2171,Z2171⟩,⟨Z3337,(R (R Z7472 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z464,(R Z4733 u78 78),Z464,Z464⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5276 u87 87),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2407,(R Z6690 u46 46),Z2407,Z2407⟩,⟨Z3575,(R Z7714 u46 46),Z3575,Z3575⟩⟩,⟨⟨(R Z728 u16 16),(R (R Z4845 u78 78) u120 120),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨Z1763,(R (R Z5465 u91 91) u109 109),Z1763,Z1763⟩,⟨(R u53 Z2726 53),(R Z6998 u30 30),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4061 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z4993,Z1023,Z1023⟩,⟨(R u103 Z2013 103),(R (R Z5792 u109 109) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z3096 124),(R (R Z7412 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4346 u91 91),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1235,(R Z5157 u109 109),Z1235,Z1235⟩,⟨Z2210,(R (R Z6298 u16 16) u80 80),Z2210,Z2210⟩,⟨Z3385,Z7501,Z3385,Z3385⟩⟩,⟨⟨Z515,(R (R Z4753 u78 78) u91 91),Z515,Z515⟩,⟨(R u93 Z1533 93),(R (R Z5303 u87 87) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R Z6781 u16 16) u80 80),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3639,Z7835,Z3639,Z3639⟩⟩,⟨⟨(R Z755 u80 80),(R Z4875 u78 78),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u4 Z1822 4),(R (R Z5487 u91 91) u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2751 117),(R (R (R Z7078 u16 16) u46 46) u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3832⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4120,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1102 u30 30),(R Z5034 u109 109),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2044,(R (R Z5818 u109 109) u112 112),Z2044,Z2044⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R (R Z7433 u16 16) u64 64) u80 80),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4564 u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1313 u30 30),(R Z5183 u120 120),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2240 u123 123),(R Z6386 u46 46),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3456,(R Z7591 u30 30),Z3456,Z3456⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4776 u78 78) u87 87) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),Z5362,(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨(R Z2607 u122 122),(R Z6828 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3710⟩,⟨⟨Z891,(R (R Z4894 u78 78) u120 120),Z891,Z891⟩,⟨(R u68 Z1860 68),(R Z5665 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2787 117),(R (R (R Z7192 u16 16) u30 30) u80 80),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4190 u87 87),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1123,(R Z5057 u87 87),Z1123,Z1123⟩,⟨(R u121 Z2112 121),(R (R Z5848 u112 112) u120 120),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3246,(R (R Z7453 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z415 65),(R Z4670 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1346,(R (R Z5213 u87 87) u91 91),Z1346,Z1346⟩,⟨Z2310,(R (R Z6554 u30 30) u46 46),Z2310,Z2310⟩,⟨Z3528,Z7655,Z3528,Z3528⟩⟩,⟨⟨Z657,(R Z4797 u78 78),Z657,Z657⟩,⟨Z1706,(R Z5398 u112 112),Z1706,Z1706⟩,⟨Z2666,(R (R Z6937 u16 16) u80 80),Z2666,Z2666⟩,Z3739⟩,⟨⟨Z935,(R Z4917 u120 120),Z935,Z935⟩,⟨Z1940,(R Z5692 u112 112),Z1940,Z1940⟩,⟨(R Z2881 u64 64),(R Z7237 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z3985 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4042 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z990 4),Z4951,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1972,(R Z5772 u112 112),Z1972,Z1972⟩,⟨(R u57 Z2953 57),(R (R Z7305 u16 16) u80 80),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z225,(R Z4288 u112 112),Z225,Z225⟩,⟨(R u32 Z1187 32),(R Z5101 u91 91),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2180,(R Z6130 u30 30),Z2180,Z2180⟩,⟨Z3352,(R (R Z7476 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z482,(R Z4739 u78 78),Z482,Z482⟩,⟨(R u93 Z1478 93),(R (R Z5281 u87 87) u120 120),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2414,(R Z6710 u64 64),Z2414,Z2414⟩,⟨Z3586,(R Z7760 u30 30),Z3586,Z3586⟩⟩,⟨⟨Z743,(R (R Z4860 u78 78) u109 109),Z743,Z743⟩,⟨Z1779,(R Z5472 u91 91),Z1779,Z1779⟩,⟨(R u53 Z2732 53),(R (R Z7038 u16 16) u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4084,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1056 117),Z5000,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u103 Z2020 103),(R Z5797 u112 112),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),(R (R Z7420 u16 16) u80 80),(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨Z281,(R (R Z4354 u91 91) u120 120),Z281,Z281⟩,⟨(R u57 Z1251 57),Z5164,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2217,(R (R Z6314 u16 16) u80 80),Z2217,Z2217⟩,⟨Z3417,Z7510,Z3417,Z3417⟩⟩,⟨⟨(R Z540 u91 91),(R (R Z4760 u78 78) u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1553,(R Z5312 u87 87),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6785 u16 16) u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3645⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4879 u78 78) u109 109) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1831 4),(R (R Z5492 u91 91) u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2755 53),Z7087,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4130 u91 91),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1107,(R (R Z5038 u112 112) u120 120),Z1107,Z1107⟩,⟨(R Z2052 u39 39),(R (R Z5824 u109 109) u120 120),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z3204,(R (R Z7439 u16 16) u80 80),Z3204,Z3204⟩⟩,⟨⟨(R u68 Z361 68),Z4586,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1319,(R (R Z5193 u87 87) u91 91),Z1319,Z1319⟩,⟨Z2247,(R Z6446 u64 64),Z2247,Z2247⟩,⟨Z3465,(R Z7604 u64 64),Z3465,Z3465⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4780 u78 78) u87 87) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5381,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R Z2611 u122 122),(R (R Z6880 u46 46) u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3719⟩,⟨⟨Z901,(R (R Z4900 u78 78) u120 120),Z901,Z901⟩,⟨Z1871,Z5671,Z1871,Z1871⟩,⟨Z2806,(R (R Z7196 u16 16) u80 80),Z2806,Z2806⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4214 u87 87),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1127,(R Z5064 u87 87),Z1127,Z1127⟩,⟨(R u121 Z2125 121),Z5856,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3259 u123 123) u125 125),(R (R Z7458 u16 16) u80 80),(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),Z4686,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1363,(R (R (R Z5218 u87 87) u91 91) u120 120),Z1363,Z1363⟩,⟨(R Z2320 u46 46),(R Z6614 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3536,(R Z7663 u46 46),Z3536,Z3536⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4804 u78 78) u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1735,(R Z5404 u120 120),Z1735,Z1735⟩,⟨Z2679,(R (R Z6943 u16 16) u80 80),Z2679,Z2679⟩,Z3759⟩,⟨⟨Z947,(R (R Z4922 u87 87) u91 91),Z947,Z947⟩,⟨Z1951,Z5701,Z1951,Z1951⟩,⟨(R u57 Z2914 57),(R (R Z7256 u30 30) u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z3990 u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4047 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R (R Z4958 u91 91) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1976,(R Z5779 u120 120),Z1976,Z1976⟩,⟨(R u57 Z3010 57),(R (R Z7400 u16 16) u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z249,Z4306,Z249,Z249⟩,⟨(R u32 Z1202 32),(R Z5134 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R Z2187 u122 122),Z6206,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3359,(R (R Z7481 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4744 u78 78) u112 112),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u93 Z1485 93),(R (R (R Z5288 u87 87) u109 109) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u103 Z2445 103),(R (R Z6733 u16 16) u80 80),(R u103 Z2445 103),(R u103 Z2445 103)⟩,⟨Z3616,(R Z7795 u64 64),Z3616,Z3616⟩⟩,⟨⟨Z747,(R (R Z4864 u78 78) u120 120),Z747,Z747⟩,⟨(R Z1790 u39 39),(R Z5476 u91 91),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2738 117),(R (R Z7070 u16 16) u80 80),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4104,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u93 Z1069 93) 117),(R Z5017 u120 120),(R u117 (R u93 Z1069 93) 117),(R u117 (R u93 Z1069 93) 117)⟩,⟨(R u103 Z2024 103),Z5802,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7425 u16 16) u80 80),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R Z306 u39 39),(R Z4366 u91 91),(R Z306 u39 39),(R Z306 u39 39)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5171 u109 109),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2224,(R (R Z6330 u16 16) u80 80),Z2224,Z2224⟩,⟨Z3425,(R (R Z7530 u30 30) u64 64),Z3425,Z3425⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4764 u78 78) u120 120),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u32 Z1561 32),(R (R Z5320 u91 91) u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z6789 u16 16) u46 46) u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3672⟩,⟨⟨(R u65 Z854 65),(R (R Z4884 u78 78) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u4 Z1837 4),(R Z5498 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2759 53),(R Z7117 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4164 u112 112),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1114,Z5045,Z1114,Z1114⟩,⟨(R u103 Z2060 103),(R (R Z5833 u109 109) u120 120),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R (R Z3209 u122 122) u125 125),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨(R u68 Z373 68),Z4618,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1326,(R (R Z5200 u87 87) u109 109),Z1326,Z1326⟩,⟨(R Z2267 u60 60),(R Z6454 u30 30),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3491,Z7641,Z3491,Z3491⟩⟩,⟨⟨Z603,(R Z4787 u78 78),Z603,Z603⟩,⟨Z1659,Z5388,Z1659,Z1659⟩,⟨Z2635,Z6910,Z2635,Z2635⟩,Z3727⟩,⟨⟨Z913,(R Z4906 u91 91),Z913,Z913⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5678,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2817 53),(R (R Z7200 u16 16) u80 80),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z3973 u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z4230 u87 87),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1135,(R Z5071 u87 87),Z1135,Z1135⟩,⟨(R Z2157 u46 46),Z5868,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z7462 u16 16) u80 80),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4706,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1394,(R Z5249 u87 87),Z1394,Z1394⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),Z6642,(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3563,(R Z7674 u46 46),Z3563,Z3563⟩⟩,⟨⟨Z717,(R (R Z4808 u78 78) u91 91),Z717,Z717⟩,⟨Z1744,(R Z5414 u120 120),Z1744,Z1744⟩,⟨(R u124 Z2700 124),(R Z6970 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3763⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z4930 u87 87) u112 112),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1959,Z5755,Z1959,Z1959⟩,⟨(R u57 Z2920 57),(R (R Z7289 u46 46) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4011 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4054 u87 87),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),(R (R Z4962 u91 91) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2009 103),Z5788,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u57 Z3014 57),(R (R (R Z7407 u16 16) u46 46) u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z257,(R Z4330 u91 91),Z257,Z257⟩,⟨(R (R Z1231 u87 87) u120 120),Z5151,(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2195,(R Z6230 u64 64),Z2195,Z2195⟩,⟨Z3376,(R (R (R (R Z7485 u16 16) u46 46) u64 64) u80 80),Z3376,Z3376⟩⟩,⟨⟨Z506,(R Z4749 u78 78),Z506,Z506⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R (R Z5294 u87 87) u112 112) u120 120),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2459,(R (R Z6749 u16 16) u80 80),Z2459,Z2459⟩,⟨Z3620,(R (R Z7814 u46 46) u64 64),Z3620,Z3620⟩⟩,⟨⟨Z751,(R Z4870 u78 78),Z751,Z751⟩,⟨(R u103 Z1803 103),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2744 117),(R (R Z7074 u16 16) u80 80),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4108 u120 120),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1098 u30 30),(R Z5025 u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u103 Z2028 103),(R Z5812 u120 120),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7429 u16 16) u80 80),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4488 u112 112),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R Z1309 u30 30),(R Z5177 u112 112),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2233,(R (R (R Z6346 u16 16) u64 64) u80 80),Z2233,Z2233⟩,⟨Z3443,Z7576,Z3443,Z3443⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4769 u78 78) u87 87) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1571,(R Z5355 u109 109),Z1571,Z1571⟩,⟨Z2582,Z6794,Z2582,Z2582⟩,Z3689⟩,⟨⟨Z882,(R Z4889 u78 78),Z882,Z882⟩,⟨(R u68 Z1853 68),(R (R Z5505 u91 91) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2763 53),(R (R Z7188 u16 16) u80 80),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4182,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1118,Z5050,Z1118,Z1118⟩,⟨(R u57 Z2089 57),(R Z5842 u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3234 u64 64),(R (R (R (R Z7449 u16 16) u30 30) u46 46) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4646 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1337 u122 122),(R Z5206 u87 87),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u124 Z2278 124),(R Z6490 u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3501,(R Z7646 u30 30),Z3501,Z3501⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z4792 u78 78) u112 112),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1692 65),(R (R Z5393 u109 109) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u123 123),(R (R Z6933 u16 16) u80 80),(R Z2660 u123 123),(R Z2660 u123 123)⟩,Z3733⟩,⟨⟨Z917,(R Z4913 u109 109),Z917,Z917⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z5683 u109 109) u120 120),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7226 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R Z4246 u87 87),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1146,(R Z5084 u120 120),Z1146,Z1146⟩,⟨Z2164,Z6002,Z2164,Z2164⟩,⟨Z3327,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z453,(R Z4718 u120 120),Z453,Z453⟩,⟨(R u32 Z1400 32),(R Z5257 u87 87),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2401,(R Z6658 u46 46),Z2401,Z2401⟩,⟨Z3569,(R (R Z7684 u46 46) u64 64),Z3569,Z3569⟩⟩,⟨⟨Z721,(R Z4839 u78 78),Z721,Z721⟩,⟨Z1755,(R (R Z5447 u91 91) u112 112),Z1755,Z1755⟩,⟨(R Z2715 u120 120),(R Z6978 u46 46),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3780⟩,⟨⟨(R u4 Z976 4),(R Z4935 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1964,(R Z5762 u109 109),Z1964,Z1964⟩,⟨(R u57 Z2928 57),(R (R (R Z7297 u16 16) u30 30) u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R (R Z4024 u78 78) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33390 ok33390)
