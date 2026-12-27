import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s9080 : Store4 := (node (node (node (node (node (lf 1138821) (lf 3441009) (lf 1138821) (lf 1138821)) (node (lf 12819112087) (lf 6040240156) (lf 12819112087) (lf 12819112087)) (node (lf 118211393151171) (lf 117656066375734) (lf 118211393151171) (lf 118211393151171)) (node (lf 1958095) (lf 140750239547452) (lf 1958095) (lf 1958095))) (node (node (lf 1384583) (lf 3408255) (lf 1384583) (lf 1384583)) (node (lf 1071961176328683662) (lf 113256409186332) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 46734814781461) (lf 113258019946574) (lf 46734814781461) (lf 46734814781461)) (lf 1024123)) (node (node (lf 1695887) (lf 8926298156) (lf 1695887) (lf 1695887)) (node (lf 94905178115550791936065562) (lf 8321925164) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17114587343) (lf 9395732492) (lf 17114587343) (lf 17114587343)) (lf 140203706269886)) (node (node (lf 1677910037) (lf 8926396516) (lf 1677910037) (lf 1677910037)) (node (lf 68723570810925) (lf 117654187327540) (lf 68723570810925) (lf 68723570810925)) (node (lf 614443) (lf 17181179964) (lf 614443) (lf 614443)) (lf 3473729))) (node (node (node (lf 7158066364012550996100) (lf 3424627) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 855771900466610318) (lf 8321941532) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 6107553867) (lf 8322285622) (lf 6107553867) (lf 6107553867)) (node (lf 974947) (lf 2097212) (lf 974947) (lf 974947))) (node (node (lf 1384581) (lf 9060057116) (lf 1384581) (lf 1384581)) (node (lf 3691421747) (lf 117655261069340) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254295) (lf 8322285652) (lf 65426915254295) (lf 65426915254295)) (lf 208915598884972)) (node (node (lf 11879587985) (lf 8926396468) (lf 11879587985) (lf 11879587985)) (node (lf 104466155389082) (lf 7516979244) (lf 104466155389082) (lf 104466155389082)) (node (lf 827491) (lf 10738630676) (lf 827491) (lf 827491)) (lf 3547567)) (node (node (lf 14563942553) (lf 5637505052) (lf 14563942553) (lf 14563942553)) (node (lf 4228341815) (lf 8322236468) (lf 4228341815) (lf 4228341815)) (node (lf 7584194605) (lf 15570567272) (lf 7584194605) (lf 7584194605)) (lf 3391835))) (node (node (node (lf 122887) (lf 3375485) (lf 122887) (lf 122887)) (node (lf 1368103) (lf 963872580610506780) (lf 1368103) (lf 1368103)) (node (lf 8191291231262545068174) (lf 9371909862027747311674) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 679987)) (node (node (lf 1646737) (lf 9060614172) (lf 1646737) (lf 1646737)) (node (lf 11363464596172608782372) (lf 8322236444) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 53332287348761) (lf 7516979290) (lf 53332287348761) (lf 53332287348761)) (lf 1711436586065690684)) (node (node (lf 46732801187861) (lf 8926298166) (lf 46732801187861) (lf 46732801187861)) (node (lf 33539064438813) (lf 117653515976756) (lf 33539064438813) (lf 33539064438813)) (node (lf 130857454854342) (lf 17181081620) (lf 130857454854342) (lf 130857454854342)) (lf 3424565)) (node (node (lf 12550627467) (lf 8321859612) (lf 12550627467) (lf 12550627467)) (node (lf 17114325179) (lf 139646433460276) (lf 17114325179) (lf 17114325179)) (node (lf 7584211023) (lf 11006345252) (lf 7584211023) (lf 7584211023)) (lf 3375457))) (node (node (node (lf 1368199) (lf 3506557) (lf 1368199) (lf 1368199)) (node (lf 1532075) (lf 102262098051100) (lf 1532075) (lf 1532075)) (node (lf 62128917192783) (lf 1035930176393625658) (lf 62128917192783) (lf 62128917192783)) (lf 8523800631)) (node (node (lf 7379454317793767374980) (lf 8925904940) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12416516248) (lf 139646433230876) (lf 12416516248) (lf 12416516248)) (node (lf 1558312547386998810) (lf 8322416736) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 1720444884832141374)) (node (node (lf 10256777027746147745798) (lf 8926265428) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 8389107765) (lf 102262903357492) (lf 8389107765) (lf 8389107765)) (node (lf 909421) (lf 140747823611930) (lf 909421) (lf 909421)) (lf 3473723)) (node (node (lf 33537050976269) (lf 8321925148) (lf 33537050976269) (lf 33537050976269)) (node (lf 1441185969646010416) (lf 113256140750902) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 16040911055) (lf 12348522552) (lf 16040911055) (lf 16040911055)) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3457393) (lf 1204357) (lf 1204357)) (node (lf 14966595735) (lf 6442893340) (lf 14966595735) (lf 14966595735)) (node (lf 127008023044291) (lf 6443188278) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454063665) (lf 140751447654460) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1646727) (lf 3473791) (lf 1646727) (lf 1646727)) (node (lf 1450033) (lf 113257214492700) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 117654187327572) (lf 48933972254741) (lf 48933972254741)) (lf 1040507)) (node (node (lf 5435957263) (lf 8926396460) (lf 5435957263) (lf 5435957263)) (node (lf 12752216234) (lf 139646432870444) (lf 12752216234) (lf 12752216234)) (node (lf 139652943757518) (lf 17181016076) (lf 139652943757518) (lf 139652943757518)) (lf 2105598)) (node (node (lf 10805780629) (lf 139646903238780) (lf 10805780629) (lf 10805780629)) (node (lf 68723570810909) (lf 117656066375732) (lf 68723570810909) (lf 68723570810909)) (node (lf 109412288176133264657432618) (lf 13154648132) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3522881))) (node (node (node (lf 1220741) (lf 3539315) (lf 1220741) (lf 1220741)) (node (lf 999887088542466190) (lf 139646432886812) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 13893198019) (lf 126451354222646) (lf 13893198019) (lf 13893198019)) (node (lf 974931) (lf 17181687868) (lf 974931) (lf 974931))) (node (node (lf 1646725) (lf 102263641554972) (lf 1646725) (lf 1646725)) (node (lf 3959873587) (lf 117656066375708) (lf 3959873587) (lf 3959873587)) (node (lf 122060287959190) (lf 1144031961552732246) (lf 122060287959190) (lf 122060287959190)) (lf 1711436586065690684)) (node (node (lf 14027202705) (lf 8926494772) (lf 14027202705) (lf 14027202705)) (node (lf 4094124077) (lf 8322285612) (lf 4094124077) (lf 4094124077)) (node (lf 843875) (lf 6789140490831622602772) (lf 843875) (lf 843875)) (lf 3383707)) (node (node (lf 1269787) (lf 117653515894812) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 8322285620) (lf 8523341883) (lf 8523341883)) (node (lf 8389500973) (lf 2097312) (lf 8389500973) (lf 8389500973)) (lf 3440987))) (node (node (node (lf 188423) (lf 3391869) (lf 188423) (lf 188423)) (node (lf 15503515811) (lf 102260621656092) (lf 15503515811) (lf 15503515811)) (node (lf 8781650092566125265038) (lf 102261024571450) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 13651140118577370775602)) (node (node (lf 1384601) (lf 9060712476) (lf 1384601) (lf 1384601)) (node (lf 11363464596172608782356) (lf 126450683084828) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 119311374549144) (lf 8322285658) (lf 119311374549144) (lf 119311374549144)) (lf 2089087)) (node (node (lf 10000416900) (lf 8926396470) (lf 10000416900) (lf 10000416900)) (node (lf 68723570860061) (lf 8321941556) (lf 68723570860061) (lf 68723570860061)) (node (lf 130857387475110) (lf 10066821142) (lf 130857387475110) (lf 130857387475110)) (lf 3522869)) (node (node (lf 102264984453258) (lf 113254932578332) (lf 102264984453258) (lf 102264984453258)) (node (lf 17114325179) (lf 963872580610506806) (lf 17114325179) (lf 17114325179)) (node (lf 8523735143) (lf 11811651632) (lf 8523735143) (lf 8523735143)) (lf 3408225))) (node (node (node (lf 1630343) (lf 3539325) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 102262903357468) (lf 12550758563) (lf 12550758563)) (node (lf 114912791167120) (lf 1144016568390221882) (lf 114912791167120) (lf 114912791167120)) (lf 7986798647)) (node (node (lf 1812062219) (lf 8925921324) (lf 1812062219) (lf 1812062219)) (node (lf 94905178124558541550665770) (lf 126451354222620) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696388194831515674) (lf 126452159610982) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1720444884832075838)) (node (node (lf 118207768879251) (lf 8926396500) (lf 118207768879251) (lf 118207768879251)) (node (lf 4094009373) (lf 113256140750900) (lf 4094009373) (lf 4094009373)) (node (lf 893003) (lf 17181130778) (lf 893003) (lf 893003)) (lf 3506491)) (node (node (lf 10805797015) (lf 102258474139676) (lf 10805797015) (lf 10805797015)) (node (lf 175926021685304) (lf 113257214492726) (lf 175926021685304) (lf 175926021685304)) (node (lf 1958119) (lf 140749836877880) (lf 1958119) (lf 1958119)) (lf 3457387)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 14966595727) (lf 6711328796) (lf 14966595727) (lf 14966595727)) (node (lf 127008023109831) (lf 8322236470) (lf 127008023109831) (lf 127008023109831)) (node (lf 13577312605488510992432) (lf 14496235580) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1187973) (lf 3506559) (lf 1187973) (lf 1187973)) (node (lf 7583703085) (lf 113258019799068) (lf 7583703085) (lf 7583703085)) (node (lf 1761367) (lf 6443188308) (lf 1761367) (lf 1761367)) (lf 1007707)) (node (node (lf 10805715085) (lf 8925921332) (lf 10805715085) (lf 10805715085)) (node (lf 12752216218) (lf 102262903357484) (lf 12752216218) (lf 12752216218)) (node (lf 23623114840) (lf 9529950222) (lf 23623114840) (lf 23623114840)) (lf 3416479)) (node (node (lf 14563877013) (lf 3490021404) (lf 14563877013) (lf 14563877013)) (node (lf 68723570745373) (lf 6443188276) (lf 68723570745373) (lf 68723570745373)) (node (lf 1958091) (lf 13959954512) (lf 1958091) (lf 1958091)) (lf 3547567))) (node (node (node (lf 1351813) (lf 3252619) (lf 1351813) (lf 1351813)) (node (lf 10805772432) (lf 927843783054671900) (lf 10805772432) (lf 10805772432)) (node (lf 13893197963) (lf 927843784262795322) (lf 13893197963) (lf 13893197963)) (node (lf 974899) (lf 17181425726) (lf 974899) (lf 974899))) (node (node (lf 1253521) (lf 113258757996572) (lf 1253521) (lf 1253521)) (node (lf 33538930286613) (lf 6443188252) (lf 33538930286613) (lf 33538930286613)) (node (lf 122060220711062) (lf 117656066457686) (lf 122060220711062) (lf 122060220711062)) (lf 208915598884924)) (node (node (lf 1543675923) (lf 139646903238708) (lf 1543675923) (lf 1543675923)) (node (lf 4094124061) (lf 126451354222636) (lf 4094124061) (lf 4094124061)) (node (lf 108203214782563847118798886) (lf 9932603412) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244303)) (node (node (lf 50031738724379) (lf 6442811420) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341879) (lf 8322416692) (lf 8523341879) (lf 8523341879)) (node (lf 1957999) (lf 792723698397610020) (lf 1957999) (lf 1957999)) (lf 3490139))) (node (node (node (lf 1171591) (lf 3416479) (lf 1171591) (lf 1171591)) (node (lf 11879653541) (lf 102261024309276) (lf 11879653541) (lf 11879653541)) (node (lf 8781650092016033906830) (lf 102262098362426) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8523800679)) (node (node (lf 1646745) (lf 139646903238684) (lf 1646745) (lf 1646745)) (node (lf 34638441930775) (lf 7516979228) (lf 34638441930775) (lf 34638441930775)) (node (lf 1558312547387064394) (lf 126451354222682) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 1720444884832141422)) (node (node (lf 10201768068) (lf 139646903238710) (lf 10201768068) (lf 10201768068)) (node (lf 4094074925) (lf 963872580610506804) (lf 4094074925) (lf 4094074925)) (node (lf 1908841) (lf 140747555176470) (lf 1908841) (lf 1908841)) (lf 3359035)) (node (node (lf 15944730714125) (lf 6442876956) (lf 15944730714125) (lf 15944730714125)) (node (lf 2089151) (lf 102260621656118) (lf 2089151) (lf 2089151)) (node (lf 8523735119) (lf 140749300006960) (lf 8523735119) (lf 8523735119)) (lf 3490145))) (node (node (node (lf 1187975) (lf 3359103) (lf 1187975) (lf 1187975)) (node (lf 12550758539) (lf 1144016568389681180) (lf 12550758539) (lf 12550758539)) (node (lf 6107603027) (lf 113256140800078) (lf 6107603027) (lf 6107603027)) (lf 2105529)) (node (node (lf 1215980696489771014) (lf 8926167084) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 94905178124558541550665754) (lf 8322416668) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967038159) (lf 1144040757645934694) (lf 14967038159) (lf 14967038159)) (lf 141304358756543)) (node (node (lf 14429659287) (lf 8926494804) (lf 14429659287) (lf 14429659287)) (node (lf 8389107757) (lf 113258019799092) (lf 8389107757) (lf 8389107757)) (node (lf 909387) (lf 11812470832) (lf 909387) (lf 909387)) (lf 3522875)) (node (node (lf 12819112091) (lf 113254932594716) (lf 12819112091) (lf 12819112091)) (node (lf 175926021685296) (lf 117654187327542) (lf 175926021685296) (lf 175926021685296)) (node (lf 17114718415) (lf 17181376568) (lf 17114718415) (lf 17114718415)) (lf 3375473)))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (node (lf 14966841505) (lf 126450682740764) (lf 14966841505) (lf 14966841505)) (node (lf 14564335817) (lf 7516979254) (lf 14564335817) (lf 14564335817)) (node (lf 13577312605488510795824) (lf 1818684) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1253509) (lf 3539327) (lf 1253509) (lf 1253509)) (node (lf 11879645328) (lf 6443139100) (lf 11879645328) (lf 11879645328)) (node (lf 48934106587159) (lf 7516979284) (lf 48934106587159) (lf 48934106587159)) (lf 1007675)) (node (node (lf 11879456909) (lf 8926298164) (lf 11879456909) (lf 11879456909)) (node (lf 104466155389082) (lf 6443188268) (lf 104466155389082) (lf 104466155389082)) (node (lf 23623114832) (lf 140747018305550) (lf 23623114832) (lf 23623114832)) (lf 3514795)) (node (node (lf 12416458905) (lf 102258474057756) (lf 12416458905) (lf 12416458905)) (node (lf 1564735) (lf 7516930100) (lf 1564735) (lf 1564735)) (node (lf 8389533805) (lf 14496825432) (lf 8389533805) (lf 8389533805)) (lf 3359067))) (node (node (node (lf 1613957) (lf 3449251) (lf 1613957) (lf 1613957)) (node (lf 55528894341157) (lf 102260219002908) (lf 55528894341157) (lf 55528894341157)) (node (lf 1695823) (lf 963872581281824826) (lf 1695823) (lf 1695823)) (lf 811059)) (node (node (lf 1384593) (lf 9060433948) (lf 1384593) (lf 1384593)) (node (lf 31339638464533) (lf 7516930076) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348821) (lf 1144031961553010774) (lf 53332287348821) (lf 53332287348821)) (lf 1711436586065690684)) (node (node (lf 1812127763) (lf 8926167094) (lf 1812127763) (lf 1812127763)) (node (lf 8389107771) (lf 5637586996) (lf 8389107771) (lf 8389107771)) (node (lf 108203214782563297027211302) (lf 140747420958740) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227927)) (node (node (lf 12550627475) (lf 7516553244) (lf 12550627475) (lf 12550627475)) (node (lf 1564859) (lf 139646433361972) (lf 1564859) (lf 1564859)) (node (lf 8523751535) (lf 7231952429390097743908) (lf 8523751535) (lf 8523751535)) (lf 3539291))) (node (node (node (lf 1237127) (lf 3441021) (lf 1237127) (lf 1237127)) (node (lf 3959791659) (lf 102261292744732) (lf 3959791659) (lf 3959791659)) (node (lf 1712209) (lf 102262903668794) (lf 1712209) (lf 1712209)) (lf 8523800663)) (node (node (lf 1646761) (lf 139647037456412) (lf 1646761) (lf 1646761)) (node (lf 3825655861) (lf 8322285596) (lf 3825655861) (lf 3825655861)) (node (lf 1558312547387064346) (lf 139646433460314) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 14093884496544902529086)) (node (node (lf 10256632912558071889926) (lf 113258623828046) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 4094074909) (lf 102260621656116) (lf 4094074909) (lf 4094074909)) (node (lf 62129454243941) (lf 10335256602) (lf 62129454243941) (lf 62129454243941)) (lf 3391803)) (node (node (lf 33537051025429) (lf 126450682724380) (lf 33537051025429) (lf 33537051025429)) (node (lf 4228325425) (lf 102262903357494) (lf 4228325425) (lf 4228325425)) (node (lf 17114718439) (lf 17181311024) (lf 17114718439) (lf 17114718439)) (lf 3424615))) (node (node (node (lf 1253511) (lf 3383707) (lf 1253511) (lf 1253511)) (node (lf 1071961176731369614) (lf 113256140750876) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 6107619411) (lf 113257214640206) (lf 6107619411) (lf 6107619411)) (lf 17248887001)) (node (node (lf 9961593089371192508422) (lf 8926216236) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 94905178124558541550600218) (lf 102258474123308) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17114587351) (lf 811068) (lf 17114587351) (lf 17114587351)) (lf 140754603065534)) (node (node (lf 14429642899) (lf 139646903238740) (lf 14429642899) (lf 14429642899)) (node (lf 8389107741) (lf 117653784674356) (lf 8389107741) (lf 8389107741)) (node (lf 909355) (lf 1310780) (lf 909355) (lf 909355)) (lf 3375425)) (node (node (lf 14966595739) (lf 117653515976732) (lf 14966595739) (lf 14966595739)) (node (lf 1630279) (lf 117655261069366) (lf 1630279) (lf 1630279)) (node (lf 2089199) (lf 12751192124) (lf 2089199) (lf 2089199)) (lf 3408241)))))
set_option maxRecDepth 524288 in
private def p9080 : Prog := (q (ReplayFast.packedGroup 6 0x8840e281ac80bf0644060404780e20022005c00b021500260058008801f04f4007402b81a20182014c0e90179009e06f80d901ba0992012c041030203bc105400f8016060408281530382024c085805f0259002e086802b02460524005823904760664054823f008e08841d58242801b05bc0c2400b82760354091808f004a04340a4802b0346009c005800d001e00a405c8253033202dc058834b02420dba012c025001a00a405280a706d904ee1258249035e08441c8802b07560912091c247048200ac130803104a1028e0b7818e813f028c04f411b838a06ba086c10d047a06bc12e410d84220e44015824f0332096c07683a081cf0464086816481c7047c0c6402b81c6009c012802b01ce03e412b811b04b2023412d811906c9039e0138025011a048c005800f01cd048e013802b02c604ca073c36302460d22071c23504be098c12680e3035a085c0e8814c815f01bc073404d809a0a4a033c19904f500be03380b9005e0cf2056c0ad015e0dc2083c1070235013e08f804e80af03ac0cb811f019a01b409d815d00ad06c60d880c083ab03ac0ea41d983da08940f781dd016703ac059417982f203f20e7c191026d07360f3831882bf03b405f40b3837606e40af80b282eb05bc0dd413f861604fa01fc10902ea00fa0b2c11f02c901660678058829f06540a741c18082045205ec0cd0179061e08c818680230734008415d83ba089c0ed81ed023e0e6c0ae813a817b01b405e41bf83ca073c1d1417382de0e8a0a7c173029d06de0fa821c834b037c0668316827f037c0d640f381e60bac06a82ca81e7037c06c8274811704fc0794089811206f404540f981ea050407c4189871e0aea0b1c17f027e058a0bec17f02c703d40e0414d80a2095200dc0190036054a091c12306cd0256048814c80af058402b4061814a03f202cc0cd019609c2027c1090275011e0d2811d00b100fe1d1811f041e0882018c16f01aa0294018403b819600ea01cc0470071004e0308012807b01b409c4039812a029a003c17f01ea06fa002c03f009e073401e40038006001c01c40018002001401c40f982fa070201dc0eb012e058a018c19901da02dc07c839a805b00c401640118076004201ac0350311030e03180548097012c08d409b8136030a0dac04900d1069e08f81a9061605920c9c17d028203ca0c7c169074902c605880a9032502ee0b780eb01750636102816481a7034c0d54113819e06aa02dc05b025504460888112831300c40464045808a01a20bcc20303c1058e1c881e3036d02ee0d380bb02c6076411181b6817706240c7839b073e02ea058c0a9016e02c2059c18d017500fe01d803e80cb019402a4051816e02a402880b282a305e40828150833702a4104414b81a601b40da40c78296066c104409d813a031a0e9c0e3035902f605580bc836b083405e419383a6064a09ac12f035a07cc0a2404d823a01341ce8135044206d218cc391026a06d60ae81b4842b0cec0d5417b82f60542107c1e90269082e04c80a0840b0c2c0d5404d83d2071402641f5861606a20b2c109026904460b28110809b068419a4013802601320f2c1a3042906be0d081ae817f068c0fa4057834e02fa01ec01300ad0046008803c8373068c0dc414d829605320e9c1e503a5058e10281628407081410141d1841e07420c9c20b03250b360d183ae8177069c05d40bd834e02f2060c1a7018106a60d081a88273069409c4135834a04d209bc1a5026d04ee0d2813a813f060404f40538016014a070c1a101c1084e0d081a503460cda034c069011906c60d081b083e707cc10941d5834207520d5c1a103550876084839481f70e4c07d41ad834206b210ac11f026d07560d582cd043906c60d881d4840f025c0658318807f004401f4059842a081c0c9404d809a01621d8c0d7075b036c1604209841e08240c9433d80ce023207cc39301f10cd61d68394835f05ac06e81ae83bb07940ee41f9840a07e210ec21d03aa06de0d181b7031a02ea18cc1a701d20c620fdc169067907ce10a81f282c707ec0b1421f8342065c0dc41c5838a084a0e5c21d0396084419a41e7843e079a0ddc1a303750ebe0ba81ba83eb06640dc41c7838e07d21d6c15b03510eae0b781f1833206d2086c1e7039607c40a340f381e60702085c10d021600221d4c1a3032a05cc0db414f8296053a0f6c1c703d90e9e0d181a90422072c0f3821d031507a610a81e8839f073c0f443a5814a06121d1c19703690e860b7839b834606da19ec0a5030d027e020809901de027a19dc2cd043907de10781f6866b06940d64319815602ea0dac1a303690c2e0f382cd843e084215dc0490119015600580548363072c10881b0841b06840ea81db0396071c10881ed0272056c0d8402d805a04ca072c0e5066904560c0811483c7087c0ea41cf838a0882073c0ef0731039619e82bb01ce072c10880e50675039e10e81e703460c2c0dc81b501ce05741cd813900da0c620e6c1cf041a07320c5c1a302ea04240da818b026907260e481e281cb068c07282cc81c305ac07081aa86170664185439f8442075e10a81d6873b068c0f381e9039607141088221035205640da439b834606d40ae813900d60e6604c80c8872f02640614395834a047409a439383be0e4610f821c81cb05ac0d780e505750e3e0168033014d) (q (ReplayFast.packedGroup 6 0xa2407c82a500020af4074800b04e1001e0038163000a033c0038001002a003c0168385025e09a40528373071e0aec1af400f800e001406780f904de0a8c0b580e3055d001e00280cf001e001c1bf400f801203d40e140058022003c0024011801e0a7414c829b051a0a4c0b381a702c60052007c29b051e019c026400d80de0e22005c0cb02e20464052817903f5002602c8388800f00440768008800b03e414e400180360a0c15a82b902de000414a82b7033201c2000c04f055a0adc136827501c2085c14180a9004e068408e80c70566000415c81770115000613682b50002088400240018236000415580070016004c14d400b856205bc077809900d60322002c0010009001e00081df072200161d580168003003c00381550002089c0e4800b02a2004c002828c80170034005800702ae003c09e82a08017000411381c90446080c0fc8013000e055c0b781fb022e003c005803104e6010408880ff029e024401282968017001c0ab82848003003c1d5800b01d609f4000827a80170ea41d5800f024a002a007c169013a003c13d80cb012e02ec0848280801f05a4052816f03e2088c110820303ae00a41038294801b0a1c0188276800b03bc057817b02060012003c169014a00340ff81fd03d20e441d5800703160a02003c169014a00340fe8391075608040fb800702de003c00bc17304fd003e13e800f04f60a1c01281950129002e005827d001e0a1a00ac2a905220aac00b801504fd005e0b380b8802b078c103826a80170eac13f400782de001a000c001001500160008004801f003c000c0030001001e01d81fd014500061198007045608bc1188167000208dc00c8025074e08b2003c231000208dc0b780750451000600f801d011a001c00c801502fe017c00f801d002a005c010802300020222014c171030d002e020813d01de02bc04d80050202002a009c0eb0025009e00182a68037058c027401381960182008c29d01d20a2a002c09b00090026075827a8007000c0178032800b011c00440038036000c002805d057600ca002c01b0066001400181b502550016001813d003600140928033009200d403f8085011a012c0138063069e0d541a3838306b2004c0218010803700cc001803700360014014802b025601ec04080c480570114028402980e600cc002802906f600ac1ba4037800a00cc0438068806700141b5402b80fa00aa014c005018600a2015c0f7070100a61a8835b00ee0e22002c0050385009e01383b080370154029806500b500160b18003800a00ac00d80290006050401b80df006500de17182e905da039c16e403386be006c0198003037a00a4041819d00360de41bf8353016a0b441698135059d00ce06d80df058100ae0be80028037000c0be8003000a06f400d807f01ae00bc061837f06f20d341ab80f7015a015c01c83728037035c1af4005800e000e002800305e2037c0e182ef06c20b0c052818900f1001600180d7000a0cac197802b00360c42002c00501ae006e0e183610716021c03f8398800b013c001821301ae006c0e982170432071c0a28147026200cc0878387067e0d7c042807f01060d141ab8353008600140948127033500ce06b809280370cdc18d806d03860d841c5807f06b1000e001803d05c60b7c06f81cb0141000e01e800301be00dc04782e6800700f400183ad05d200fc0cb811f039a077c16982dd01da027c07e40038066000c16f801b05a9000e0018037014e0b5a001c2d900060ba2053c19701d601c410f81590442071406940a182be0b42019c0cd006500f601e809d81de0e5a01ec0d7007a02740e982110722078c05982f5006e0bca04ec3050602000c17b409382860e1a03cc1c306e9000e066800280a30d0c1c4807906a100de0cb811f006d013e04980f900520a7c15682b7056a059c0db82a6805704fc03680a102b604e2014c0930052064c027833906620c9c18f802b0439013e01480930326013c1998329064208740f581d10139013e049819302ce03cc0d480a70162085c10881d103ce0144181821d05f100ae0f68219035e0b22014c02b062e0ccc0368093061200a40ed81ed009d02860d5821103ce01b409c813702c206440d8402b81260694015830f062a0c4c0b380e301f20c32015c1a500560c1c19880ab01d2052a015c09301f2059c01580e9014100ae0b381ab0422086c0f381c900560b1c03681cf0295013e07c804e81630c8c19280e30639029e17082e5034e0b6a050c30305fa038c17c404f865a0ccc0278320813b0bac18480510651024e07981c3071101ae03581be80eb05ac058405980e6016201ec0b70125006e01e80eb0442006a028c0d700a101a61c6837d01ee0dda02cc05904ce037414d405780ea01dc1a0403381b60afa016c00701f2067c02b802d0066029c083806880e7033406f80db058901be013827101aa09e2004c09b00de0022034c35d06d2060c1b2405f813203c4050400b80160452004c09d0011015e0168068806f037c0e682110359000e0ec8056800300040018072806700dc0198132807b075c0f4806d007a04dc0b0805e80df01bc06240b98422044a058c0dd012e0752049c0ed01f6057a00dc175075206cc07281bb02da006c1d481750366039416681b9017e065c17d800f05fd023e0b3821502e501c606780eb0736) (ReplayFast.packedGroup 0 0x1800d0002070c0788396800300240e18007000a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9080 : (runProg 5 (evenMask 217) (s9080,get4 s9080 0) p9080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h47 h64 h78 h79 h86 h87 h91 h96 h109 h112 h120 h122 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u94 := (R (R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96) u126 126)
  have u110 := (R (R (R (R (R Z2397 u78 78) u106 106) u109 109) u112 112) u126 126)
  have good : Claims4 f s9080 := ⟨⟨⟨⟨⟨(R u65 Z20 65),Z3828,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u79 Z737 79),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1802,(R (R Z5479 u91 91) u126 126),Z1802,Z1802⟩,⟨(R u117 (R u87 Z2848 87) 117),(R (R Z7740 u64 64) u94 94),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u68 Z162 68),Z3882,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u87 Z1181 87),(R (R Z4853 u78 78) u114 114),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2145,(R (R Z5736 u112 112) u126 126),Z2145,Z2145⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u87 (R u79 Z327 79) 87),(R (R Z4166 u86 86) u114 114),(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1472,(R (R (R Z5086 u86 86) u90 90) u126 126),Z1472,Z1472⟩,⟨(R u79 Z2447 79),(R (R (R Z6844 u46 46) u94 94) u110 110),(R u79 Z2447 79),(R u79 Z2447 79)⟩,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u4 Z548 4),(R (R Z4678 u114 114) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1518,(R (R Z5383 u90 90) u112 112),Z1518,Z1518⟩,⟨(R u53 Z2735 53),(R (R (R Z7452 u16 16) u64 64) u94 94),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3837,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z752 79),(R (R (R Z4811 u78 78) u91 91) u126 126),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u53 Z1885 53),(R (R (R Z5492 u91 91) u112 112) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2920 57),(R (R (R (R Z7765 u46 46) u64 64) u94 94) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z166 68),(R (R Z3980 u78 78) u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u57 Z1239 57),(R (R Z4872 u78 78) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2199,(R (R (R Z5772 u106 106) u112 112) u126 126),Z2199,Z2199⟩,(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u68 Z377 68),(R (R Z4298 u90 90) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1499 u89 89) u125 125),(R (R (R Z5174 u86 86) u112 112) u120 120),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R (R Z7078 u16 16) u46 46) u110 110),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3339⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4758 u78 78) u86 86) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1554 32),(R (R (R Z5395 u90 90) u109 109) u126 126),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u53 Z2757 53),(R (R (R Z7484 u16 16) u46 46) u110 110),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3873,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z917,(R Z4817 u78 78),Z917,Z917⟩,⟨Z2025,Z5558,Z2025,Z2025⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z170 68),(R (R Z4036 u78 78) u120 120),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1310 u58 58),(R (R (R Z4881 u78 78) u109 109) u126 126),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2249,(R (R (R Z5819 u109 109) u112 112) u120 120),Z2249,Z2249⟩,(R (R Z3183 u46 46) u58 58)⟩,⟨⟨Z459,(R (R Z4346 u91 91) u114 114),Z459,Z459⟩,⟨Z1508,(R (R Z5318 u90 90) u91 91),Z1508,Z1508⟩,⟨(R (R Z2660 u113 113) u123 123),(R (R (R Z7169 u46 46) u64 64) u110 110),(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,Z3566⟩,⟨⟨(R u79 Z639 79),(R (R (R Z4766 u78 78) u86 86) u126 126),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u87 Z1594 87),(R (R Z5417 u90 90) u126 126),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨(R u53 Z2809 53),(R (R (R Z7527 u46 46) u94 94) u110 110),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3878,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z4822 u78 78) u120 120),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2038,(R Z5577 u120 120),Z2038,Z2038⟩,(R u57 Z3012 57)⟩,⟨⟨(R u68 Z174 68),(R (R Z4126 u86 86) u90 90),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R Z4888 u78 78) u112 112),(R (R (R Z1441 u90 90) u91 91) u96 96),(R (R (R Z1441 u90 90) u91 91) u96 96)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R (R Z5848 u112 112) u120 120) u126 126),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R Z515 u15 15),(R (R Z4562 u106 106) u112 112),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u32 Z1513 32),(R (R Z5338 u90 90) u126 126),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u53 Z2721 53),(R (R Z7361 u64 64) u94 94),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3594⟩,⟨⟨Z669,(R (R (R Z4797 u78 78) u90 90) u126 126),Z669,Z669⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5457 u91 91) u112 112),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u117 Z2844 117),(R (R (R Z7693 u46 46) u94 94) u110 110),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3829,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u79 Z738 79),(R (R (R Z4806 u78 78) u91 91) u112 112),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1805,(R (R (R Z5481 u91 91) u109 109) u112 112),Z1805,Z1805⟩,⟨Z2878,(R (R Z7758 u64 64) u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z163 68),Z3884,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1182,(R (R Z4855 u78 78) u120 120),Z1182,Z1182⟩,⟨Z2151,(R (R Z5754 u106 106) u112 112),Z2151,Z2151⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z341 4),(R (R Z4174 u86 86) u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z5087 u86 86) u90 90),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R (R Z2448 u109 109) u112 112),(R (R (R Z6880 u46 46) u64 64) u110 110),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,(R (R (R (R Z3314 u96 96) u112 112) u120 120) u126 126)⟩,⟨⟨(R u68 Z583 68),(R Z4730 u126 126),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1519,(R (R Z5388 u90 90) u126 126),Z1519,Z1519⟩,⟨(R u53 Z2736 53),(R (R (R Z7464 u16 16) u46 46) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3841,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u79 Z753 79),(R (R Z4812 u78 78) u91 91),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u117 Z1909 117),(R (R Z5499 u91 91) u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u57 Z2921 57),(R (R (R Z7767 u47 47) u64 64) u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z167 68),(R Z3996 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u57 Z1248 57),(R (R Z4874 u78 78) u126 126),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2238 u105 105) u123 123),(R Z5795 u109 109),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u68 Z379 68),(R (R Z4306 u90 90) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u32 Z1502 32),(R (R (R Z5176 u86 86) u112 112) u126 126),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7084,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3341⟩,⟨⟨Z599,(R (R Z4759 u78 78) u86 86),Z599,Z599⟩,⟨(R u32 Z1557 32),(R (R (R Z5401 u90 90) u112 112) u126 126),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u53 Z2762 53),(R (R (R (R Z7485 u16 16) u46 46) u64 64) u110 110),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3874,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u87 Z956 87),(R (R Z4818 u78 78) u109 109),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2028,(R (R Z5559 u109 109) u112 112),Z2028,Z2028⟩,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u68 Z171 68),(R (R Z4044 u78 78) u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1311 u58 58),(R (R Z4884 u78 78) u112 112),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R (R Z5821 u109 109) u112 112) u126 126),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,Z3211⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4354 u91 91) u120 120),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1510,(R (R (R Z5325 u90 90) u91 91) u126 126),Z1510,Z1510⟩,⟨(R (R Z2665 u113 113) u123 123),(R (R (R Z7253 u46 46) u94 94) u110 110),(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,Z3570⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4788 u78 78) u90 90),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u79 Z1595 79),(R Z5422 u91 91),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨(R u53 Z2817 53),(R (R (R Z7648 u46 46) u94 94) u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3879,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z4824 u78 78) u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5586 u126 126),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,(R u57 Z3014 57)⟩,⟨⟨(R u1 Z186 1),(R (R Z4130 u86 86) u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1469,(R (R Z4894 u78 78) u120 120),Z1469,Z1469⟩,⟨(R Z2320 u46 46),(R (R Z5864 u120 120) u126 126),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z523,(R (R Z4574 u106 106) u120 120),Z523,Z523⟩,⟨(R u32 Z1514 32),(R (R Z5366 u90 90) u112 112),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u53 Z2724 53),(R (R (R Z7394 u46 46) u64 64) u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3595⟩,⟨⟨(R u79 Z732 79),(R (R Z4799 u78 78) u91 91),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R Z5460 u91 91) u120 120),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R (R Z7696 u64 64) u94 94),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z740 79),(R (R (R Z4807 u78 78) u91 91) u114 114),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1808,(R (R (R Z5486 u91 91) u109 109) u126 126),Z1808,Z1808⟩,⟨(R Z2881 u64 64),(R (R (R Z7759 u46 46) u94 94) u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z164 68),Z3885,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u32 Z1197 32),(R (R Z4857 u78 78) u126 126),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2189,(R (R (R Z5761 u106 106) u109 109) u112 112),Z2189,Z2189⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z371 68),(R (R Z4254 u90 90) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z5113 u86 86) u126 126),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R Z6997 u46 46) u94 94) u110 110),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,Z3331⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4752 u78 78) u86 86) u90 90),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1520,(R (R (R Z5390 u90 90) u109 109) u112 112),Z1520,Z1520⟩,⟨(R u117 Z2744 117),(R (R (R Z7475 u16 16) u46 46) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3854,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R Z4815 u78 78),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u117 Z1913 117),(R Z5535 u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u57 Z2922 57),(R (R (R Z7793 u46 46) u64 64) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z168 68),(R Z4008 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1300,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1300,Z1300⟩,⟨(R (R Z2241 u105 105) u123 123),(R (R Z5800 u112 112) u126 126),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4310 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1503 32),(R (R Z5183 u86 86) u120 120),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2635,(R (R (R Z7133 u46 46) u94 94) u110 110),Z2635,Z2635⟩,Z3385⟩,⟨⟨Z609,(R (R (R Z4761 u78 78) u86 86) u112 112),Z609,Z609⟩,⟨(R u32 Z1560 32),(R (R (R Z5413 u90 90) u120 120) u126 126),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2806,(R Z7502 u94 94),Z2806,Z2806⟩,Z3739⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3875,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4819 u78 78) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2029,(R (R Z5568 u112 112) u120 120),Z2029,Z2029⟩,(R u57 Z3010 57)⟩,⟨⟨(R u68 Z172 68),(R Z4046 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1347,(R (R (R Z4885 u78 78) u112 112) u120 120),Z1347,Z1347⟩,⟨(R (R Z2316 u46 46) u47 47),(R (R Z5828 u109 109) u120 120),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R Z4366 u91 91),(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨(R u32 Z1511 32),(R Z5331 u90 90),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2666,(R (R Z7256 u64 64) u94 94),Z2666,Z2666⟩,Z3589⟩,⟨⟨Z657,(R (R (R Z4792 u78 78) u90 90) u112 112),Z657,Z657⟩,⟨(R u87 (R u79 Z1599 79) 87),(R (R Z5423 u91 91) u109 109),(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨(R u53 Z2820 53),(R (R Z7651 u64 64) u94 94),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3880,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),(R Z4825 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u57 Z2089 57),(R (R Z5710 u106 106) u112 112),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u124 (R u122 Z3091 122) 124)⟩,⟨⟨(R (R Z302 u15 15) u23 23),(R (R Z4150 u86 86) u106 106),(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨Z1470,(R (R (R Z4899 u78 78) u120 120) u126 126),Z1470,Z1470⟩,⟨(R u79 Z2445 79),(R Z5865 u120 120),(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3247⟩,⟨⟨(R u79 Z526 79),(R (R Z4582 u106 106) u126 126),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u32 Z1515 32),(R (R Z5371 u90 90) u126 126),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u53 Z2728 53),(R (R (R Z7430 u16 16) u46 46) u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3596⟩,⟨⟨(R u79 Z734 79),(R (R Z4802 u78 78) u91 91),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R Z5474 u91 91) u112 112),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨(R u117 Z2846 117),(R (R (R Z7729 u46 46) u64 64) u110 110),(R u117 Z2846 117),(R u117 Z2846 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z741 79),(R (R Z4808 u78 78) u91 91),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u68 Z1862 68),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2883 u64 64),(R (R (R (R Z7763 u46 46) u47 47) u94 94) u110 110),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z165 68),Z3886,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z4861 u78 78) u106 106) u112 112),(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2193,(R (R (R Z5770 u106 106) u112 112) u120 120),Z2193,Z2193⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z372 68),(R (R Z4290 u90 90) u114 114),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5165 u86 86) u109 109) u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R Z7000 u64 64) u94 94),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,Z3337⟩,⟨⟨(R u68 Z589 68),(R (R Z4754 u78 78) u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1553,(R (R (R Z5393 u90 90) u109 109) u120 120),Z1553,Z1553⟩,⟨(R u53 Z2755 53),(R (R (R Z7479 u16 16) u46 46) u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3861,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z882,(R (R Z4816 u78 78) u106 106),Z882,Z882⟩,⟨Z1977,(R Z5552 u112 112),Z1977,Z1977⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z169 68),(R (R Z4020 u78 78) u109 109),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1302,(R (R (R Z4879 u78 78) u109 109) u120 120),Z1302,Z1302⟩,⟨Z2243,(R Z5816 u126 126),Z2243,Z2243⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z4330 u91 91) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1504 32),(R (R (R Z5317 u90 90) u91 91) u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2639,(R (R Z7136 u64 64) u94 94),Z2639,Z2639⟩,Z3425⟩,⟨⟨(R u79 Z637 79),(R (R (R Z4764 u78 78) u86 86) u120 120),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R (R Z5414 u90 90) u120 120),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨(R u53 Z2808 53),Z7514,(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3876,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1032 53),(R (R Z4820 u78 78) u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2030,(R (R Z5570 u112 112) u126 126),Z2030,Z2030⟩,(R u57 Z3011 57)⟩,⟨⟨(R u68 Z173 68),(R Z4048 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1395 32),(R (R (R Z4887 u78 78) u112 112) u126 126),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z5837 u109 109) u126 126),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z514 u15 15),(R Z4514 u106 106),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 Z1512 32),(R (R Z5332 u90 90) u109 109),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2667,(R (R (R Z7358 u46 46) u94 94) u110 110),Z2667,Z2667⟩,Z3591⟩,⟨⟨Z658,(R (R Z4794 u78 78) u90 90),Z658,Z658⟩,⟨(R u32 Z1611 32),(R (R Z5429 u91 91) u126 126),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u117 Z2843 117),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3881,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u87 Z1179 87),(R (R Z4852 u78 78) u112 112),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u57 Z2095 57),(R (R Z5734 u112 112) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u124 Z3095 124)⟩,⟨⟨(R Z304 u23 23),(R (R Z4158 u86 86) u109 109),(R Z304 u23 23),(R Z304 u23 23)⟩,⟨Z1471,(R (R Z5074 u86 86) u90 90),Z1471,Z1471⟩,⟨(R u79 Z2446 79),(R (R (R Z6553 u46 46) u94 94) u110 110),(R u79 Z2446 79),(R u79 Z2446 79)⟩,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u79 Z532 79),(R Z4586 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u32 Z1516 32),(R (R Z5382 u90 90) u109 109),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u53 Z2729 53),(R (R (R (R Z7449 u16 16) u46 46) u94 94) u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3614⟩,⟨⟨(R u79 Z735 79),(R (R Z4804 u78 78) u91 91),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1765,(R (R Z5477 u91 91) u120 120),Z1765,Z1765⟩,⟨(R u117 (R u87 Z2847 87) 117),(R (R (R Z7737 u46 46) u94 94) u110 110),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,Z3827⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9080 ok9080)
