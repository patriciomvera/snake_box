import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s39631 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424565) (lf 855785094336938006) (lf 90117)) (node (lf 127004935774371) (lf 117656670355540) (lf 127004935774371) (lf 127004935774371)) (node (lf 14564270279) (lf 1135039055815114806) (lf 14564270279) (lf 14564270279)) (node (lf 9076870067985174806694) (lf 1022435876628267088) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1646761) (lf 3539301) (lf 8560081971703559094304) (lf 1646761)) (node (lf 105015105904783) (lf 1135039056419192944) (lf 105015105904783) (lf 105015105904783)) (node (lf 62128917192781) (lf 1117010363385823308) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194661) (lf 6125057699778824273932) (lf 7584194661) (lf 7584194661))) (node (node (lf 1220629) (lf 963865986829303854) (lf 882809991709884454) (lf 1220629)) (node (lf 11437512781245968695334) (lf 9298122879135705120814) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 972895731106496662) (lf 9150593984532266614870) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2007219) (lf 5903651735997144842254) (lf 2007219) (lf 2007219))) (node (node (lf 6241624085) (lf 136347495350279) (lf 936857586895552582) (lf 6241624085)) (node (lf 12685090977) (lf 8486511179185817124916) (lf 12685090977) (lf 12685090977)) (node (lf 1843297) (lf 124804502634516) (lf 1843297) (lf 1843297)) (node (lf 1711436585126035516) (lf 693635712783958036) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 1335435) (lf 3506491) (lf 990874387702579222) (lf 1335435)) (node (lf 3825606697) (lf 138546787287045) (lf 3825606697) (lf 3825606697)) (node (lf 13893197963) (lf 8855364999165921312826) (lf 13893197963) (lf 13893197963)) (node (lf 108807456308923179341512744) (lf 6051171644292049518604) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 79174300680324) (lf 3441009) (lf 8560172043696106668064) (lf 79174300680324)) (node (lf 11216124826914795094032) (lf 837765192095285294) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 8855446076609906933904) (lf 1135043453861691468) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 925807) (lf 828739303558807564) (lf 925807) (lf 925807))) (node (node (lf 83573018345606) (lf 837768495797583924) (lf 103365904662576) (lf 83573018345606)) (node (lf 12416622745) (lf 98961147215924) (lf 12416622745) (lf 12416622745)) (node (lf 103971162662587912732344344) (lf 8855473106447699329120) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 7852564565) (lf 6936714440123032567822) (lf 7852564565) (lf 7852564565))) (node (node (lf 6375530511) (lf 1026922978548154426) (lf 114362363281476) (lf 6375530511)) (node (lf 13624729795) (lf 1008908577555300406) (lf 13624729795) (lf 13624729795)) (node (lf 123709890896033) (lf 846761398985261082) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195139) (lf 96766955749396) (lf 3195139) (lf 3195139)))) (node (node (node (lf 188423) (lf 3457359) (lf 91269800181786) (lf 188423)) (node (lf 483371) (lf 1026943867054456839) (lf 483371) (lf 483371)) (node (lf 100344827939109294114897932) (lf 8412724206189379584058) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 136904835899561) (lf 8559955859918876213260) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1140973581) (lf 3506553) (lf 7969741127546529169444) (lf 1140973581)) (node (lf 12550824099) (lf 8412553062806469427246) (lf 12550824099) (lf 12550824099)) (node (lf 51133264076869) (lf 9298167932724164952142) (lf 51133264076869) (lf 51133264076869)) (node (lf 1974385) (lf 8117450174931155845132) (lf 1974385) (lf 1974385))) (node (node (lf 10805780631) (lf 1026919680147488820) (lf 104465953439800) (lf 10805780631)) (node (lf 105015911276699) (lf 8855274923874838855732) (lf 105015911276699) (lf 105015911276699)) (node (lf 9150593986187843141784) (lf 666609717308719116) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 974935) (lf 846754801579950094) (lf 974935) (lf 974935))) (node (node (lf 2617548835) (lf 5637767175) (lf 120960238452816) (lf 2617548835)) (node (lf 56630687899719) (lf 963883575726948406) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280644) (lf 1022408385884373028) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326229) (lf 936830092662407188) (lf 3326229) (lf 3326229)))) (node (node (node (lf 598057) (lf 3178841) (lf 114359544709146) (lf 598057)) (node (lf 11068532859376584917004) (lf 1117018059967332357) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 131405666967695) (lf 963883575726948428) (lf 131405666967695) (lf 131405666967695)) (node (lf 811083) (lf 8117261023746805940236) (lf 811083) (lf 811083))) (node (node (lf 14026940557) (lf 3539327) (lf 12752027684) (lf 14026940557)) (node (lf 103915996995749) (lf 8265069182209072152622) (lf 103915996995749) (lf 103915996995749)) (node (lf 48934106488855) (lf 1035951066443415636) (lf 48934106488855) (lf 48934106488855)) (node (lf 1085498367919390896) (lf 5903624714399380570126) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214813709) (lf 5100716039) (lf 12752224316) (lf 2214813709)) (node (lf 8389107765) (lf 8486430114392524308532) (lf 8389107765) (lf 8389107765)) (node (lf 68725718556749) (lf 1022407284896333838) (lf 68725718556749) (lf 68725718556749)) (node (lf 136905775456473) (lf 9530228750) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1026913085091496068) (lf 113255335444485) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466154191170060422) (lf 1080981565829988406) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273252903) (lf 1022420481854636088) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162407) (lf 7969714098252183502870) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548871) (lf 3408183) (lf 846759199626461206) (lf 548871)) (node (lf 8486285992611741450374) (lf 123154362794068) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638012101) (lf 963872580610654266) (lf 15638012101) (lf 15638012101)) (node (lf 57731273498697) (lf 1022438076188426328) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 11476770955) (lf 3457383) (lf 101165807632416) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 1135043453861691399) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 101553901350691461164236816) (lf 1080987063388209228) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389501029) (lf 90169349013516) (lf 8389501029) (lf 8389501029))) (node (node (lf 83418980840614172431630340) (lf 1035923580733145134) (lf 12752044070) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 9298167915131978907694) (lf 1515577) (lf 1515577)) (node (lf 1108003719927611542) (lf 9150611998930776129622) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1859795) (lf 84671925010446) (lf 1859795) (lf 1859795))) (node (node (lf 10478164998020239933452) (lf 138547525812278) (lf 13960200272) (lf 10478164998020239933452)) (node (lf 104466222612656) (lf 8486529193584326639668) (lf 104466222612656) (lf 104466222612656)) (node (lf 53332690018337) (lf 1022407285433204758) (lf 53332690018337) (lf 53332690018337)) (node (lf 139104127525053) (lf 6936696429023057936404) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1597603) (lf 3195205) (lf 127553416003606) (lf 1597603)) (node (lf 11879653543) (lf 1008923973335646294) (lf 11879653543) (lf 11879653543)) (node (lf 44535388921869) (lf 1008908577555513402) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789404901) (lf 8117206980551277395980) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3154255887) (lf 3359091) (lf 936836689732173856) (lf 3154255887)) (node (lf 16174686383) (lf 963865983540707374) (lf 16174686383) (lf 16174686383)) (node (lf 5704933443) (lf 1080977167783460942) (lf 5704933443) (lf 5704933443)) (node (lf 7449927759) (lf 8117414146134136815628) (lf 7449927759) (lf 7449927759))) (node (node (lf 1253401) (lf 927840488210939956) (lf 12752126000) (lf 1253401)) (node (lf 1116994424494424216) (lf 1008905279020384308) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103972048137830297449857048) (lf 9298240000213807661152) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16712114405) (lf 738668410522861582) (lf 16712114405) (lf 16712114405))) (node (node (lf 1288081172219478030) (lf 1080966172666970117) (lf 120959433146436) (lf 1288081172219478030)) (node (lf 55530505150531) (lf 1116994970222805046) (lf 55530505150531) (lf 55530505150531)) (node (lf 123709823844512) (lf 1022408385615937568) (lf 123709823844512) (lf 123709823844512)) (node (lf 3482023) (lf 855787293226008596) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1237127) (lf 3260753) (lf 96767358402586) (lf 1237127)) (node (lf 12550791339) (lf 1080987064797626464) (lf 12550791339) (lf 12550791339)) (node (lf 44535523106831) (lf 9298167921729048674362) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052579048063144) (lf 6124994649384040972300) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 2214731789) (lf 3391869) (lf 855785095276462116) (lf 2214731789)) (node (lf 31339638579237) (lf 9297996778346138517550) (lf 31339638579237) (lf 31339638579237)) (node (lf 51132995510293) (lf 8855473096552094679118) (lf 51132995510293) (lf 51132995510293)) (node (lf 13577312605488510992432) (lf 108861046964236) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12416393365) (lf 1080962875541815348) (lf 936849883871707192) (lf 12416393365)) (node (lf 855787295844155546) (lf 98961684267060) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14765670602) (lf 1022405085738827788) (lf 14765670602) (lf 14765670602)) (node (lf 7986667575) (lf 936853185627815950) (lf 7986667575) (lf 7986667575))) (node (node (lf 11476983971) (lf 125351037075461) (lf 120960775323736) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 1117005965339246646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 134706081112293) (lf 1044959919126413348) (lf 134706081112293) (lf 134706081112293)) (node (lf 3293463) (lf 120956211920916) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1253511) (lf 3318163) (lf 10335535130) (lf 1253511)) (node (lf 1433647) (lf 1135032459349426276) (lf 1433647) (lf 1433647)) (node (lf 936862535504150670) (lf 1135020364117164108) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1958125) (lf 6051252709085342334988) (lf 1958125) (lf 1958125))) (node (node (lf 7674638256168252850316) (lf 138547525812229) (lf 118758262374436) (lf 7674638256168252850316)) (node (lf 134702591025317) (lf 9298086850338686091310) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511432038939215151126) (lf 1035953265466703956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 958563) (lf 666610816484802574) (lf 958563) (lf 958563))) (node (node (lf 4093861909) (lf 117653515976709) (lf 107764756545596) (lf 4093861909)) (node (lf 139100906021045) (lf 963869282075836468) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980386013) (lf 1022435872199081998) (lf 16980386013) (lf 16980386013)) (node (lf 136905641107641) (lf 6789077440436839301140) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1368103) (lf 963883579015348302) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1035951066443415606) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 15235219512) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457325) (lf 6125057705276382412822) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3178809) (lf 12751912982) (lf 1204357)) (node (lf 1384489) (lf 126450682986501) (lf 1384489) (lf 1384489)) (node (lf 1663051) (lf 1080966172667117626) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 15235514460) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13624270987) (lf 3359083) (lf 103364830920736) (lf 13624270987)) (node (lf 8781505959233624260750) (lf 810743595539005486) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085573265) (lf 1080989262411497548) (lf 123709085573265) (lf 123709085573265)) (node (lf 1024109) (lf 747674510265991180) (lf 1024109) (lf 1024109))) (node (node (lf 98966046916740) (lf 1116988374160179246) (lf 120957419880486) (lf 98966046916740)) (node (lf 66524279136297) (lf 9298185929530488422446) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526963769431) (lf 9298194958719975735382) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 855771899660337166) (lf 2007157) (lf 2007157))) (node (node (lf 2214813711) (lf 102260219002885) (lf 120959030509660) (lf 2214813711)) (node (lf 103366442483872) (lf 9150620987438333214772) (lf 103366442483872) (lf 103366442483872)) (node (lf 53332555735073) (lf 1022435872735952918) (lf 53332555735073) (lf 53332555735073)) (node (lf 139104060407996) (lf 87970862596116) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 172037) (lf 3211591) (lf 7969714100451206758426) (lf 172037)) (node (lf 12416524453) (lf 1035945570965700694) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 1116994970223018042) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404873) (lf 5903624713299868942348) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 113811198713999) (lf 3506547) (lf 118757993938976) (lf 113811198713999)) (node (lf 1080961229026295952) (lf 1080959575597170734) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14430134467) (lf 8486466157483194499150) (lf 14430134467) (lf 14430134467)) (node (lf 7449731119) (lf 882809989965053964) (lf 7449731119) (lf 7449731119))) (node (node (lf 5972893719) (lf 98965106884660) (lf 118759067680816) (lf 5972893719)) (node (lf 1414163272302936090) (lf 1116991671687888948) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 136903762043081) (lf 9150666049822886068324) (lf 136903762043081) (lf 136903762043081)) (node (lf 16443547829) (lf 7305703364793423233038) (lf 16443547829) (lf 16443547829))) (node (node (lf 794657) (lf 1135009369000722437) (lf 118760544075846) (lf 794657)) (node (lf 97926681115941660810297348) (lf 117653516156982) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827491) (lf 124807321747488) (lf 827491) (lf 827491)) (node (lf 3178761) (lf 882809990501924884) (lf 3178761) (lf 3178761)))) (node (node (node (lf 598023) (lf 3424597) (lf 101165404979226) (lf 598023)) (node (lf 3288686629) (lf 1117015861816655968) (lf 3288686629) (lf 3288686629)) (node (lf 100949364644900102929465414) (lf 9298185936127558189114) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052578913616040) (lf 675616916227932172) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5436088337) (lf 3506557) (lf 7231970443788607258660) (lf 5436088337)) (node (lf 33538930286613) (lf 1008901980485681198) (lf 33538930286613) (lf 33538930286613)) (node (lf 102762974708232082422267924) (lf 9298276019115222040654) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507191877809) (lf 972854491634925580) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14564139161) (lf 1116991672695062580) (lf 120958627840056) (lf 14564139161)) (node (lf 4094124085) (lf 1035926877187440692) (lf 4094124085) (lf 4094124085)) (node (lf 14094516378) (lf 1022420478901846028) (lf 14094516378) (lf 14094516378)) (node (lf 136356019618006) (lf 107761669537806) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 6778298403) (lf 131948912148485) (lf 127558113624156) (lf 6778298403)) (node (lf 127007486189767) (lf 125351037141046) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108474179749) (lf 1022435873809694758) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490077) (lf 855768601662275606) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1253509) (lf 3473761) (lf 855774099891585056) (lf 1253509)) (node (lf 91277957880799342247591950) (lf 1117019159478976517) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1071970524325265550) (lf 126450682986572) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1958115) (lf 6936696424625011425292) (lf 1958115) (lf 1958115))) (node (node (lf 10403094675) (lf 837765197128482862) (lf 855780697364103206) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 1035923578652622894) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441748167) (lf 1080990361923141716) (lf 119311441748167) (lf 119311441748167)) (node (lf 974931) (lf 6124994650483552600078) (lf 974931) (lf 974931))) (node (node (lf 2214764557) (lf 125353251864630) (lf 118759872987196) (lf 2214764557)) (node (lf 12819316910) (lf 1080962874132299828) (lf 12819316910) (lf 12819316910)) (node (lf 6510338135) (lf 1022405086275698708) (lf 6510338135) (lf 6510338135)) (node (lf 1121531563521802424) (lf 8117243013746342936596) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 30239724199971) (lf 1080977167783411717) (lf 30239724199971) (lf 30239724199971)) (node (lf 5436416069) (lf 1035953265466703926) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 15235252284) (lf 128108608413863) (lf 128108608413863)) (node (lf 3408175) (lf 738672808569372694) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 936831192174034966) (lf 1204359)) (node (lf 7046766631) (lf 136347495596037) (lf 7046766631) (lf 7046766631)) (node (lf 5302214723) (lf 7896134307331279798330) (lf 5302214723) (lf 5302214723)) (node (lf 66527500738633) (lf 15571116136) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1155085) (lf 3539307) (lf 1044939577892864032) (lf 1155085)) (node (lf 7583703087) (lf 8412526041208705155118) (lf 7583703087) (lf 7583703087)) (node (lf 1080987069898670280) (lf 1117019159478976588) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16980484325) (lf 7674638245168773726220) (lf 16980484325) (lf 16980484325))) (node (node (lf 5838659603) (lf 98964972421172) (lf 101166881374256) (lf 5838659603)) (node (lf 94300641405253634983526424) (lf 9150666020136072118318) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426865689) (lf 8486529217773582450784) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121131061) (lf 720654012013346830) (lf 8121131061) (lf 8121131061))) (node (node (lf 6375612431) (lf 1008908577555300357) (lf 108864805060676) (lf 6375612431)) (node (lf 5570617411) (lf 9298276004821570879540) (lf 5570617411) (lf 5570617411)) (node (lf 12986944728738600452128) (lf 1044959918186889238) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 25636552798) (lf 90169885884436) (lf 25636552798) (lf 25636552798)))) (node (node (node (lf 1220741) (lf 3440973) (lf 6936714446720102334490) (lf 1220741)) (node (lf 15637881001) (lf 1117010364392734806) (lf 15637881001) (lf 15637881001)) (node (lf 100344237589254090412032012) (lf 8486466146488078221370) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136905372803301) (lf 855765302456254476) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7600842263877932630150) (lf 3408249) (lf 127554087092256) (lf 7600842263877932630150)) (node (lf 3959873587) (lf 7600896323561772761134) (lf 3959873587) (lf 3959873587)) (node (lf 51133264076883) (lf 8412724217184495861838) (lf 51133264076883) (lf 51133264076883)) (node (lf 16040911055) (lf 104463000649740) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825475609) (lf 1008905281637974068) (lf 855787295641927736) (lf 3825475609)) (node (lf 105016045559979) (lf 7896044232040197341236) (lf 105016045559979) (lf 105016045559979)) (node (lf 1117015867454570696) (lf 9298240003512342544486) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8121147495) (lf 7305739393590442262542) (lf 8121147495) (lf 8121147495))) (node (node (lf 6509830161) (lf 113258623778892) (lf 127556637229126) (lf 6509830161)) (node (lf 125357547602052) (lf 131948912148534) (lf 125357547602052) (lf 125357547602052)) (node (lf 1859779) (lf 1022438072430329888) (lf 1859779) (lf 1859779)) (node (lf 3293449) (lf 12751896596) (lf 3293449) (lf 3293449)))) (node (node (node (lf 598021) (lf 3359063) (lf 104463940173850) (lf 598021)) (node (lf 4094042125) (lf 1135030260326170720) (lf 4094042125) (lf 4094042125)) (node (lf 114912858300615) (lf 9150666026733141884986) (lf 114912858300615) (lf 114912858300615)) (node (lf 892971) (lf 6789095450437302304780) (lf 892971) (lf 892971))) (node (node (lf 11879456911) (lf 3408255) (lf 972881984123240484) (lf 11879456911)) (node (lf 93091568025198314593337364) (lf 1116988373153185838) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 52232775721043) (lf 1080981565829988436) (lf 52232775721043) (lf 52232775721043)) (node (lf 132506789224625) (lf 9396011020) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12550627475) (lf 102263507337270) (lf 936853188714823740) (lf 12550627475)) (node (lf 8389107771) (lf 927840484922605620) (lf 8389107771) (lf 8389107771)) (node (lf 6510321749) (lf 1044959917515800588) (lf 6510321749) (lf 6510321749)) (node (lf 13872496543863466164280) (lf 972855591146553358) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 125905424130211) (lf 136348502523980) (lf 125905424130211) (lf 125905424130211)) (node (lf 127008023044291) (lf 138546787287094) (lf 127008023044291) (lf 127008023044291)) (node (lf 8707908163813707907236) (lf 1022425978875985968) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3522847) (lf 6051252714582900473878) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1384593) (lf 3391845) (lf 747685505382268960) (lf 1384593)) (node (lf 97318524510351) (lf 1135033558995271782) (lf 97318524510351) (lf 97318524510351)) (node (lf 53331750412361) (lf 1008923970718318668) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859755) (lf 7969714092754625363980) (lf 1859755) (lf 1859755))) (node (node (lf 12013723795) (lf 95666437783598) (lf 8560118003799113007142) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 8265105211006091182126) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 1135039055815114836) (lf 135804250415255) (lf 135804250415255)) (node (lf 13651122103079349665842) (lf 7969669057857863204878) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 6241394701) (lf 131948911968263) (lf 127555966140476) (lf 6241394701)) (node (lf 12819308721) (lf 8855401024664405458996) (lf 12819308721) (lf 12819308721)) (node (lf 6376054863) (lf 1022418280415428628) (lf 6376054863) (lf 6376054863)) (node (lf 2072701) (lf 6789095454835348815892) (lf 2072701) (lf 2072701))) (node (node (lf 88858040197222780681601030) (lf 1135020364117164037) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047094345) (lf 1080990361923141686) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394310) (lf 1022435875957178438) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3260721) (lf 8560036930209727168534) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 548869) (lf 3473717) (lf 101165136543766) (lf 548869)) (node (lf 127005338443943) (lf 117656804573268) (lf 127005338443943) (lf 127005338443943)) (node (lf 15638012103) (lf 1135043453861691446) (lf 15638012103) (lf 15638012103)) (node (lf 1908841) (lf 124808529166416) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793767374980) (lf 3359079) (lf 96767761055776) (lf 7379454317793767374980)) (node (lf 105015105872015) (lf 1135039056553410672) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843418129) (lf 1135024762163740748) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389533805) (lf 6936714439023520940044) (lf 8389533805) (lf 8389533805))) (node (node (lf 5704425491) (lf 1008901982968873006) (lf 972881984257458214) (lf 5704425491)) (node (lf 11437512781245968695318) (lf 8412724199592309817390) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1108004270019068054) (lf 9298167937122211463254) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2023651) (lf 855768601125404686) (lf 2023651) (lf 2023651))) (node (node (lf 6241624077) (lf 138546787041285) (lf 108864402604102) (lf 6241624077)) (node (lf 12685025441) (lf 8855446060660679245876) (lf 12685025441) (lf 12685025441)) (node (lf 53332690051161) (lf 9932922900) (lf 53332690051161) (lf 53332690051161)) (node (lf 14020088509751603462204) (lf 8559982885914686996500) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1597579) (lf 3522875) (lf 120956346138646) (lf 1597579)) (node (lf 7046832169) (lf 138547391594580) (lf 7046832169) (lf 7046832169)) (node (lf 1663171) (lf 9150512904345811009594) (lf 1663171) (lf 1663171)) (node (lf 108807751456828358694338600) (lf 6124958620587021942796) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9463480452) (lf 3457393) (lf 107762877497376) (lf 9463480452)) (node (lf 11879702697) (lf 95662612332590) (lf 11879702697) (lf 11879702697)) (node (lf 1080987069898621072) (lf 963883575726997582) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7584211023) (lf 101164465455116) (lf 7584211023) (lf 7584211023))) (node (node (lf 963853893275631750) (lf 98961147199493) (lf 972881984928546864) (lf 963853893275631750)) (node (lf 16711622837) (lf 927840484519755828) (lf 16711622837) (lf 16711622837)) (node (lf 103972048137830297584173080) (lf 9150621011627589025888) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 7852564533) (lf 855774098683625486) (lf 7852564533) (lf 7852564533))) (node (node (lf 1288081172622163990) (lf 1026922976333217799) (lf 8560262135479863541828) (lf 1288081172622163990)) (node (lf 14161600707) (lf 1026922976333217846) (lf 14161600707) (lf 14161600707)) (node (lf 123709622460577) (lf 1022431474957811738) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293443) (lf 6936804515414115024916) (lf 3293443) (lf 3293443)))) (node (node (node (lf 319495) (lf 3490127) (lf 855780696558796826) (lf 319495)) (node (lf 3959808043) (lf 1035951066443415557) (lf 3959808043) (lf 3959808043)) (node (lf 1695823) (lf 8486511182484352008250) (lf 1695823) (lf 1695823)) (node (lf 136905372803273) (lf 81373255860236) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2214731791) (lf 3187075) (lf 91270471270436) (lf 2214731791)) (node (lf 12550824083) (lf 8486340039101441851438) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076821) (lf 8486529207877977800782) (lf 51133264076821) (lf 51133264076821)) (node (lf 62129856716849) (lf 882782499087351820) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12416393367) (lf 1035926879268028468) (lf 1044939579503476792) (lf 12416393367)) (node (lf 105015911211163) (lf 9150422829054728552500) (lf 105015911211163) (lf 105015911211163)) (node (lf 1117015867454455960) (lf 1022398488668962828) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 974903) (lf 103363622961166) (lf 974903) (lf 974903))) (node (node (lf 11208532131) (lf 9060384844) (lf 13959413840) (lf 11208532131)) (node (lf 56630687883331) (lf 1008919572671742006) (lf 56630687883331) (lf 56630687883331)) (node (lf 107598678076773038304280612) (lf 1022418281489170468) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162391) (lf 114359142055956) (lf 3162391) (lf 3162391)))) (node (node (node (lf 79791760605869320014184452) (lf 3211609) (lf 8117540254620284813338) (lf 79791760605869320014184452)) (node (lf 11068532865974057385996) (lf 1117018060839911524) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 113813078204559) (lf 1008919572671742028) (lf 113813078204559) (lf 113813078204559)) (node (lf 811051) (lf 693631314737446924) (lf 811051) (lf 811051))) (node (node (lf 11879587985) (lf 8925921287) (lf 107763145932836) (lf 11879587985)) (node (lf 103916265447589) (lf 8412643134799017001006) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641470535) (lf 1080987063388209236) (lf 52232641470535) (lf 52232641470535)) (node (lf 1085498367650955440) (lf 6051198666989325418510) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 4093911067) (lf 113258623778870) (lf 8117450201319434911804) (lf 4093911067)) (node (lf 1024061) (lf 8855364995867386429492) (lf 1024061) (lf 1024061)) (node (lf 6241820749) (lf 1022413881966198798) (lf 6241820749) (lf 6241820749)) (node (lf 136905775325369) (lf 127552879132686) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 8412526037914533249156) (lf 113258623828046) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489772093574) (lf 1117010363385823286) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798918) (lf 124807321944120) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3260711) (lf 8117288050842128351254) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548875) (lf 3424567) (lf 103364159832086) (lf 548875)) (node (lf 1035920284480454790) (lf 125351037140997) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564335817) (lf 1008908577555447866) (lf 14564335817) (lf 14564335817)) (node (lf 66528037642343) (lf 124809066037336) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 3539303) (lf 855787294031314976) (lf 13624254603)) (node (lf 8781442908838841073806) (lf 1135043454599921784) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 123709085573321) (lf 1117015860944044108) (lf 123709085573321) (lf 123709085573321)) (node (lf 7315693645) (lf 6936723446222775697420) (lf 7315693645) (lf 7315693645))) (node (node (lf 810731505810817156) (lf 1035923578652311559) (lf 936839988267057190) (lf 810731505810817156)) (node (lf 31339772813353) (lf 8486529190285791756334) (lf 31339772813353) (lf 31339772813353)) (node (lf 1777753) (lf 9298185951520720978006) (lf 1777753) (lf 1777753)) (node (lf 1859763) (lf 6051252710184853962766) (lf 1859763) (lf 1859763))) (node (node (lf 10478164998019837231116) (lf 102259682131973) (lf 118760007254104) (lf 10478164998019837231116)) (node (lf 104466222612640) (lf 8855464075059188760628) (lf 104466222612640) (lf 104466222612640)) (node (lf 53332689952801) (lf 1022413882503069718) (lf 53332689952801) (lf 53332689952801)) (node (lf 139104597410012) (lf 855771900062990356) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 6789122479731647971354) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 1026938369496236037) (lf 12416524455) (lf 12416524455)) (node (lf 51132458688581) (lf 1026922976333430842) (lf 51132458688581) (lf 51132458688581)) (node (lf 136904835916005) (lf 639588119208902668) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3154239499) (lf 3391859) (lf 114359947362336) (lf 3154239499)) (node (lf 132503030849681) (lf 1008901980485500974) (lf 132503030849681) (lf 132503030849681)) (node (lf 5704933395) (lf 1117005965339295822) (lf 5704933395) (lf 5704933395)) (node (lf 7449927727) (lf 846753702068322316) (lf 7449927727) (lf 7449927727))) (node (node (lf 1677910037) (lf 98961684070405) (lf 107763951239216) (lf 1677910037)) (node (lf 1531963) (lf 1026919677798301748) (lf 1531963) (lf 1531963)) (node (lf 123709622509769) (lf 9298276029010826690656) (lf 123709622509769) (lf 123709622509769)) (node (lf 16712114357) (lf 90169483231246) (lf 16712114357) (lf 16712114357))) (node (node (lf 1318945) (lf 1080966174076698682) (lf 13154107460) (lf 1318945)) (node (lf 55531042086981) (lf 1135009369000722486) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709823778976) (lf 1022413883174158368) (lf 123709823778976) (lf 123709823778976)) (node (lf 3514795) (lf 8117414150532183326740) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1368199) (lf 3342673) (lf 6936804518712649908250) (lf 1368199)) (node (lf 11745452171) (lf 1080987063388209159) (lf 11745452171) (lf 11745452171)) (node (lf 52232238784527) (lf 8486529196882861523002) (lf 52232238784527) (lf 52232238784527)) (node (lf 8855486620552901755048) (lf 6936651388628737638412) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288473613) (lf 3416479) (lf 7231952429390097743908) (lf 3288473613)) (node (lf 33538661834773) (lf 927837185985052718) (lf 33538661834773) (lf 33538661834773)) (node (lf 102762974726248130400632900) (lf 9298194954321929224270) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510795824) (lf 936825694615896076) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14563877013) (lf 1116991671687872517) (lf 114361557975096) (lf 14563877013)) (node (lf 846779546229620890) (lf 963869282075770932) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14765670554) (lf 1022407284762116108) (lf 14765670554) (lf 14765670554)) (node (lf 16712130791) (lf 990896381156360206) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013854883) (lf 125353251864652) (lf 14496284760) (lf 12013854883)) (node (lf 98531217821735768226848774) (lf 1135020364117164086) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 130307766132933) (lf 15235055652) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391773) (lf 9932881940) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1384583) (lf 3375457) (lf 127553684439066) (lf 1384583)) (node (lf 26941189349415) (lf 1135032459483644004) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781587041621250719886) (lf 117653516222540) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1941731) (lf 6125039685380314759180) (lf 1941731) (lf 1941731))) (node (node (lf 1204243) (lf 810743599364210734) (lf 120957285662756) (lf 1204243)) (node (lf 134702591025301) (lf 963865983540953134) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511405016791359471638) (lf 1080989262411497556) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 958547) (lf 81373390077966) (lf 958547) (lf 958547))) (node (node (lf 6241345557) (lf 117656670355510) (lf 108864268189756) (lf 6241345557)) (node (lf 16980091061) (lf 1008905279020630068) (lf 16980091061) (lf 16980091061)) (node (lf 16913268957) (lf 78071970119694) (lf 16913268957) (lf 16913268957)) (node (lf 136904835801273) (lf 6936651393026784149524) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 30239724216359) (lf 1026933971449659397) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436416071) (lf 1080987063388209206) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777063) (lf 124807321976892) (lf 131407277777063) (lf 131407277777063)) (node (lf 3506477) (lf 6493992586751244533782) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335429) (lf 3211577) (lf 107762206408726) (lf 1335429)) (node (lf 2751782949) (lf 126452763508820) (lf 2751782949) (lf 2751782949)) (node (lf 5302231115) (lf 1116994970222952506) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642341) (lf 127558583386206) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11476885643) (lf 3391851) (lf 882809991307231264) (lf 11476885643)) (node (lf 1450033) (lf 7600869301964008489006) (lf 1450033) (lf 1450033)) (node (lf 132505178595473) (lf 1117018059967332428) (lf 132505178595473) (lf 132505178595473)) (node (lf 893005) (lf 6936768482219049484300) (lf 893005) (lf 893005))) (node (node (lf 98966248267908) (lf 1135002771930857477) (lf 11140841510) (lf 98966248267908)) (node (lf 66524279136281) (lf 8855473078959908634670) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526426882073) (lf 9150666042126304673878) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389599349) (lf 7231844330904412749838) (lf 8389599349) (lf 8389599349))) (node (node (lf 6375612443) (lf 102263507550266) (lf 14765506652) (lf 6375612443)) (node (lf 1597507) (lf 9298194940028278063156) (lf 1597507) (lf 1597507)) (node (lf 53332287299617) (lf 1022438071759241238) (lf 53332287299617) (lf 53332287299617)) (node (lf 1139544861982818492) (lf 6936714443421567451156) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 303109) (lf 3260743) (lf 8117288053041151606810) (lf 303109)) (node (lf 15637749925) (lf 1035945571099918422) (lf 15637749925) (lf 15637749925)) (node (lf 51132727140365) (lf 1135009369000935482) (lf 51132727140365) (lf 51132727140365)) (node (lf 132506789404841) (lf 6493920523659648335884) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 113811198697611) (lf 3539315) (lf 990879885260718112) (lf 113811198697611)) (node (lf 1466419) (lf 1116988373153005614) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 8855401038958056620110) (lf 14430134419) (lf 14430134419)) (node (lf 16175194343) (lf 891817189219811340) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214797333) (lf 963869282075574277) (lf 120958090969136) (lf 2214797333)) (node (lf 11584825526706189451290) (lf 1135006070465806388) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136903762043033) (lf 9298240002412830916708) (lf 136903762043033) (lf 136903762043033)) (node (lf 1135043461982748852) (lf 8560081961807954444302) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 6509830169) (lf 1135009369605242938) (lf 990900775981645894) (lf 6509830169)) (node (lf 109964384813188) (lf 123151745384502) (lf 109964384813188) (lf 109964384813188)) (node (lf 843875) (lf 1022424878290599968) (lf 843875) (lf 843875)) (node (lf 3211529) (lf 990896381559013396) (lf 3211529) (lf 3211529)))) (node (node (node (lf 139269) (lf 3473749) (lf 8117414153830718210074) (lf 139269)) (node (lf 2885984269) (lf 1117015860944044039) (lf 2885984269) (lf 2885984269)) (node (lf 100949364644900102929465358) (lf 8855473085556978401338) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909421) (lf 82472767504396) (lf 909421) (lf 909421))) (node (node (lf 5436219409) (lf 3539325) (lf 846766896207855652) (lf 5436219409)) (node (lf 31339638464533) (lf 1026916379263598638) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726246480931749908) (lf 1008923970718318676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507057856721) (lf 118756651761676) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969822190145161576596) (lf 1135006070465789957) (lf 12348801080) (lf 7969822190145161576596)) (node (lf 4094124085) (lf 1080962874132234292) (lf 4094124085) (lf 4094124085)) (node (lf 1810525) (lf 1022425976460066828) (lf 1810525) (lf 1810525)) (node (lf 2039929) (lf 108861181181966) (lf 2039929) (lf 2039929))) (node (node (lf 55528894275619) (lf 131950321729612) (lf 15570108510) (lf 55528894275619)) (node (lf 127008023060679) (lf 126450682986550) (lf 127008023060679) (lf 127008023060679)) (node (lf 134705543946405) (lf 1044959919260631078) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522845) (lf 8117261029244364079126) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1384581) (lf 3490145) (lf 738678306127511584) (lf 1384581)) (node (lf 11142328842871013457934) (lf 1117019159478976519) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1712209) (lf 131948912214092) (lf 1712209) (lf 1712209)) (node (lf 1958091) (lf 855771899526119436) (lf 1958091) (lf 1958091))) (node (node (lf 12013707411) (lf 95666437718062) (lf 8560081975002093977638) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 1080959575597416494) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 1117019159478976596) (lf 119311441748119) (lf 119311441748119)) (node (lf 974899) (lf 6936651389728249266190) (lf 974899) (lf 974899))) (node (node (lf 4093911061) (lf 126452763508790) (lf 990895278423507004) (lf 4093911061)) (node (lf 12819341497) (lf 1116991671688134708) (lf 12819341497) (lf 12819341497)) (node (lf 6510338127) (lf 1022407285298987028) (lf 6510338127) (lf 6510338127)) (node (lf 9187586568371679461560) (lf 675621314274443284) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 56628003266595) (lf 1080977169192976462) (lf 56628003266595) (lf 56628003266595)) (node (lf 5973286981) (lf 1080989262411497526) (lf 5973286981) (lf 5973286981)) (node (lf 135805726941351) (lf 118760007295064) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440943) (lf 6494001593950499291158) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335431) (lf 3391803) (lf 114359276273686) (lf 1335431)) (node (lf 3288670245) (lf 136348368306260) (lf 3288670245) (lf 3288670245)) (node (lf 5302214667) (lf 8265069188806141919290) (lf 5302214667) (lf 5302214667)) (node (lf 66527500738601) (lf 5460875833932270125068) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5167489035) (lf 3285391) (lf 12751994912) (lf 5167489035)) (node (lf 62125695688745) (lf 8855247898978539700270) (lf 62125695688745) (lf 62125695688745)) (node (lf 1008921229322158224) (lf 1135033558256894028) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 138554573168868) (lf 96766418878476) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 5838921751) (lf 98965106638900) (lf 855787295105056816) (lf 5838921751)) (node (lf 11511308765289750265880) (lf 9298239972726016966702) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526963769417) (lf 8855464099248444571744) (lf 66526963769417) (lf 66526963769417)) (node (lf 8389566565) (lf 87970459942926) (lf 8389566565) (lf 8389566565))) (node (node (lf 1812127759) (lf 1008908580038639674) (lf 7969930296323065118788) (lf 1812127759)) (node (lf 13356277955) (lf 102259682132022) (lf 13356277955) (lf 13356277955)) (node (lf 12986944727638820388896) (lf 15234940950) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 25636487262) (lf 855775198597922836) (lf 25636487262) (lf 25636487262)))) (node (node (node (lf 1351813) (lf 3457357) (lf 6936723453919357091866) (lf 1351813)) (node (lf 8560118009301034123428) (lf 1135024762163740677) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 100344827885064449117683724) (lf 8855401027962940342330) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789388489) (lf 7231790286609372577804) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 927837190414786694) (lf 3424633) (lf 6936723459416915230756) (lf 927837190414786694)) (node (lf 12550840499) (lf 837765193840148526) (lf 12550840499) (lf 12550840499)) (node (lf 48933972369477) (lf 8486511193479468286030) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040911023) (lf 1044939576550686732) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972959257) (lf 1026919677798285317) (lf 103366441533496) (lf 5972959257)) (node (lf 105016045559963) (lf 8264979113515059462196) (lf 105016045559963) (lf 105016045559963)) (node (lf 1008925627905540248) (lf 9298276032309361573990) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8121147479) (lf 101164599672846) (lf 8121147479) (lf 8121147479))) (node (node (lf 15100813465) (lf 113258757996620) (lf 972891875030270032) (lf 15100813465)) (node (lf 125357748953220) (lf 136347495530550) (lf 125357748953220) (lf 125357748953220)) (node (lf 1859747) (lf 124805307940896) (lf 1859747) (lf 1859747)) (node (lf 3326217) (lf 8117450179329202356244) (lf 3326217) (lf 3326217)))) (node (node (node (lf 204817) (lf 3408215) (lf 12751945754) (lf 204817)) (node (lf 4093943821) (lf 1035953265466703877) (lf 4093943821) (lf 4093943821)) (node (lf 114912858300559) (lf 9298239979323086733370) (lf 114912858300559) (lf 114912858300559)) (node (lf 909411) (lf 6936669403027247153164) (lf 909411) (lf 909411))) (node (node (lf 14026940559) (lf 3441023) (lf 990896382632755236) (lf 14026940559)) (node (lf 93091568007182266614972436) (lf 1135002771931103278) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 48934106587159) (lf 1117010363385823316) (lf 48934106587159) (lf 48934106587159)) (node (lf 1085498367919587536) (lf 127552744914956) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12550627467) (lf 102263641554998) (lf 972881985733853244) (lf 12550627467)) (node (lf 8389107771) (lf 7896134304032744914996) (lf 8389107771) (lf 8389107771)) (node (lf 68725987057741) (lf 9396051980) (lf 68725987057741) (lf 68725987057741)) (node (lf 13872496543863466033208) (lf 118756785979406) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 125906229436579) (lf 138546787221509) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023109831) (lf 1008923970718318646) (lf 127008023109831) (lf 127008023109831)) (node (lf 9003056068993060733092) (lf 1022431476434206768) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178789) (lf 6789122477532624715798) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1646737) (lf 3424613) (lf 91270202834976) (lf 1646737)) (node (lf 97318524477583) (lf 1117024657909678192) (lf 97318524477583) (lf 97318524477583)) (node (lf 62128917192783) (lf 1026938369496236108) (lf 62128917192783) (lf 62128917192783)) (node (lf 1663147) (lf 8117288045344570212364) (lf 1663147) (lf 1663147))) (node (node (lf 14161207443) (lf 963865983540641797) (lf 101166210285606) (lf 14161207443)) (node (lf 31339772796967) (lf 8412679163596036030510) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 1135043453861691476) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023669) (lf 8117243010447808053262) (lf 2023669) (lf 2023669))) (node (node (lf 6241624097) (lf 131950455947318) (lf 972885284402954308) (lf 6241624097)) (node (lf 12819308705) (lf 9150548929844295155764) (lf 12819308705) (lf 12819308705)) (node (lf 6376054863) (lf 1022420479438716948) (lf 6376054863) (lf 6376054863)) (node (lf 1711436585663037532) (lf 6936669407425293664276) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 88859811084653856798556166) (lf 1135020364721520718) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047159881) (lf 1117019159478976566) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394278) (lf 124807858077766) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3309873) (lf 91269531746326) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 90119) (lf 3506485) (lf 855787293360226326) (lf 90119)) (node (lf 127005338427555) (lf 123151745449989) (lf 127005338427555) (lf 127005338427555)) (node (lf 14027399365) (lf 927843783054819386) (lf 14027399365) (lf 14027399365)) (node (lf 62129454243941) (lf 1044959922079203408) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9597722763) (lf 3408231) (lf 855785095008026656) (lf 9597722763)) (node (lf 131404458745999) (lf 1135043453861691397) (lf 131404458745999) (lf 131404458745999)) (node (lf 101553310987325458780586000) (lf 1026943867054456908) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584194637) (lf 855774098549407756) (lf 7584194637) (lf 7584194637))) (node (node (lf 5704458261) (lf 1026916381478387758) (lf 104464745480230) (lf 5704458261)) (node (lf 93696104703966975552176150) (lf 8855446057362144362542) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076770979996205891734) (lf 8486529212276024311894) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2023635) (lf 8117261024846317568014) (lf 2023635) (lf 2023635))) (node (node (lf 10478164982626674442252) (lf 138547391594550) (lf 13289111622) (lf 10478164982626674442252)) (node (lf 12416589985) (lf 9150593965840568942644) (lf 12416589985) (lf 12416589985)) (node (lf 53332690051105) (lf 15234924564) (lf 53332690051105) (lf 53332690051105)) (node (lf 14020088509751603462204) (lf 84672327663636) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 1335443) (lf 3350935) (lf 1044917583902130198) (lf 1335443)) (node (lf 7046897705) (lf 138546787287047) (lf 7046897705) (lf 7046897705)) (node (lf 1663115) (lf 9298086856935755857978) (lf 1663115) (lf 1663115)) (node (lf 108807751488355205487591464) (lf 6493893502061884063756) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 9664831620) (lf 3482023) (lf 8560181050895361425440) (lf 9664831620)) (node (lf 132503030849705) (lf 927837185984872494) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728595) (lf 1008919572671791182) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 855787292689137676) (lf 7584210991) (lf 7584210991))) (node (node (lf 117657945956486) (lf 98964972601396) (lf 990896383438061616) (lf 117657945956486)) (node (lf 16711622825) (lf 98961684086836) (lf 16711622825) (lf 16711622825)) (node (lf 103972048106303450790821912) (lf 9298194964217533874272) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7852433461) (lf 7231862345302922264590) (lf 7852433461) (lf 7852433461))) (node (node (lf 1288081172622163982) (lf 1035930177802911802) (lf 118760409858116) (lf 1288081172622163982)) (node (lf 8338874188302428700867) (lf 1035930175722176566) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709823844560) (lf 15234973722) (lf 123709823844560) (lf 123709823844560)) (node (lf 3416479) (lf 828743701605318676) (lf 3416479) (lf 3416479)))) (node (node (node (lf 581639) (lf 3178833) (lf 792718203121172506) (lf 581639)) (node (lf 3154468875) (lf 1035951068523839584) (lf 3154468875) (lf 3154468875)) (node (lf 44535523139655) (lf 8855446063959214129210) (lf 44535523139655) (lf 44535523139655)) (node (lf 136905372803241) (lf 5903633720499123699724) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 3288473615) (lf 3219847) (lf 855780697229885476) (lf 3288473615)) (node (lf 837768498751226002) (lf 8855274920576303972398) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 64327403610181) (lf 8855464089352839921742) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129454063665) (lf 8560172032700990390284) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14563877015) (lf 1035926879402246196) (lf 12752191544) (lf 14563877015)) (node (lf 855787295844221098) (lf 9297996781644673400884) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832787611) (lf 1022399588180606988) (lf 14832787611) (lf 14832787611)) (node (lf 7986798679) (lf 882809990099271694) (lf 7986798679) (lf 7986798679))) (node (node (lf 11476967587) (lf 117656804573260) (lf 127557308317776) (lf 11476967587)) (node (lf 56630687948871) (lf 1026933971449659446) (lf 56630687948871) (lf 56630687948871)) (node (lf 107598382910851810972958756) (lf 1022420480512458788) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3211543) (lf 118757188632596) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1106053) (lf 3277145) (lf 990876586725834778) (lf 1106053)) (node (lf 11068532865973654683660) (lf 1117018059967332359) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 131405532684431) (lf 1080977167783411788) (lf 131405532684431) (lf 131405532684431)) (node (lf 614443) (lf 8559982881516640485388) (lf 614443) (lf 614443))) (node (node (lf 14027071633) (lf 113258757996549) (lf 936838888755429412) (lf 14027071633)) (node (lf 103916265447573) (lf 8855364992568851546158) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641372183) (lf 1117015860944044116) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085497268139327664) (lf 855765302590472206) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 6241394715) (lf 5637586949) (lf 882808887366418492) (lf 6241394715)) (node (lf 12685107381) (lf 9150512901047276126260) (lf 12685107381) (lf 12685107381)) (node (lf 8389369941) (lf 1022425976594284558) (lf 8389369941) (lf 8389369941)) (node (lf 136905641238745) (lf 5903633724897170210836) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1026919682161262724) (lf 113258758045774) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466157489704943750) (lf 1135024762163740726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214782563847118798886) (lf 882806688678707256) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3375405) (lf 720658410059857942) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473719) (lf 990896381693231126) (lf 77978150488493595035746308)) (node (lf 1035923583082487942) (lf 125353251864660) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 15638077641) (lf 1026922976333365306) (lf 15638077641) (lf 15638077641)) (node (lf 62129454243913) (lf 1044959922616074328) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10403045515) (lf 3260777) (lf 8117414157129253093408) (lf 10403045515)) (node (lf 8781505959783715651726) (lf 810743594062610478) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178595529) (lf 1135030259721961548) (lf 132505178595529) (lf 132505178595529)) (node (lf 893029) (lf 855775198061051916) (lf 893029) (lf 893029))) (node (node (lf 83572884127876) (lf 1080959577006932014) (lf 114360350015526) (lf 83572884127876)) (node (lf 31339772813337) (lf 8855464071760653877294) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332287348821) (lf 8855473100950141190230) (lf 53332287348821) (lf 53332287348821)) (node (lf 1728691) (lf 6493974567954688507918) (lf 1728691) (lf 1728691))) (node (node (lf 10478164998020239884300) (lf 102263507484730) (lf 1044953873557291096) (lf 10478164998020239884300)) (node (lf 104466222547104) (lf 9150611980239078457396) (lf 104466222547104) (lf 104466222547104)) (node (lf 53332555800657) (lf 1022425977131155478) (lf 53332555800657) (lf 53332555800657)) (node (lf 139104597409980) (lf 8117288049742616723476) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 1089541) (lf 3293509) (lf 6936696432321592819738) (lf 1089541)) (node (lf 15637749927) (lf 1026938369496236039) (lf 15637749927) (lf 15637749927)) (node (lf 42336231399437) (lf 1035930175722389562) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608659625) (lf 78074720927756) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 5301985295) (lf 3424627) (lf 8117540257918819696672) (lf 5301985295)) (node (lf 16174686377) (lf 1026916379263418414) (lf 16174686377) (lf 16174686377)) (node (lf 5839151171) (lf 1135020364117213262) (lf 5839151171) (lf 5839151171)) (node (lf 909391) (lf 8560136003903971360780) (lf 909391) (lf 909391))) (node (node (lf 2214797335) (lf 98964972666932) (lf 108863462883376) (lf 2214797335)) (node (lf 1414163272303001642) (lf 1035926877187260468) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 136904298930391) (lf 8855473108646722584676) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980549861) (lf 855775198195269646) (lf 16980549861) (lf 16980549861))) (node (node (lf 270361) (lf 1116994971095728186) (lf 127556503011396) (lf 270361)) (node (lf 97926090784102505085681668) (lf 113254932774966) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709555343520) (lf 1022418281220735008) (lf 123709555343520) (lf 123709555343520)) (node (lf 3547567) (lf 846758100114833428) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 3375445) (lf 855785094605373466) (lf 1630343)) (node (lf 12550758563) (lf 1080987064931844192) (lf 12550758563) (lf 12550758563)) (node (lf 43435743043599) (lf 8855464078357723643962) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150634525732254580904) (lf 855766401967898636) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5435957261) (lf 3441021) (lf 101166076067876) (lf 5435957261)) (node (lf 29140480991253) (lf 95663149383726) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762089264516544363790356) (lf 9150666037728258162766) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192074449) (lf 114358605185036) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416458905) (lf 1116991672560844852) (lf 118759604551736) (lf 12416458905)) (node (lf 855786745484361882) (lf 1008905279020564532) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14765605018) (lf 1022408384273760268) (lf 14765605018) (lf 14765605018)) (node (lf 16712130775) (lf 104463134867470) (lf 16712130775) (lf 16712130775))) (node (node (lf 8338730055520019054755) (lf 126450682920965) (lf 127557845188696) (lf 8338730055520019054755)) (node (lf 118210990497987) (lf 117653516222518) (lf 118210990497987) (lf 118210990497987)) (node (lf 130307766132901) (lf 1022424878693253158) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440925) (lf 127553281785876) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1646727) (lf 3408225) (lf 6125057710773940551712) (lf 1646727)) (node (lf 26941189316623) (lf 1080990361923141637) (lf 26941189316623) (lf 26941189316623)) (node (lf 1071971074416656526) (lf 123151745450060) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1941707) (lf 6493974566855176880140) (lf 1941707) (lf 1941707))) (node (node (lf 1543675923) (lf 95666437537838) (lf 11006623780) (lf 1543675923)) (node (lf 134702322458773) (lf 1008901980485746734) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215052822) (lf 1117018059967332436) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 958515) (lf 5903633721598635327502) (lf 958515) (lf 958515))) (node (node (lf 4093861901) (lf 123154228576310) (lf 114361826410556) (lf 4093861901)) (node (lf 138551150198964) (lf 1026919677798547508) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332690001999) (lf 15234875406) (lf 53332690001999) (lf 53332690001999)) (node (lf 1121531563521933528) (lf 855766402504769556) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 56628003282983) (lf 1026933973664432206) (lf 56628003282983) (lf 56628003282983)) (node (lf 5973286983) (lf 1117015860944044086) (lf 5973286983) (lf 5973286983)) (node (lf 135805324288199) (lf 972880880249536572) (lf 135805324288199) (lf 135805324288199)) (node (lf 3522861) (lf 6936714444521079078934) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597573) (lf 3277113) (lf 891795195900248086) (lf 1597573)) (node (lf 3288670247) (lf 131948912214021) (lf 3288670247) (lf 3288670247)) (node (lf 5167996995) (lf 1135009369000869946) (lf 5167996995) (lf 5167996995)) (node (lf 62129454227529) (lf 1859678) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13624369291) (lf 3457387) (lf 990896382364319776) (lf 13624369291)) (node (lf 3288719401) (lf 810743596075876398) (lf 3288719401) (lf 3288719401)) (node (lf 132506252353737) (lf 1135032458745249868) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175177957) (lf 855780695619272716) (lf 16175177957) (lf 16175177957))) (node (node (lf 1237015) (lf 1135002772535476270) (lf 127554489745446) (lf 1237015)) (node (lf 66524279119913) (lf 9150620984139798331438) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769429) (lf 9298239994716249522262) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121131109) (lf 7969714093854136991758) (lf 8121131109) (lf 8121131109))) (node (node (lf 2214780943) (lf 963872580610506757) (lf 1556574) (lf 2214780943)) (node (lf 4765294659) (lf 9150666023434607001652) (lf 4765294659) (lf 4765294659)) (node (lf 12986944728738600517712) (lf 82470016630806) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 210014640652382) (lf 855774099086278676) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 565253) (lf 3375437) (lf 720660609083113498) (lf 565253)) (node (lf 12416589993) (lf 1080981565829988357) (lf 12416589993) (lf 12416589993)) (node (lf 51132458639373) (lf 8265105217603160948794) (lf 51132458639373) (lf 51132458639373)) (node (lf 136904835915977) (lf 6789068428839538032652) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 783705509597364358) (lf 3252619) (lf 120957017227296) (lf 783705509597364358)) (node (lf 3691421747) (lf 1135002771930923054) (lf 3691421747) (lf 3691421747)) (node (lf 1728707) (lf 9150548944137946316878) (lf 1728707) (lf 1728707)) (node (lf 16175194319) (lf 972881982512627724) (lf 16175194319) (lf 16175194319))) (node (node (lf 3825410069) (lf 963869285229969460) (lf 11811930160) (lf 3825410069)) (node (lf 1414162721943142426) (lf 837768491838160948) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136904298930377) (lf 9298276031209849946212) (lf 136904298930377) (lf 136904298930377)) (node (lf 2023543) (lf 96766553096206) (lf 2023543) (lf 2023543))) (node (node (lf 6509830161) (lf 1135009369739460666) (lf 120959567364166) (lf 6509830161)) (node (lf 1026930679425286276) (lf 125351037075510) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1876195) (lf 1022425977802244128) (lf 1876195) (lf 1876195)) (node (lf 3227913) (lf 104463537520660) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204805) (lf 3490133) (lf 103364428267546) (lf 204805)) (node (lf 4094042149) (lf 1117015861950873696) (lf 4094042149) (lf 4094042149)) (node (lf 100949364644900102929432590) (lf 9150620990736868098106) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 893027) (lf 5903651734897633214476) (lf 893027) (lf 893027))) (node (node (lf 9731956877) (lf 3359103) (lf 103365099356196) (lf 9731956877)) (node (lf 33538661720085) (lf 1035923578652557358) (lf 33538661720085) (lf 33538661720085)) (node (lf 102762974726248130400518164) (lf 1026938369496236116) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 132507057856689) (lf 990868890144440332) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269787) (lf 1135006071070359604) (lf 127555697705016) (lf 1269787)) (node (lf 68723570860085) (lf 1116991671688069172) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555767885) (lf 1022431474018287628) (lf 53332555767885) (lf 53332555767885)) (node (lf 66527500640313) (lf 936826794127523854) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6778429477) (lf 136347495530501) (lf 6778429477) (lf 6778429477)) (node (lf 118211393151171) (lf 131948912214070) (lf 118211393151171) (lf 118211393151171)) (node (lf 9003074085041039229124) (lf 15235072038) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408159) (lf 693636812295585814) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1646725) (lf 3514795) (lf 90170691190816) (lf 1646725)) (node (lf 11142328842871013425166) (lf 1135033558256893957) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 53331750412365) (lf 136347495596108) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958059) (lf 7231844329804901122060) (lf 1958059) (lf 1958059))) (node (node (lf 14161191059) (lf 927837185984806917) (lf 96768163708966) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1116988373153251374) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 1135033558256894036) (lf 135804250415303) (lf 135804250415303)) (node (lf 811059) (lf 855766402102116366) (lf 811059) (lf 811059))) (node (node (lf 6241394709) (lf 131948911968261) (lf 120958896275516) (lf 6241394709)) (node (lf 12819341489) (lf 1135006070466052148) (lf 12819341489) (lf 12819341489)) (node (lf 6510338127) (lf 792714904921833492) (lf 6510338127) (lf 6510338127)) (node (lf 1121531562716496056) (lf 82473304375316) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 56628540137507) (lf 1080977169327194190) (lf 56628540137507) (lf 56628540137507)) (node (lf 7047028805) (lf 1117018059967332406) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 1022425980218163268) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457327) (lf 7305658333195195957270) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3440955) (lf 972859989193064470) (lf 1597575)) (node (lf 3825541157) (lf 136347495596039) (lf 3825541157) (lf 3825541157)) (node (lf 13893198019) (lf 8412643141396086767674) (lf 13893198019) (lf 13893198019)) (node (lf 66528037642313) (lf 5682236762817187397644) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5167521805) (lf 3375473) (lf 7305793446681575456800) (lf 5167521805)) (node (lf 62125695688721) (lf 9150395804158429397038) (lf 62125695688721) (lf 62125695688721)) (node (lf 1080978823360086160) (lf 1117024657037197388) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1957999) (lf 6936804511016068513804) (lf 1957999) (lf 1957999))) (node (node (lf 84023517546404981246148614) (lf 837768490630152197) (lf 7231970450385677025328) (lf 84023517546404981246148614)) (node (lf 11511308765289616048152) (lf 9298276001523035996206) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769369) (lf 9150612004428334268512) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389566549) (lf 6125057700878335901710) (lf 8389566549) (lf 8389566549))) (node (node (lf 6375563287) (lf 1008908577555300359) (lf 8117504248913009967172) (lf 6375563287)) (node (lf 13624713411) (lf 102260219002934) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961617) (lf 1022405086678351898) (lf 123709890961617) (lf 123709890961617)) (node (lf 210014640652382) (lf 6936768486617095995412) (lf 210014640652382) (lf 210014640652382)))) (node (node (node (lf 1613957) (lf 3490125) (lf 855775199000576026) (lf 1613957)) (node (lf 1400875) (lf 1135024762768031830) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 9150548933142830039098) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132506789388457) (lf 8117234002149041668108) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 927837190347636870) (lf 3449251) (lf 855775199671664676) (lf 927837190347636870)) (node (lf 12148170915) (lf 7896044228741662457902) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369429) (lf 8855446074954330406990) (lf 48933972369429) (lf 48933972369429)) (node (lf 16040714415) (lf 12751831052) (lf 16040714415) (lf 16040714415))) (node (node (lf 5973155865) (lf 1026919680013271092) (lf 882809992917844024) (lf 5973155865)) (node (lf 103916399648923) (lf 8412553066105004310580) (lf 103916399648923) (lf 103916399648923)) (node (lf 1117015867454570648) (lf 9298276037806919712880) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 8121147447) (lf 855787292823355406) (lf 8121147447) (lf 8121147447))) (node (node (lf 15100813457) (lf 5637767173) (lf 8560262142076933308496) (lf 15100813457)) (node (lf 1630279) (lf 138546787221558) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1044959918857977888) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 882786897133862932) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598033) (lf 3424599) (lf 891797394923503642) (lf 598033)) (node (lf 11068316686594471133196) (lf 1035953267547095140) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 131405666967751) (lf 9298276008120105762874) (lf 131405666967751) (lf 131405666967751)) (node (lf 909387) (lf 855768600991186956) (lf 909387) (lf 909387))) (node (node (lf 10805715085) (lf 3473791) (lf 104464611262500) (lf 10805715085)) (node (lf 93091568025196665124454420) (lf 927837186387722286) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721031) (lf 1135024762163740756) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085498367919587504) (lf 5534689832924518449166) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 102264984453258) (lf 5100716037) (lf 104466221875260) (lf 102264984453258)) (node (lf 499765) (lf 8265069185507607035956) (lf 499765) (lf 499765)) (node (lf 6510321741) (lf 15234859020) (lf 6510321741) (lf 6510321741)) (node (lf 113643491687329514818043960) (lf 990869989656068110) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 125906229469349) (lf 138547391594572) (lf 125906229469349) (lf 125906229469349)) (node (lf 7896134315035445444742) (lf 1026938369496236086) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9003074083391570215076) (lf 1022435874480783408) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195173) (lf 855771900197208086) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384601) (lf 3457381) (lf 7674638256163890004000) (lf 1384601)) (node (lf 105015240155279) (lf 1117024658043895920) (lf 105015240155279) (lf 105015240155279)) (node (lf 53331750412305) (lf 1035945568885194828) (lf 53331750412305) (lf 53331750412305)) (node (lf 1071986468854513834) (lf 720652912501719052) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 12013756563) (lf 963865986695086126) (lf 855787294433968166) (lf 12013756563)) (node (lf 31339772698647) (lf 8855401021365870575662) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804116066455) (lf 8412724221582542372950) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007267) (lf 675618015739559950) (lf 2007267) (lf 2007267))) (node (node (lf 4093812749) (lf 136347495350277) (lf 107764890976324) (lf 4093812749)) (node (lf 12819243169) (lf 9298122882434240004148) (lf 12819243169) (lf 12819243169)) (node (lf 778327) (lf 1022431474555158548) (lf 778327) (lf 778327)) (node (lf 1711436585663037500) (lf 855768601528057876) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 88859811120685952419553286) (lf 1135020364855738446) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13490512069) (lf 1135033558256894006) (lf 13490512069) (lf 13490512069)) (node (lf 8781695141208057757862) (lf 1044959921408114758) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3375413) (lf 8560081966206000955414) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155655) (lf 3522869) (lf 8117414151631694954518) (lf 155655)) (node (lf 783718705347707014) (lf 123154228576340) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14564270277) (lf 102260219150394) (lf 14564270277) (lf 14564270277)) (node (lf 66527500755045) (lf 15235416144) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403029131) (lf 3424615) (lf 828750298675085344) (lf 10403029131)) (node (lf 7010555477762724118670) (lf 1135043454465704056) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 101553901350691461298454544) (lf 1035951066443415628) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 925805) (lf 8117306059743079727116) (lf 925805) (lf 925805))) (node (node (lf 5704687637) (lf 1035923578652311557) (lf 1044939578295517222) (lf 5704687637)) (node (lf 11437512780695877238806) (lf 9150593962542034059310) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108004270018969750) (lf 8855464093750886432854) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2023603) (lf 693632414249074702) (lf 2023603) (lf 2023603))) (node (node (lf 10478164998020239933460) (lf 138546787041287) (lf 114361960742992) (lf 10478164998020239933460)) (node (lf 855787295642878112) (lf 9298167918430513791028) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 53332690018385) (lf 1022405086409916438) (lf 53332690018385) (lf 53332690018385)) (node (lf 139104664395965) (lf 6789122476433113088020) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1597587) (lf 3547567) (lf 10067099670) (lf 1597587)) (node (lf 11342766245) (lf 138547525812308) (lf 11342766245) (lf 11342766245)) (node (lf 51132727140427) (lf 963872580610719802) (lf 51132727140427) (lf 51132727140427)) (node (lf 108807751488355205353373736) (lf 855762003921321996) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 1171471) (lf 3506545) (lf 108862389141536) (lf 1171471)) (node (lf 11879702673) (lf 95663149203502) (lf 11879702673) (lf 11879702673)) (node (lf 5839167571) (lf 1026933971449708622) (lf 5839167571) (lf 5839167571)) (node (lf 909415) (lf 7231970430594467725324) (lf 909415) (lf 909415))) (node (node (lf 117657878806662) (lf 98965106819124) (lf 104465416568880) (lf 117657878806662)) (node (lf 16711622809) (lf 963869282075590708) (lf 16711622809) (lf 16711622809)) (node (lf 103972048137830297584074776) (lf 9150666047623862812768) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980582645) (lf 7305649321597894688782) (lf 16980582645) (lf 16980582645))) (node (node (lf 1288081172622131214) (lf 1035930177937129530) (lf 990899676470018116) (lf 1288081172622131214)) (node (lf 1613893) (lf 1080966172666970166) (lf 1613893) (lf 1613893)) (node (lf 1013430876934635680) (lf 1022407286104293408) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3449251) (lf 101165002326036) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1171591) (lf 3244369) (lf 8560081968405024210970) (lf 1171591)) (node (lf 11745452195) (lf 1080987063388209157) (lf 11745452195) (lf 11745452195)) (node (lf 52232238784583) (lf 9150593969139103825978) (lf 52232238784583) (lf 52232238784583)) (node (lf 9150666052579048063176) (lf 6051207673089068548108) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5435957263) (lf 3375485) (lf 96768029491236) (lf 5435957263)) (node (lf 1482805) (lf 9150422825756193669166) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 9298185947122674466894) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488510992464) (lf 107761535320076) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10805780629) (lf 1080962874132037637) (lf 107764488110136) (lf 10805780629)) (node (lf 855787295844221082) (lf 927840484519936052) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832722075) (lf 1022401787203895308) (lf 14832722075) (lf 14832722075)) (node (lf 7986798647) (lf 891817189354029070) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013838499) (lf 123154362794060) (lf 990910671586295896) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 1080977167783411766) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 107598678076771388835266596) (lf 1022425978070679588) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277079) (lf 990873288190951444) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1187975) (lf 3342681) (lf 120956614574106) (lf 1187975)) (node (lf 11068532865974057336844) (lf 1135032458745249797) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 1071971074416656582) (lf 1117005965339246668) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 13355938164704931299370) (lf 84671790792716) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 14027202705) (lf 8926167047) (lf 114360215797796) (lf 14027202705)) (node (lf 101716973625493) (lf 9150512897748741242926) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 1135030259721961556) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974965) (lf 8117234003248553295886) (lf 974965) (lf 974965))) (node (node (lf 1812111373) (lf 8926167094) (lf 8560172059089269456956) (lf 1812111373)) (node (lf 16980091067) (lf 9298086853637220974644) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 1022431474152505358) (lf 8389369933) (lf 8389369933)) (node (lf 136905641238713) (lf 6051207677487115059220) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1026919682362613892) (lf 963883575726948357) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1646665) (lf 1026943867054456886) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 1022435875017654328) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440941) (lf 87970996813846) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138821) (lf 3522871) (lf 104463671738390) (lf 1138821)) (node (lf 1035923583015338118) (lf 125351037140999) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638143177) (lf 1035930175722324026) (lf 15638143177) (lf 15638143177)) (node (lf 62129454243881) (lf 15235481688) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11476787339) (lf 3309929) (lf 846764697184600096) (lf 11476787339)) (node (lf 8781505959783715618958) (lf 6862999539014284247086) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132506252353743) (lf 1035953265466703948) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389501005) (lf 7231871351402665394188) (lf 8389501005) (lf 8389501005))) (node (node (lf 810731505810817156) (lf 1116988374025961518) (lf 118758396592166) (lf 810731505810817156)) (node (lf 66524279136309) (lf 9150611976940543574062) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426882133) (lf 9150621006130030886998) (lf 66526426882133) (lf 66526426882133)) (node (lf 1108019663920054450) (lf 6936696425724523053070) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2214813719) (lf 927843786745823290) (lf 14497071192) (lf 2214813719)) (node (lf 104465954111648) (lf 8855473082258443518004) (lf 104465954111648) (lf 104465954111648)) (node (lf 53332555800609) (lf 1022431474689376278) (lf 53332555800609) (lf 53332555800609)) (node (lf 139104597278908) (lf 720657310548230164) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 106501) (lf 3162439) (lf 855771900465643546) (lf 106501)) (node (lf 11879653541) (lf 1026938371845161046) (lf 11879653541) (lf 11879653541)) (node (lf 51132727140421) (lf 1080966172667183162) (lf 51132727140421) (lf 51132727140421)) (node (lf 136905372803303) (lf 5682263784414951669772) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 96216999387275) (lf 3473779) (lf 972865486751203360) (lf 96216999387275)) (node (lf 16174686353) (lf 1035923578652377134) (lf 16174686353) (lf 16174686353)) (node (lf 1761491) (lf 8265105228598277226574) (lf 1761491) (lf 1761491)) (node (lf 909359) (lf 103363488743436) (lf 909359) (lf 909359))) (node (node (lf 3825410071) (lf 98961684070407) (lf 114361021104176) (lf 3825410071)) (node (lf 1414163272303001626) (lf 1080962874132054068) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 123709622509721) (lf 9298194966416557129828) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980549813) (lf 91268994875406) (lf 16980549813) (lf 16980549813))) (node (node (lf 270353) (lf 1116994971229945914) (lf 114362497499206) (lf 270353)) (node (lf 97926681079912863791333380) (lf 5637767222) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013430876934635680) (lf 1022420480244023328) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3383707) (lf 103364025614356) (lf 3383707) (lf 3383707)))) (node (node (node (lf 204807) (lf 3391829) (lf 828747000140202010) (lf 204807)) (node (lf 12550758539) (lf 1117015860944044037) (lf 12550758539) (lf 12550758539)) (node (lf 52232104501263) (lf 9150611983537613340730) (lf 52232104501263) (lf 52232104501263)) (node (lf 9150666052579047833768) (lf 8117243009348296425484) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 3288604689) (lf 3473789) (lf 855787294299750436) (lf 3288604689)) (node (lf 33538930286629) (lf 963865983540887598) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726248130400632852) (lf 9298239990318203011150) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192074417) (lf 8117540246923703418892) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14563942553) (lf 1116991671687872519) (lf 990893079400251448) (lf 14563942553)) (node (lf 1548349) (lf 1026919677798481972) (lf 1548349) (lf 1548349)) (node (lf 120960373571738) (lf 846753702403866636) (lf 120960373571738) (lf 120960373571738)) (node (lf 16577781975) (lf 12751847438) (lf 16577781975) (lf 16577781975))) (node (node (lf 1351717) (lf 126452763508812) (lf 14764720220) (lf 1351717)) (node (lf 118211393167559) (lf 123151745450038) (lf 118211393167559) (lf 118211393167559)) (node (lf 134705812644037) (lf 1022425978204897318) (lf 134705812644037) (lf 134705812644037)) (node (lf 3473693) (lf 5903651740395191353366) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1187973) (lf 3440993) (lf 6936714450018637217824) (lf 1187973)) (node (lf 11142328842871013457958) (lf 1080990363332509798) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1071971074416623758) (lf 125351037141068) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1941675) (lf 6789122472035066576908) (lf 1941675) (lf 1941675))) (node (node (lf 10134659219) (lf 95666571755566) (lf 6789194543922755797030) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 1026916379263664174) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 103367511432038389123694614) (lf 1135032458745249876) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 974947) (lf 6051207674188580175886) (lf 974947) (lf 974947))) (node (node (lf 6241345549) (lf 125351036895237) (lf 972880879913992252) (lf 6241345549)) (node (lf 12819325103) (lf 1035926877187506228) (lf 12819325103) (lf 12819325103)) (node (lf 6510338135) (lf 1022401787740766228) (lf 6510338135) (lf 6510338135)) (node (lf 1121531563521933496) (lf 7305586274501646270484) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 56628540153895) (lf 1035941170838618117) (lf 56628540153895) (lf 56628540153895)) (node (lf 7047028807) (lf 1135030259721961526) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288167) (lf 12617277500) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359023) (lf 855774099220496406) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3309881) (lf 108861718052886) (lf 1138823)) (node (lf 3825541159) (lf 131950321729620) (lf 3825541159) (lf 3825541159)) (node (lf 5167996939) (lf 927843783457488954) (lf 5167996939) (lf 5167996939)) (node (lf 62129454227497) (lf 15570108515) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7453250302387237781643) (lf 3506539) (lf 104464342827040) (lf 7453250302387237781643)) (node (lf 3288719377) (lf 8264952088618760306734) (lf 3288719377) (lf 3288719377)) (node (lf 132506252353681) (lf 1080990361923141708) (lf 132506252353681) (lf 132506252353681)) (node (lf 16980517101) (lf 7231916387398939181068) (lf 16980517101) (lf 16980517101))) (node (node (lf 5838675991) (lf 1135002772669693998) (lf 8560118009296671146032) (lf 5838675991)) (node (lf 11511025036863824265240) (lf 9298194936729743179822) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 66526426865737) (lf 9298276023513268551766) (lf 66526426865737) (lf 66526426865737)) (node (lf 8121131093) (lf 8117288046444081840142) (lf 8121131093) (lf 8121131093))) (node (node (lf 6375612439) (lf 963872583764852794) (lf 15570813032) (lf 6375612439)) (node (lf 5033730115) (lf 9298239976024551850036) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738600517664) (lf 124804636852246) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 25636552814) (lf 8117306064141126238228) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 1155205) (lf 3391821) (lf 87971265249306) (lf 1155205)) (node (lf 15637815465) (lf 1080981567373705302) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939109294114947140) (lf 8412679170193105797178) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915945) (lf 6936642381429482881036) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 927820697673220230) (lf 3375481) (lf 10738188320) (lf 927820697673220230)) (node (lf 3959857203) (lf 837765193303277614) (lf 3959857203) (lf 3959857203)) (node (lf 1728659) (lf 9298122896727891165262) (lf 1728659) (lf 1728659)) (node (lf 16175194287) (lf 990896381022142476) (lf 16175194287) (lf 16175194287))) (node (node (lf 5972893717) (lf 1008905279020367877) (lf 127555160834096) (lf 5972893717)) (node (lf 105016045559987) (lf 837768492375031860) (lf 105016045559987) (lf 105016045559987)) (node (lf 136904298930329) (lf 9150666050922397696102) (lf 136904298930329) (lf 136904298930329)) (node (lf 991351) (lf 855785093800067086) (lf 991351) (lf 991351))) (node (node (lf 6509830169) (lf 113254932774917) (lf 13288325190) (lf 6509830169)) (node (lf 1026930679425286276) (lf 126450682921014) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892579) (lf 1022435873407041568) (lf 1892579) (lf 1892579)) (node (lf 3260681) (lf 1044939577087557652) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335877) (lf 3539285) (lf 990896381961666586) (lf 335877)) (node (lf 3288637453) (lf 1135030259721961477) (lf 3288637453) (lf 3288637453)) (node (lf 100949364644899552838074382) (lf 9298194943326812946490) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 893003) (lf 6125012663782550487052) (lf 893003) (lf 893003))) (node (node (lf 10805715087) (lf 3383707) (lf 882809991575666724) (lf 10805715087)) (node (lf 93091568025198314593337380) (lf 1080959575597350958) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 1035945568885194836) (lf 1761367) (lf 1761367)) (node (lf 132507057660081) (lf 120955675049996) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 483355) (lf 1135006071204577332) (lf 882809993186279484) (lf 483355)) (node (lf 499771) (lf 1135006070465986612) (lf 499771) (lf 499771)) (node (lf 68725987057749) (lf 124803965763596) (lf 68725987057749) (lf 68725987057749)) (node (lf 13872496543863466164312) (lf 114358739402766) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 88255274414891845003001860) (lf 136348368306252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127007486173379) (lf 136347495596086) (lf 127007486173379) (lf 127007486173379)) (node (lf 9003074085041039229092) (lf 1022424879364341808) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3490079) (lf 84672461881366) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1253521) (lf 3375461) (lf 855775199403229216) (lf 1253521)) (node (lf 11142328842320922066958) (lf 1135033558861054054) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 62127843434573) (lf 138546787287116) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859787) (lf 7674566187574735667212) (lf 1859787) (lf 1859787))) (node (node (lf 10403111059) (lf 927837185984806919) (lf 855785095410679846) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 1135002771931168814) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 1117024657037197396) (lf 119311441649815) (lf 119311441649815)) (node (lf 679987) (lf 7231799294908138962958) (lf 679987) (lf 679987))) (node (node (lf 4093911053) (lf 131950321729590) (lf 12617236540) (lf 4093911053)) (node (lf 12819341473) (lf 8265105214304626065460) (lf 12819341473) (lf 12819341473)) (node (lf 794719) (lf 1022413882368851988) (lf 794719) (lf 794719)) (node (lf 1121530463204868280) (lf 5903651739295679725588) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 56628540203047) (lf 1117005965339246599) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973352521) (lf 1135032458745249846) (lf 5973352521) (lf 5973352521)) (node (lf 135805189808295) (lf 15235317828) (lf 135805189808295) (lf 135805189808295)) (node (lf 3522863) (lf 747680007824130070) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1204363) (lf 3473723) (lf 118757322850326) (lf 1204363)) (node (lf 7046766629) (lf 136348502523988) (lf 7046766629) (lf 7046766629)) (node (lf 1695947) (lf 8486430117691059191866) (lf 1695947) (lf 1695947)) (node (lf 66528037642281) (lf 5903597691702104670220) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 630797) (lf 3408241) (lf 882793494203629600) (lf 630797)) (node (lf 7583703057) (lf 9297969756748374245422) (lf 7583703057) (lf 7583703057)) (node (lf 1080987069898670224) (lf 1135039055815114828) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 7584211047) (lf 855785093665849356) (lf 7584211047) (lf 7584211047))) (node (node (lf 118207768879251) (lf 837768495663366196) (lf 846773493277622320) (lf 118207768879251)) (node (lf 12416622761) (lf 837768490630168628) (lf 12416622761) (lf 12416622761)) (node (lf 103972048137830297584173128) (lf 9298185957018279116896) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 8389566517) (lf 6789140487533087719438) (lf 8389566517) (lf 8389566517))) (node (node (lf 6375563279) (lf 1026922976333217797) (lf 8560226106682844512324) (lf 6375563279)) (node (lf 14161584323) (lf 963872580610506806) (lf 14161584323) (lf 14161584323)) (node (lf 123709890961569) (lf 1022413882771505178) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162371) (lf 855780696156143636) (lf 3162371) (lf 3162371)))) (node (node (node (lf 122887) (lf 3359055) (lf 747682206847385626) (lf 122887)) (node (lf 385067) (lf 1135024762902249558) (lf 385067) (lf 385067)) (node (lf 100344827939107644646129676) (lf 9298122885732774887482) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835899593) (lf 666609716973174796) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1187857) (lf 3473785) (lf 7305658340891777351716) (lf 1187857)) (node (lf 12148170899) (lf 8264979110216524578862) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 9150593980134220103758) (lf 46734814781461) (lf 46734814781461)) (node (lf 1080995317645164718) (lf 7674728317161321299980) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10268893333) (lf 1026919677798285319) (lf 972881985465417784) (lf 10268893333)) (node (lf 103916399583387) (lf 8486340042399976734772) (lf 103916399583387) (lf 103916399583387)) (node (lf 1117012018962432152) (lf 1022395190134030348) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 974951) (lf 8117414147233648443406) (lf 974951) (lf 974951))) (node (node (lf 123156108083344) (lf 8926167116) (lf 118761215164496) (lf 123156108083344)) (node (lf 56630151028807) (lf 113255335444534) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731139018789) (lf 15235022880) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277077) (lf 107762072190996) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598041) (lf 3473751) (lf 936833391197290522) (lf 598041)) (node (lf 11068532865974057386020) (lf 1080989263820882020) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 114912858267791) (lf 113255335444556) (lf 114912858267791) (lf 114912858267791)) (node (lf 909355) (lf 7969687071156861091852) (lf 909355) (lf 909355))) (node (node (lf 11879456909) (lf 3506559) (lf 1044939578161299492) (lf 11879456909)) (node (lf 103916265447603) (lf 7896134300734210031662) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232775720983) (lf 1026943867054456916) (lf 52232775720983) (lf 52232775720983)) (node (lf 8892402629997261095088) (lf 5682263785514463297550) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214813717) (lf 8926101558) (lf 1044939579771912252) (lf 2214813717)) (node (lf 8389107765) (lf 8412643138097551884340) (lf 8389107765) (lf 8389107765)) (node (lf 8389402717) (lf 1022405085873045518) (lf 8389402717) (lf 8389402717)) (node (lf 13872496542763149099064) (lf 120955809267726) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 810740302977712260) (lf 138547525812300) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8486430125394151096454) (lf 1035945568885194806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 15235153968) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 7231844335302459260950) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1646745) (lf 3506533) (lf 792721501656055840) (lf 1646745)) (node (lf 131403519221903) (lf 1135039055815114757) (lf 131403519221903) (lf 131403519221903)) (node (lf 62127843418185) (lf 1080981565829988428) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941613) (lf 87970325725196) (lf 1941613) (lf 1941613))) (node (node (lf 14161240211) (lf 963865983540641799) (lf 103365233573926) (lf 14161240211)) (node (lf 30239992635415) (lf 9150548926545760272430) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108004270019068102) (lf 8855446079352376918102) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2007251) (lf 82472901722126) (lf 2007251) (lf 2007251))) (node (node (lf 6241296397) (lf 136348368306230) (lf 13154893892) (lf 6241296397)) (node (lf 12685090993) (lf 8412724202890844700724) (lf 12685090993) (lf 12685090993)) (node (lf 778319) (lf 990873288526495764) (lf 778319) (lf 778319)) (node (lf 1711436585662906428) (lf 8117261028144852451348) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 96218610196643) (lf 117653516222469) (lf 96218610196643) (lf 96218610196643)) (node (lf 14027399367) (lf 1117024657037197366) (lf 14027399367) (lf 14027399367)) (node (lf 9076843046387410583718) (lf 15235334214) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3391797) (lf 96767089967126) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p39631 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc444288d904ee179c227879c8be719a433885f3045a089c94e8b9925524ae434e92c18f2e23543d788c725570d8c3be52a98e221c6c2eb8b8c8fef16cc40d881f0f4a1ea43f88885112a09dc2f3844d0ccd1eb63d687f6a53b4ae494e895125564aa45b286b90d7a083a955c5f3044e08b494d8b8d0b621a740f4879d11b623743d387a9110e1fd49558a9d04061adc5c88b9525821792955d29d12a209a4962820f0d662e5294ec5f3045a08a4040807904022e44598874725922e5495586b50cd24a7424d86e4a59317cc0ff8a9d166208045c88747044e08b494d8b8d0b621a740f492c1258a17943f9c7f3258f22f444352c58d3a07a495a52c3848609ba960c6030c0a4a6c5c652bf8cea0d9c1a252bd878a179a42fc889114a217a13ac5b30d3a19cc3cb88d511b623743d787a70f52227444387f50bce09bc13a83bd0cb2029c23484730d954ae63a18b30a5471e748f8d29104dd17ce95181cb038600a40f491f1172217ac2fa85f30d761acc35c8a9d172a2d9433986710cd2253495c85790ae62dec5c284af09fe14ac38785490ad21ccc95dc3b30bb14ae659887430d3a1e7495bc8dd0f521fd495ac299255b08fc13752a585720cd2950c145024147c68f88747166147c62ef895123e24ab45ca51f1a54a2e642ef92a303861b0495a92a10e221c6c8f88b8ca56b1a74959c8c725631ebc46a8796a543177c9528b990d061b042d992a303861a740f492a123e22e3430285e511061ebc43b889d25614a8634186730dfe4a828f8c6710cd247c2958c5c30d061a743be82550d914abe25384e6a54b16cc95181c30d3a07a495285e50c064a6c5c68605255e2e5294dc6710cd24a6a957c5df12a24ab635b820ca54b1a7444188870f5e1e9c46d8b73254a2e543ce92ab8d6a2d94954c6730ae615e45c28b7b0ad24a9e2578548a54b1b042ef86710cd24a9c9528b8d23e3175c8f885dca54b21dc2d9872125494a9e43b85b30e221cb45c692a58c0a1a042e083ab16a94a8e4a8928ea5431dec2a98548a53f155c5b9529d8d3a19a42b4879106ce49445a1529b8e5a175a94cc8d511ae20d294bc8d7118d4a563ce929104e94a4e45287f4a5231fd445288dca51f081c35d820aa51b0c6c031928b902a4a2644d87b6a50f0e6c1ef42f98076089c0e181e285df0bbc38082f8a50b12bc2a540f381ea03cc387528385760d12940c0390e56044a93fc7070e1a13fa93ec0390292020a939c5f1080649ca93dc1c303c2077c39882f2a14b070c0f050a186b2480a84ed09d214a0fa4850509d87de0fd484e5273809649ca93cc04b0456020a085c0f1021549de1108316a4eb03c40a4810aa4e7082c01483e0a4e301342018082a4df42e436290aaa4db0de4841526b86760572050c03701411f7646287dc8017012c0055269844e012c0e1820a8017082c0098082800b012c114820c8003002c002800124cf018c1e387b1105f230c41747d59036232c3ea5265815a0692931c1d506ba493a930c6990e5a1e3292fc325064e020a92ec7430f39496e2068082a4b319543c188c70f5e2064454832d0cc61be232ac6550cb2495e37c832d24ab22b445e881ca4a703bc0885251a43a48243ce524f8ac60eac390809f0b62171c43d87a7249b1f9c41c924ba40a199421f524980ee14ea44bc83d0cce1eac44b52478d7a11c2922c74d0a6213fa921c4af23da1544920c42307bd48fe46b8818a47b0ae43a18335247748243cb449fa43e165224cc49900f6127a91cc475082610f291bc74d0ee148d61a483470cde48ce380878ca4631c342a8522f8cf6093412786498c921542916c3d5005548ae23a8598a453027c75e52058d2648128ffc5b10e461a348ff522785760bda912c50d0b29488e2da85d4a4431bfc2a7521d82ae483e1ab8241066147e61ae81d5020e3e4a8ebc32305e529be203876c830b47e469b91d7241e34e490e8553036247e469b91d7241e34e4393857714de06143c6521fa3c621aa0c2c35718a61c9c3378c97013e0d745c7832305760bcc1a5810102aa2fe40c287430fa61e643d688e094df06c48eb8a6f192e424404f8eaf01ba029290ec7270f1d486e08d81a2a41b0d6c9065219895e485e20f8548a42b107c2a8520f8aee478446387af11aa483a908c71f0d220d7c3be51e18abe47828ebd1d718a648443d788c706ce34e42af834f24271a443c0521191aa15dc907c7990e862fe2901d2030f5e231c907881b0f4a23643cc879b0dce194c3be520f865e1bb48fb520d8aee055c2af92030f5e231c3bf86e70dda1e64905c32f24132364903c8cb1035480e40c88d5065e1bcc3cc51d7a3ae206440d87af0f4a21ac3ea88d92405481604f8264a40715dc3cc879b0e6a1d043568d0d1992055c0d881a3022a12bc20f85030a92142c2a98596a4030adc19651ff83aa171a8ebc157069e475c19751fd8aaa47ee23a8594a3f315dc39b879923f223543d7886b0362165c28a8cf0a3f3157464b51f7866219643be51f5918e1ebc46a8798a3e71a443bd51f18812193a8f7c1b10b2d47b620f84af0aa147ae357823f0f2e47a633388d91196224a8f3c2c1041547961cd83fd0e520eda8f1c8d711a9478634891df86c61e028eec7ab11bd476e2a7870d0695476604f8188a3af0ae45fc51d58a9e192625a84b70055191e32380810c91) (ReplayFast.packedGroup 6 0x4d0e9668b9916aa1a5c5ca8699171a19b44a684af0a922dcc3c4856907562e141ab848122da45a420283baa683054411a933f81ce020a99ec82710454ce6406932d914a2222966d33911ae231c966932ca67714348e5533986b220641208b31266f0ae419653358b6221dc41a85c704b61102999c8d510324cc63cb86f306594cbe91f88c6a65b19fc1ac8780a6571ea433e5329919621b2993c1b10b3120fe46b883ea57b16cc95e53258e7e1a9c3ca532381b202da990c11b060d4c7e1e285e2a46748cc1a2531d8d2e1e3298dc55d0d26027c91c531982ca05d47be5317813e0eac21f52d58812020a8edc4730c061b6a8ead1d50696476c16092d4a62b4a2403151d58cf6093412791d4a62702b47b0481790d2205a988c5f10c991ebe3d787e4a61f1a843ca530d8d6e1b82945c8950ccd20de2b4928b0cda1e42138c94d106e056c1388b5501464c1e04f8ed8a51715a43c786ff0a9120de41b8b99260e093c21292eb0a9a15441a785530e1a2dcc5aa834d0e3a1a3c3c188c70f5e2354945530784e225444a685f3260e0d34986841f16ca2d541b780a3153a02f404f80ad1c554c364a689510be64c1c1a5834f106e2e64138854d0aa2154c2578b7316aa2dec38e868f0f06231c3d788d526114c2e1e291b6a6131d043cc53078cf6093432445f38e1a0b0416185f30aa14c1625a802aa607152c386834ca6031c745b947a58f4a232241bc83704e225342b4854d084a2d545b980a30ac6027c76a52ff8f5e231c3be52fd84920dbc1a452fb849219f297ad2f510b94a2e138836f153a2cc4357925c906f4a2c1b38836a5d7056c212923125f120de9458b5516e620dc13892610f1a1c0497c8b5516e62e341d58b8503622534051809f25d54be6127815b06954bae73e8ec307764a7e03d807f037d20de5c281b1253e4a2c138867f0d321a5c5c68b95013e0eac2408441106e1e944368598a5cb1ad436d52e38d5a1e6a94fcb850ab22dca945cb8517324a7c9718b8504e24654138894f12962cc443990b711aa0df41bd87af226a454c435928aa5c706c45c248738e861e623d5c7ab10e54a2e11085990b2e034c1fb813d00c64a2c18e52e18e3a1dea96bc0f7024d14f628684e88a731a44970879484eb14e403f853c84e309c42bb8b8484e309c4127824d049219ec33a8951129a15fc2be92e516ca2dec0ac802b07aa11c42338491016909c62bf8b6504e21ae435a86bd17222e5454e873f05322cc40fb8274a5631c74283c68f25e509c628392eb25620d342bf8b650afa2dec1a2834f12a225342bb8b8502b6056425785490f52154c2b48b730cfa2e6438e867f0f06231c46487af0f4a220c46a889f25ae11c42338473091e12445ca80b50d4209c414482930d954b5e4a689510f520ef41ed8b910b661cfc35385e703d22cc49718a9d23ce0a241548b948a0f15fc96b45018a0e1c1428052f78d5e4bbe3a18796a5630b0495892ef0e1a15f45bd82c305821c1c4a8894d246215dc5c2815b00560f5493f85090a5e0482975d2eb25c94bd645e88da8843108420e802aa5d715f45bd92eb25df15fc5b252eb92a225342bb8b85083e056c0ac84af16e61ea42a485530ad22e645aa871d0d1e4bac9778b9125e71dec978d2a925d94bbe1ed874f0c0211c4233828301b602d2976c73f0d4e1e5a975c6b90d6a2e445ca873f23ce4ba6954877aa5cf16cc2f352e383d207dc9718b90a5cb15fc2be8b6523da2dea971c3db0e9e18023c2c68f0e3a1e12970d2a90f014ac65aa841f16ca108c212867b12a2253495b802b058612dc1a5854b069e154c2ba8b850ad22e645b9868f0e3a1e0c46387af11aa1ab495852df9d7205f48ae52dd845a089c2eb52b38cee0204116822725654b6e2db85bb04114b663d788910ccd4b5e20f8b64a5ab0b0c969c4250be54ade04a81590be7108c015427183d209c42f98249153a1a842bf92b70f3517ce2f98270a59f4b1c46d45f38be62d523d4c5b90b7600aa2f9c5f30f514b2e3a085790f294ae6467883b914a20ea3d4c57f08ee1a1c35087a90d9622743d788d525721e523d4c41308ee1a841498299153a0dbc14680a708a62cc442087430f5223743ca48878d0e11dc3d3c413013e10f2138c88716ca09c45c885b70be61e9c124824d259e4b2c39a87410bf20f6c5bd52cb83d24b2a967c951045a081a958d2b90f2d1e9e96a86a10f4e0d3c1b38b99259a1e0459888c70e864ac23d3c34516621d0c3868707056607a43cb88db0f4e202c183811525a6046c96752d58d0a2d52969c3db02362dea443d2b9110d4b468f1889ca5771a1c95a86c90fde235c44e4887a3ce23743d487f50d4207a495a92ba84e31cfc8f388db0f4e221c13851e78d421e5a138d1e70e7e16cc35081e90bce0ef420f86870d421e5c46a88dd0f5e1ea444e87f504e24aee1b78a9ca56719b420e92baa3cf1cfc2ef86a103d2254495982b30e0e1c348f382c300fa2cc409092d10f4e236c3cb52d18b66202c44383070bce046c1de92cf8a122dea959c73f03d24b2c1a2834f0e7e1a841b38b990d064b349598780a59b15945b952cb8d4208f41248a9d053247c43cb52c98b6a1cb434c85d6a58b426c94ecfb902e23af2138c5f303d208fc14c86cb04e211cc053846a8be74a745cc86910be54aa694b88d48fe316cc33388930f4a)) (q (ReplayFast.packedGroup 6 0x3a040d08259254523f611f86af04aa096c9518e490342388a405c03d26fe01cc0098065040e42ec47e8905127a297411f82b503ee48443578743119e233446388a5117a235c3fa880b11aa09dc9cd830691fb01cc009806500e200ec10390bb0e860044090800f00de02d4344871b11fa23ac4a186af03ee41b448188a5119e1df2481c23f0b6200dc01e87f5111209bc2f282570b7e3a3a47ec743001e01bc03280b500760ad40ea906d11fa242435789030e9a28c408d8fed1dde0dd41368fea92071c6c34485b1148a3b8c46b88a911aa1be43ce84a50afa240a522c71b0b621bfc5098d6111ae22a446a86f90f3a129c481c57714624d3c52248fd856a1d0c01c803700761a9c0fb89030e9a23f408d8fed1c8e3d9c1bb81711fb1240e38d86890b62362477188d71152235437c879d094a15f44814ee38b6221dc3fe85c305ae180c184876e9b131c6c2d886ff11f2358446b88a911aa1be43ce84a7120715dc47e934f1205358638d86890b6221dc3fe88c70b8e0b74264878294b31c6c344877c912300ec008807100ca0484007806f016a01cc0098207007200b400a803d00ea25c4471891911da25cc344871b0d5e0d7c11f81d50e7e41b40f688910d6a258c1ef80ad1e423c947778f271dc60ddc1b9812b07d229649468f1e912300ec9d4889111ae36246b088d5273706843ce48918b624ea446b889111aa199c3ce84110afa15fc33e896b12c60d0c8f650bb8b6e4e6a836d0bb1fd23c741bb819520d94ea62d888770fca170c12f93a78c064e9614986dca747200c3f4c8a50fd14e8686a8faf05a644ea6cec1671b394e7e01c803b0e56489a9cec6b5091e11ba900c24324014e6e317874b270d4e66149826ea72f3e449c9ce7f02ce40da9c7c6b5091e1b829bdc62f26cb1acc36e53338efa4a5e94b933290832294420502da5fe39c40b3902ca5ff057c0b88e5a96674bfc40c44f189e21c3a43ec03900764dea3f8c7f10c5e29dc301803d26fe29a4038806f007200ec59993650d6e0aa43709399272e1a9c39f868d0b621c8c2e1887710f621f446b88bd114a206444187e710064e3c2f281e9051208f412489b3056e0d449c9539980e201bc01c803b03aa4e5e4aa872b06460bd43838771272b168c0df5393866609940b382dca723090c19652ad91c24bb2599c7f10c5e29dc301803d26fe29a42d893650d6e1a34154873f0d4e4ab44aa872303aa170c43b887d11ae229440c8883100617940f4938f071a0e3c144834f0612092416b8b3313654e3e1b78985136609049c6c351266d4ab601c8011001e00ec19182ef06ca26cc0ae92ad24a14e2e16b938990fa22944015365a6ca01cc03287f10c5e004c104891514ee00ec4c290c383ee430a9b2c7f10c5e29dc48a86ab0c0600f49bf8a690b6200e401d938912aa1cac19182ef05ea26141a7836505661d1c0fb89b30bca08fc9b25389807a4dfc0ea8a68a6cb4d9419652ad8afa15fc51e91ed13f5495633a86e0a27b3ec4169913c9e17495437c47ef91ae1fba3f8c7f10076372c3f8803d26fe29a46fb85bf1c31374e1098dd29c431ad424786da94b3296401b803b1c4203247854a59806e00ec52c4e6991ae20641964a598186030473447f1930a1fc437d8065002601cc9568a59271229dc35993870dba0aa410353898e56255401e937f14d201bc039807100ea177c005800f00ca005401d90bf122a4e2c36d848f27114e2e48a806f00e601c403a85df0016003c032801500761ad49c4c9fb07be02e4226c23f0d1a075422652ad8fe21cac4aa86fb007a4dfc53485b100de003c0328013007601cc85f8915040e4e1c53b81f70e8e1aac05a85770f3a237445287f511124ab42f386dd077a1ad411f868d03aa11344fd53878d6617ea9c2c55524494ab63538293217e24540fb92ac8fe300f49bf8a690fe227ec35a86db091e4e144ee8a23075600f48d5538594b215bc51e93838ad648623f8c7f10ae615e452c8a3d27031d34296876c8fe31fc485fc6b705521b723f8c03d26fe29a4032801300e61fc453b874b0d66081c2fd47f18d1a003c221806500de02e448a801300e6177c10487f1130a01d400a844300ca177c1ef873f047e1ab401b803b03ee1134951825504ae3a2a3f8c07300ca004c2ef820900ea005422183df0e7e1a3448a823f001e01bc05c86ad00760d3c4c281f7089a1fdc0ea933712aa0d944d9444d8e7e1ab40fb8f1d217e11343f8537f8b6a1ca431c85d4a6fb45fc2df90e0a6f70c8c17a5379914a21f29bbc6a70bc54d56243935500c54dd643d88bd11994dce0a18082a6c34d8c9b087708f87230c3e153718a6e020a9b0c14d26c122ae46588ab0df11ef646287bca6df14dc9b6c49701052cce15b82b916654dae18188db26d322f440553678e4622b645e88ad0df11ffe46587fea6cb4cb440f5363829e4d860718082a6bf102c3b6535d81ca020a9adc1ab07214d661d384caa6af2134267528980c64a2443253558f6a22d4423535386fe1b729a8c15101054d3e2968502a69b0abc1568082a69709041ac8330a6931adc1465347895e0e8c1ee53458abe4c9a990c74926414d0e45e885ca59b4b341388b42a59b4d145b992cd17324d0c5bd87890ad22e1413a83570a1a45c29a2d2cd17321a645c68b550cda2dcc1d5894d0a9212d41dc85632351) (q (ReplayFast.packedGroup 6 0x385e0928be30a7e4ea2557caaf20824ec2557cd112082455417e90288d8708343618077155e44c40a7814521063ffc0ca818f1e6a4e6c8244aaf80ee411c6888aaf1c2e4b5c0a08f33024d2abe30586c5155e381c1368f57210302d404780910cf9385e03b86832052385c285814f029642e47e69081155e09b40c78f63273641aa840c7130e721d5c45c88cb119205cc3be4e1785324202361c20d01061b0c45fc53f22611b0e8238d110d86182c14c8aae8d87049438986830d862f7c39d93a90a1615040de8757072222e41a788cb11921df2361c1250d8609b47b180d7217240a40cb91d28d871ce48e286c3024a40a470b8713155242042858757117e229444485e309ca474a840d3a91551411e7fe9041024a051489886c522961d548df5041a08243d488c82fd1ffd410668886c522960bf480d4ffda22a455417e902925ae04940a0812700ee3cce9d990b8962f0834327937100ee2c5c69c8b1b18024ebc0fb92d70282049c00f80b5208241ec0c88f2e962f2c5c58e8c031a7607dc87a8d11a22a1b148864b1780ee2c5c898814f028a34445fe860b1ffa42040c78195208e3ccc9cdc08d01692c5e9d58b1700ee182c9cd92d70282049c93793b3803e02d49d3cf63032241aa9b8c20d0c9e04949d793a726e234445fe860b226d34469d8860b1a22046c7ff53b1a1e6445c17e8ffca75f34e458d8c01275a34529d3c125274e2c7468b8c031a764eb60fb811b1ff54e9e09293a727570a6455a53a9a052473426f91d2a74f4e6c58bc299162d4e6e305911503ee2c0408d9028a6e32c7468b8c031a763fce08d81f71fe53fe60fb8ff8a26344dc898875522310e86237846d07420f829a7c3e10b720e8c38753298cf2093c126870f255b12c4259802aa3bb1a9c2f248438d5a114c3ce91dd10854a8e06d845b2401116622c9240a403024405b51b3808e012c14550f18d5e15fc056925d21874a4413b506d8afe15f465b4fed8e5218e43b64feb8d1a075412f47778eee3fa602685009fb31aac39f879c9ecf16c42d98d2e9e4f104c23a84529e4b1ca453785d49e431d3428186ff0ee13c7e35786a7162d1dde3a685010a060e8c1ef47758eea1bec3bb4f1d9d6e3ecc0b890949ddf100420383a49d1f14d49b84e8182be05c47304e479c8e05d40bc8e3e9c8f3f1c0b88ed49b1301ac00d81e29ac339cc7c5817f21292cce7a691870892460a448d0331fc6066c78b47f38d6a124c37047f18d6a190c24686da817301d4039803b007201bc03887f1017242fc31787f311220d3c6c4899b86460bba448c07500e601bc03880b905521adc37090bf0c5e1fcc3f8803d26fe2244395832310fa0acc3838771133626844b88a5d13db090499b88239046209c956499b8d221c6c4cd8241065a1c6c59949b9918e206646b8819266d266e348807500e601bc03887f3134a019400a80751c8e123c2ce852d07be263c51889970afe0f148d9489180ea01cc0378071017242fc31787f30fe200f49bf86911122268449e8a5d04821c7c4dc489180de01cc03890bf0c5e01d43f9871b0d2242fc317860305521adc37088910e3616c4348891f134a266c4ac81d50d4e123c2e1898f10ee15fc46b88d524b9266e38d85b10d22247c4d2899b03aa15dc2e19325139f478c43b4891848222444a189b98d4e4cca448c24103aa0adc73493a88fe70aa435b824906de002c14440b98fe200f49bf803900ca004c01d80730fe602e4395832310fa0bbc1598707040e0d3c3b790bb0c061a444488241065a206440f88d7114a231c44489b9120a1c6c3c1856511f126e64dc897114ba224e2d98892937316c438d87831016224c2b28a1291271aac3a38e8091231a444d088f112b226942d8871b047e07dc35587470bca220c44288d7119621dc46388930b821e0c333842b13191fde0ea90e08b37166c226d329119102e63f887f31b1200f49bf8065002601cc4488207217602e4475893d123e250c2d8868904860ae419681f70e8e1aac40f87f7114a113449440b980ca01cc00987f10fe636244488207217600f49bf8691017224144d08a5d047e48042d981f70e8e1aac40f87f7114a27b4226c7f511121ad413793a70bc902e63f887f31b12224415a81d5017223c4120832d1032235c6b088f881731fc43f98d89112207542d88013001e1a4438f806500e6081c85d806f002a00ec03a823f1d1e480440c88d710ee1f9446393a90b8e09943c186b5086a02e41ef89cf089a26e2747c1d5217600ec86189a49d0307dc2f24e47934a266c2af92f29b130d641af891e948b1abc9994a31931a15844c947af8f5e2062448c7f31121240e37f84f30ee123f646b88d525d9224648c803d26fe1c7c4ac897111da4804344881911ae231c3c1880b8ace257a3f9c7f30e560aec43e47f380ca01cc0098207217600ec01b803d26fe202c47e87f306be23ac4a181f7217a096c74647f380ca01cc0098207006e00ec01e8743112223ac49e89430d5e08fc2d881f7220242f474685bf04ae17943f9826e912301940398013040e00e401b803b1122241452e81f7217a43f47468f9b04ae0b4c878837f21ed23f64b889191123075401d90e090170194039801300e2081c85d803b006e00f49bf806f0022003c3a980b5024222443a1880b06be23ac4a186af047e07dc47e8fe91e3a) (ReplayFast.packedGroup 6 0x17ee2db85fa8bf316dc2fc41df8076077a0f3c03b03cd078e01d81e283cb00ec0f243b3807a0eca1dcc03d07710ede01e83b6877700f41dd45d98b6a17622eec5b50bb9179e02392a28a2700ec6c443c38d2a4dfa1dac04b25b50a6e01e91e4848b3004122829a867314448e542458cfe19a45fc8be10e8a16cc5588977024a211c46a88d7118e0914301833903d21ed45ff87130c0e1dec5f981dd1772020c8f586c3084e44ba19cc8dd114a22243fa866d0cd21d1435585b30bce0ef41e28bc708d6029c3db424597f22ac442388dd114a222446a88d7116e1d1435585b312f225d498f85e323ba07b41228bff0e261d5c28984e10a220ed2122c66d17f216cc55886690e8a1aac42388dd114a222498f8bc708da029c8ee81f303da178c1e187f512f225d43a9833922323ffc13981170232091400687a3102e0c6a19cc97512f22fe43a28ab10d56211c46e88a5111216cc2f183c123ba07b43a988c90cda19a498f8bc708da225446a88d7118e21dc33f826b0cce0ce403c8e1701aa192c5dc85cd0ab61e04244c25904aa3a2219cc977010619045f9871b0b8226043bd429b97f22f843a28c01024a0a6c19c857d25da236c45e885d0912180c3ba850b0c1a04945fc8be106721afc24485e1077a2ac497688dd114a1fd433986ab117e029c23448bf95621ede11f8276891315f489a897512f21d4c55885b325da237445288890e8a47740f686ab0bc60f04464857d12ee09ac58a8bf30c82020c05f8f3086732fe45f0874515621aac2d9897912ea04945ff87130d7e4bb422188d511ba235c45288b711120ce42f187570eb2477409e84e10a2207b41dad01b116a3ffa19ccbf915624bb446d88bd10ba235446b88c717c215f45ff8977024a0ce41da820d010643ec88487551a22150488743b597fe1edc5f0433997fe2fe43038bf30c062f843a2897703d2178445f826d03ba020c24487550c19077611d81dd162d0a6e5fc8be10e8a2ac435585b3180225e44ba8125076a0a6c3a992ed11ba229444491dd0bc607b41e08339223244bc7ff8ddf022e4a3405f80c721023cd219cc12512ea25e45f08753156216cc3a292ed11ba229444491dd03da1aac2f183c111924c7c5e3897704d62c545f985b50c82020c05f833920222abc8a2433986e2107c236867d01ae0ce41c84f31a04e2abc8a94e17817e25e44ba8beb1a2240448c481170c1d34461b881bd07220d9458bd211165d2c5697688dd114a225446a88d710ee16cc344871b0b824bcc333898188562ee2464d1c522aa44dc58a9028908f15f47ec481b8d1e2ee22eac34f26b50a6e1da8bf917c22ac46008977024a2ffc14d871300f2175432385b5130242041d045d58e8a1aac2d98e19226e40a48408f6304da44542f2820f110600a446b83e1116e46e42708756876b25dc2ea881b108e43d46ef820d24d2083c0e48079218e00a433e88c925662fcc1da85bf2255211e3a98be112f225d40928223108e01e405f820d221a43ec7fd83f9155d211e111875317f22f843a28ab10d5616cc4bc8975024a211c4c0857d1fb2237445288890bce0ef41f78b17041e008405a841f08d52c5e8868ffb162b034c557c117251926065588be117f20f8c5e380bb015a0f147a94847a1f637a4423820f039225f620f867c91932ac45f08bf907c62f1c05d80ad078a3cc23cfc79f001922d6069860e908f2ac45f08bf907c62f1c05d80ad078a3ce240dc5d517c225dc5ff829b0f6f14fc5fc860717e616d44bb87b70eaa443c934820f25ba43a40128731021e2cbc1698fc48f6f45342878bd48bab17543dac6030eea142c5fc85e117c21d14558857d1fb2236c45e885d0c1b139c2538bd48bab2fe40f48603180225dc5ff829b0c0e08ec5f981dd0baa2cba14ed0031e76049c00f80b48537193c58b829b041a0494041829d0c1a34dc5ff8b191fe6344a306c64f117d0a76092820d053a34dc5ff8b19275a344a14ec60d024a083414e8ab10d8643ec3aa853f221d1b0e5fc861117c2088c05f85e104da12243da86c30272045c7f346c392f225d403187b71136205436147b581ae3d4c1d083e28d870c5c2ead2f1242112268018f3b01ae42240cb9152853b1834092820d0c9e1b0c2448b13053a181c2f090031b362c3480b830f07c22a6c1cd87310ba912260218223017e07dc1368a6d1a1a046c801901b1dfe0c4c3aa83f901aa018c80f8e530f6a150445a8581013e211c24446c39ff643ec3aa910f0a8206f483d819722251836092820d0c9e183469b8bff1632344c08d8ff88c1b0494106864f0e2618345fc8be115621ce4814911504da3d8c9d4919701ae142c85c8757031e22e483588cb07220cec464881b069e47dc5d3460f87d64d52306c20d0c9e3ff214ec11b15f90a6e10686c31c2e01dc0948aaf15662fec4be8981053644dc306860f041a43d489785e1225a0f840118027016a049c79a80c71e650a6e688829d053609b458a86c50c1a4a348a54b15a38a45547b1928d016a0fac01183e123712abe03b8aaf25ae05040938027003e0f8405a8b15210641240c88f34962b344493793a70d8a46bc7ab85e104da2c5270bc6c3041a049404180bf155e2acc5fd897d1302385c89b860d0c1e3cce88c8f331ffd385e0928aaf130225f45fd80bf0536385c362860d2296406c799c12f2519)))) (q (q (ReplayFast.packedGroup 6 0x1cb43c5856917d62f54135c7170a2a1d5a0eed04117fe2ac45fc8fd911be1eac46c87a50e2607745f58bd50a2a17520eecbf920822ffc5588fd911ba4cb446c87a5022e443c1358bf303ba1cc458b41dd95622fe47ec88d90f4a25ec4bb85d724d246540ee8d11010509ae39f86ab0c0e2c542f2826b226d443e5ff871317f23f6446f87d711b621ec46e932d0e7e1aac30185e50bc61d5c1de850b221e2fac896c51517a9443e28091350b5a045413681ab034d12ce28084ff09660482820c11715622fe47ec88df0f5623749bc874d17aa44c4887904118021c748968bd50e3a1d345fc82370c961ca43b8852d17d6155c8a5c69125e544c65ea874d0cfe44c460087270d322fcc5dc872107561dbc30185c0a26319fc336871d25e6154c953504197aa1d345588bf91fb2237c3d5910f18021c74820912d8eea1dbc296872917d62fcc2ab91158d124bca887c7270f161dc42a985690a1647bc5f5504197f22ac47ec8bd50e9a237c3d588d90f4a1c7482087290ee2142c2968beb0bab155c3bf85d50b2d41063018ab117f21aac5f9823f1629405e394864a91af1c8414bc3ab0b8104663448782822f0464213811718022fe45f0812515621aac7ec88dd11b6237c996887b0f56235c5ff910d03e64104388872d052e443a46bcab11fb2237c3d588dd25262f843a286ab0b661c9c82086690cda19fc5dc91eb2102104c2368bc6884f15f45f041178232045c886842717fd10ae1218334884f1c4c0028bf917c21d140928ab10d5616cc7ec88dd11b6235c949932d10f6443c30385e117e6405c1f082450052445433f8bb925e647ac213842b2341445691185d90e62429e11781dea02f2ac48c2901721020df47a98195214d443e3a285e30eae1384814510d846e193a87dcab1232a409c840837d1ec2065485b411797c215f408b507ba686139a1d0c0d90175045e3a9811917f22f840928ab10d563f6446e9293022e0e8246bc2932212235c7fd837d032a41ea08bcab112ea25e48a991952386409c112837d07f2045c84090b7251a030c7b043a195622fe47ec88dd265a04645f087450d5616cc2f188c3077a2f1c5588bf91fb2237494986ab12f642041d050e9847e228a1d0c3a1211319cc23450818526029c11f82729193191c5f9860723a50a768a98755239509161cd83e0823325ec1228bf917c21d14558857d1fb2237446d88df10f61eac08c8bff03e64104388872d17aa42045f942978c0e2fca0f9cbff26f22fe433f869917e62ee438a86070b820eac5ea4119a1122ac45f0857d17f23f6446f87ab12f609143a281250b6625d44bc87530e4e4104336867f0d322ee48f58417082a104c5e381190c061dbc3ba870521d1046611f857d1fb2237c3eb88dd265a4a4c3a286ab0bca178c23681f303da0f0405388c904e6192c14b807902320a740d390f582724a32874c5490ad214ea08cc117023242963cf87a2a1132ac45f0857d17f23f6446f87ab11b621ec4bd82450e8a19a482087110e5a1c9c5ea8bf317fe420630390478a1e1d5a820cbe10afa1e2c2b48beb1ffb154c5ea850d23dd3fe61b39251174d3b8e3918ee2916b011445a460f808a183a7f9c68d26693c9602390809d0312549b7490385324aea46bc6af2529232e01d927a918b16d479248c38e8a4c7a45ec04d248522ee349924e916716cc8ee48b18e0a240a457c1751d0122a60b992fe914b16cc9bb489b8d4a4ad2446c37b24d9220e043926a8b8316c42e045e38b66178a0ebc03303ad0ebe01a83ae875b00d41d643b1806a0ec208ec04102390426018810883f7010c0fd41f9808607e20fec04303f90f2602283c8878f01141e343cb808a0f2a2f2c5b30bc91f2e46587ca909f232c4274879919621e23dcc8d70f7121d646b888290b3235c42c482b913620aa3f1c89b0fc5212644d888c8ff3226c3fc483391362122413c89b1065203e413880e900f209c40347ed904e1fb23ecc8270fb11f4e41387d290ab21d442a483d90ea20f23ebc8750fad1f4643a87d091472294945488f914a228a43dc8bd1175200645e880090a322f44284867917a21ea412c82510cd212e412884a90d321a444747fb90d21fea3efc8690fbd1e8646287a090532314414479f91861e7a3f0c8c30fc11be645986f8913322c437c47bb915e1be23dcc8a90df1199e44c866680c71eec03147b38f72018a3d8c7b300c51e8e3d88062801b1e8c00647a18f4200322e1c5b10b8517162d885c48b8f16c42e34f398d26498a799c04d2481116602684589e63011c9004eef8b723bba70bc049254121f6395887c9b13011c9914aaf8b6e4e1a4c0c04d268d2356025928e917f037c05048958b6a4b72444c04d250d217602492d68feb1ab496547b7844e42923dac03924e91b0e1169272821700e408546bf810e0282103c04b040d082602582088417012c105420f8096083a1f0c04d07c10f9602683e487bf01341ef43dd809a0f721f1c04d07c50836025820c83c300ec0f040a3806e028a0e6c5bb03990e962dc83a4822300e4088410d8072043205ec047017918062db86008c1b00e492941238092048a093c049024d049602481248177011c05d40b5808e02d205bc047016d029601b80a4821f00e4087412180920482089c0390225175e2da85d68bb716d42ed45ff8b6e17fa2fec5b70bf9) (q (ReplayFast.packedGroup 6 0xc8c1c08b2f02260d84922c1071f5946ee37d84b2918b4cec08b852b095e1d3499a924517aa19b41ff840307fa2ee42d685a50eea1db446285690e562fcc6008b2f07560e041b091649da31a3c39f86030c7e22945f984e10e3617048dd84311da14dbe1de8466a68f0d843c1533b97d615dc08b807f00f606fc931533580fe1d3429884af0a0607b42a852ff8d321cb43c5526b8802100c3b652538eae21d445b522586461dd27fcc63f11893c8618482f0962f1a647904507811a02d208bcbf9162e3fe45ff81170afe15f45e3850717c145563d288b8822f2fe47fc8bff0e722c5c08b83091192455499288db11b221ec3d2928b18021c4c3ad850b25fe206c2d4926b0b4945565f09253244a05340a18151216e409c8e585ad032a13847b0845f236d3fe658b8ff9266a30049458bf317aa0eec8aa8bb8a66b2fe499288d90f4a2f54991c71d263f206c985c565239d4bfe46c87a52432206c38e8bd49ff3109c58b81170e9a14b47fc84af23da140c978c0f725bb050c09052dba4be4aec96bc4910b593fe63a6877702860484259802707bd2c5e08b8beb0aee3fe45f5857717f22c5c5f0932511be1eac7fe8bd5239e15545dc4b1797d615dc70a811717f21d3499288d911be1e943d584af162e3004393870f259648648f6855301fa06c485b8597029a142c0908502a5972ee45f58bc7093211d48e152bb837a497a896c2390c953fe65fc932511b621ec39f86a706122ffc95a8bf31ff21c4c896875aa56b1c543038758962f0c8c58b52b3851a0a3c123820aa5430524087528d84920d121e0c1d51dc50a7604680bc822f045c1e0928d053a109c5fc8d110a0e2ffa14ec117025201dc03e8bf912ea25e48a992a117fe193c8e9829d044a18440a78145216e409c0c7819520d23d848ca808d016a09f41349135019e1fee3d987fb05414a865fc811707824a845f087450a6e1dd48e586030d4e4c9446e932d0bc613848138141027e2174958d0b71f96057c83452a180fa4a82951c607052f1a2c14b528d8782045c03e928d24a64a86688852f17fe193c94ac29d23a54a362bf8bc6962b1a443c143c1822e2fac2bb8b1517c20f045ff85112396053c931c1b1216d0f062bb8bf912ea25e45ea874522a64c9446e932d251e1d4c094850d094e472c931814f078242dc0da928ca51f089410b88b2a21f0eac8d45017823a1f0c3d14b1597f2045c6888bff17d62f542bb932511be1eac46d887b0d4e1ce428a87170eae181c5f98b151ff3300434c872d1ff13c8639692229a231d3403e85330eea405c3b8411797f225ec4bb81171a223c845f0857d24a6489499286bd083e2f542539263077a443c2334f219a222fe47908bff251e15fc5e38507a432154c2b48bd518022ee438b8506a51f2ffc5fc932511b21e94464928b18021c4c40d91cf0ace2ee240dc55310361dea790cf211a214a2e3968699250f15a43c5527b811a362293ac08d016d49ce336878aa4db03dc0ae526b81ca1272790c74d0a5a3c84259812101ee22f2931c74511ba498c46d42a7854e0a8c0415263a65a4d0c45284e70c0643ee28587749a232fac2bb8d1117d615dc5fc90fb24c62f845f58bd50a764cea931c577264a23643d288dd265a1cfc70a874d17aa07cc20f8c010e4e41043b881dd0c060ef445250fb8aee2fe45e3925321f64c92929cbc717f22f841f1930aa1f7236446f87a50f5643ea8ecc1b123b1493e2e092418996215443f4ff99ff21e328fec55b23cb1a3c3bd50fb8aee1d345ea81f318021c9c3b8850b23fa2ee20f9c71d0aae47ca08bcbf9022e43ec2bb8beb0afe2f1c5dc857d17c2107c90c81f30aa615a43a68c0117fe1c4c28350fb97f243ec5ff91e517722324912919506e24904600924386ce4982920c7130d1e4bcc2a9921891932ffc4648bf8a44b2f845ff8bd50a7e143c8e55201883e15a42a451f7a65e0cc28f2c11715622f1c05691dd9ec246e606d80ba83e712bc2a485510b3a07ca688cbeb1a222ffa8a6c0e5037d43ee08b847315622fe44bd8977229a43ec5e3910f8922020c5dc841f221e2f541dd8bf322ab0eac8d5514d822e2fe48ca8371229a30041b384a301ca039c1c8514d95623f6446f87ab17d611cc9a251378f561652898c5572449443e39486410ede1dd4382859d0a9143ee39f80ad1086104c5dc5081845e079a820c7270edd175611b864a83bb12bc2a8870f0a1203f470b4117822e2fe40ee85770afe2fac5e3841f095e15242a9856917aa30049588bb883e7140c0f6c0f702410776558811717f23f6446e88db25264cb443d904117fe0774002910d0baa30040f981ed17e64984396878b0ad22fac2a18bd50a2a0dd48c741ed8e2a181c0f645d597fe2ac47ec88db10f6237499692930e2617540f64b158aae47ba2eacab11fb2237494986ab21f60a7488984f70bc246da0f6c73f15621aac4ba9155238a17942f191970eae07b41be813d210242e47b180d10b2602b430741dda0822ffc5588bf91fb223643d288dd03ba19fc0f98c010e264aaa0eed04117fe2ac45fc8fd911b621ec46e932d26f21cfc355897512f2077460085d5162a2fcc396878b0ad22fac688cbd50a8614548e54b158e2a181c3ac8757238a178c8cb913704420fb409e80d306e21ecc1b3881722f249dc167868d0b8517565ff86030c8e) (ReplayFast.packedGroup 6 0x50be0e783a70bb950b639b9402a857027ca14c1070315509e03b810ca83f1c94a0f542590e6045aa0fd41f16e1508e35c874f07b617e2a10c1d50e46170aa0fc7211715507615a88aca8371bcc3ce54198d5e1e6aa0bc72f0f19505607181bea8271cbc1b5878ca823075416b540f8756171a994c2bb26524a0aa06c33d0e1d502e0fb9320a813108433e5407815a104c13b87ad0ccd50163479403a3ea1dea427c84f11b15006994834aa7ff14b49f853fd8e9e1c3a4bcc6b912f14fee398922290df1ca443753f9909e216a9fbc6a727be236c92e53f58e3e1c745b853f38e964fa29eac36f27a94fc63a693e8a68f1c7c9a353ef8d5a49729f6c11b27d7143c27453c385724f0a9f4c72b06461dc29f3c11b078a13ba9f2d2cf11254f8e3a785faa7c31d1c0fb889326734ce418053df8b661d1c45653dd85760d1a874c6b121d14f6e1278348a7b3180c2fd53d785264f329eac24927694f4e1b0871f0efd4f461208359266d4f3e43d875aa79b02b43588272a7971c4c38e8cf6a7930ae499053c7815a1ac4793535b85260c249ad53c582361d2429ec4a70a794f0e15a8b40a3af1cac8eb53c185720cba9dfc14502494ef640386f8a75308ac106532b80f201f40df53238c06175a98fc35d06c62e5a96dc15b02b20d0c995507b80ee128a80ec157065d3d6615d82f2978f40740ca8f5892f7050409049758aee4b8a46ac6bd0cf9231625384ca87cb0aec38742cb8d121c6c3bd41dd811e02f20d9c0890141045e08b81b303ba1bec37f82cb0afe15f45e38be10d72107c90c83db09fe167423342cb83ba1bfc0d98bb907ca3004396856917aa2fcc2a483ab08460b2a1f2cbd517721a3c38885610ef6231c8f183e517fe206e39b879887cb2ee4394872b17e62cbc1d5810723563f2c1dd807f2501077608b897503660774600856917721e2c33686990a922fcc5ea84b507560b2e1dc91aa83bb2f541658bff0e26045c39b81b307ca2f1c35c81dd17c2143c25391cb2616107c40d859d119a41ec23343e58e261cdc356879511b21e9498f42cb87ca235460081170e9606cc462897b12ee0b2a1f2cbd5022e16dc0d9874b07ca2f845e387f511b21e9446a932318013ff60a6808292eb15fc2be8bc703ba2f8246ac1b31772045c3a588c50ad21e2c34c8bf307762f5441fc3ab0ac6469a165c83f022e1ae40d9874b17aa16dc1f28be10a162ee42b0868f094e1c743a0874b11aa4ea446d8bf310de0ef416588d78cb61e7246ac4a710a24d0c26588d507562fca437c74b12e90f96257852d0e1e140c1f28770907f4b6c3b842cb8e3a139c42d884f0f4a0b2a0d9c11717d615dc43786fb03663004393872d17fe2f545f9883f0a2a2f1c8e586b9083e09d41ed85f908e2119c20780db094506ce08b8beb10de1c4437f85770bbe06cc5e3841f0a92154c46b8bff0e6e4eac7fe52cb91a206263e881889ffb2ffc35c8beb17aa14548e5859504ea11cc4bcc3db08cd235e43786ff022e2fac2ef857703662f1c20f85490aa61c443948bf30d121dec46391e311ae4c245f048d78d721bfc37d83db0bf21d9427f486f97d615dc08b92cb0d7207745f0874117722f542aa84a70a1a473c8e58ffd04ea21c4437874b26f24d0c46b897909cd4eee38993ab277314448f741dd8e9e0772965cbeb0aee4b2a9dbd3ab0b2d4ed61b2928291af18ac46b868b17e5077620f85b7095e0f6c0ee84fea7671c3c1cfc39f07654ec61b7928ca75f48243cc53ad86461dba83dc3bd20f54bd697a84e8a75721b443587a523c61dec329879491af180c31588d717e54ea61d5868b10b31c8425384cb10a621349bc88590b82139c9c3c60312f30ef42fc49758c561882165c2cb115520fe356883f177106ce5ea87110d5a25d44bc8557270e2ffc39b879511b6236446f887b0f4a1eac3bd868903654e1e2ab87110e522fcc3449386a74f02b47a753358aca1dea310c5f90bfe19a435d8895266a081a23cc603036b142c3ab41b38e2614542ab87570b2e16543ad81b3036a11e411287b310d218829cdd2a90ef94e1e3bd937f918e478c3cd4ab1820e0b7241fc68b08ea104c2aa8721075610dc41c883510ce20fc2e08f2708a2180c05683bd15621aec2fc5377838e077a9b8c10706c2134c3c1933b90aa2342165c2b30e3a133c3c18101069e0b2c8eb8b2e91ab1d2c315876d0ede142c19284e7077a17e42ff866911aa4cd60e185d6a3fb0e6c1ee51378ab647f423a913711a146ee3be932f065d444e3d591ee9da308b432848c58a6a18d43b64847831e4042234c1210a09109e116820687cb03e496e4117822e4cec1f28469084e0f3e03f91ed079e14ac0f6850088d34cec1f28bd5083e045c245808117f223145f0846917fe143c8e58401081e46dc23391d30d7a1784106911288d34cec1f28bd5022e122c03f85350b5a16942b48c0108d2100c99a877488d34cec08b83e5091614d42d2856918022ee42d681ab118a2f8420f807b17f211a423380a70d7a2ac428380b5108e154404288dd11be1bfc3829379265a1f5c3b68ed1034d0f965e3857f178e045c03f8bf9118a2f841e291b708020f941fe91cb004e46ac0868bd51193131c7e548c5a676045c03f8bf9095e14ac4628bff11924c9446c87a525163004389881b0a921694336840507fe10348dd9222a66b))) (q (ReplayFast.packedGroup 6 0x1e27d80451ea60ba427b8f5b0bea0bb477580071ea20a6c1cd85f70e62173c2e98f62800f0bb477585f5008a3d4c17484f71eb63d8426b84fb00863cbc26388e7000e24bc00483b10b7a0be479585bf05a63d8c79d87672959002602485890b0e3c6c7ab814101ca020c93c82271e760b4c7954007898e135c0048007009e0144163872f021228943df87c1105620941d685210ab616042b58f5e85db17d40228f5305d213dc7ad84fb00863cbc30682ed05d61cac3988f2b1e7617dc7a8893f1ec6253e1169310927f1d542df8a648bef0e6c1db45f5808a3d4c17484f71eb63d8426b84fb00863cbc04083d308060ffc1fe926904163d8c7ab8f511e5600942c385bf0762131c775860d295e1cc42d68a408763002402780510a420ec4415886485d30ba403f812485d317dc7ad80451ea6010c79786c31ec6049c27d80451ea6009c01280ef07c23bac2fa85d30e620edc7a884c7143a283c3aa85bf1e760ba479545d389f6010c79794ad1e761d5450e894f098e0b4c7a88f2b0ba60eda2fac0451ea6010c79785f50df61cac14d87292a7e3d4479584c70b7e283a2fbc0451ea6010c79786c31ec613ec0a28401024614fc077872b05361da43948eeb1ea23cec17c8f2b05a616fc49f44fb80863cbc0228f531ada13ec0a284f70802048c01394b90bee0f8227ec41f08d913ee0218f2f008a3d4c6b68a2d09f613f438794b9039627dc105807d024127de0228f531ec235b427e94b91eb6010c79783db0be2550c7b189f70eaa4b7479d49f78afe27da516c0431e5e01147a98a2d0bee35b4aa3d4b9024d28b67ad80431e5e01147a982451ea2551c93486c31e56176c7b185bf141e28b42878a64aa8f1b0caa381430ee9551e09186c3004a1dd4115820aaa8b03bc09f8122aa8717c42fb876caa83070c0ef553f83c60be411985faaa7b0b041268344aa77180421385f8aa7317741199222aa6f40e474181671f2554d60ad93daa9a3052c085511f8e2a5342869ceab21a6095c88f553395de075454a54c78a2a1cdca638596aa63035c283552f8dae1b4433e552d8afe15dc57053058cf6093498285488be71c342f9552b8b5a06ec0de95270c8654a637183850ee9549e92f80830c8a1dd2a8fc52d0e9a547c24b849524be1dc43ba86ff0c5e116427f551f8ce619b42d686e10db606eca8f55258afe4c92a91c57f0f295486a6488b6a6531d3c994541786d2505aa8fc643269954769cd87948dcb4d34371c6e50cd21b8a461c5b31185546e393931caa33050409151558ef645543ab5517828604922f9c551084a17caa8ac4af09fd544e1ed874f09fd54463098756aa1f021c1a448c9a35623248e5550d91b621ec3ab550b883e119aa84d4cf0ead541e3cb865f06595416400887b115a0b64a81c4bd0eb522863ac887b114154063a785f8a9ff18a435986daa9fb14bc2d654fb8eaa132aa7cc8a30f7553de9328796a9eb14b43b854f3873e0ecc1cd84fea9e3170421b94ef907a21fa537c3bb081229baa76c23303cd53ae20483baa9d34a843b854e78c561dcaa72c3090a161dc2453c83d114d538e1b5878ea9c31a8434284810d8d537e30182930d9153761b18a589e43237446d937910f6170c3ac81cf1e41536e38382f0a997532c46e51dfa3be15942b38acca9af0aeca6b54d982b2535e91382f1029204328efc68323bd535643c889ea8fb51f446d54d38c26170ca678758a9a3184c2e054cf90f222e2a66c6050b81532e44786c8a993478c3ca54c7a43e1e52a62c1550669530e257870ea5c3155c970488b830a3482407c89303ee222c407830681f703ec70b54c18932128c06d847081f703e407d94bea72b03949ca54bf8eca1d84387411f804a007c08f9474a97b03cca5754bb824652e607d80f90e1d52de0ae93d5016952d626394b381da0422a58c2c1049a0d2aa57c147021952b60a1822b065152ae36986cd0cf952a63b5840f0c9a52742ee54a78812525aa4ec76b293a529634a864ca947167437050898e621772237d08908dd1f6e2c991ca83f707ec3ed54a181ce128aa4fc40307c5407e272901ea3a71b148e9549d8ed6193aa4dc0f71c2d0e1e18f8386a9334cb43dd54978b960eda0fdc7e103f5525607e870ea927089c103549181e20432a47c76b0651523604280d5016d4cc68f1923f2661522ea4488a3103e237499854898dde1bd4a43c797290b482419654838e3a155c3bf52d5807a4b52a40c3f70b2603449aa547f895e140aa3ec87b0eb151ee3ad87b9116d07f610a81fc9ba337e46e885e11c1951e63d988690c4d51de348871d0ef951d69568502a6e31c7c9b854738e7e4bb496788a4a8e31c1c3868502848b0ff4122526590f6236a3eac24324ca1f54198546f8f36487c2cc546d8c061dd2a35c1f721e151a60f890a4a8cf052c0895465829e14ec03d81bea8c7027c0c6546185860d2aa2fc3bd08a95176286810728b7129c267545981ba0292a2bc1410249515606b80baa8a71ae433e54518bba073c902544f81aa0292a26c6af0f39512e0cd8f10a8931cbc1b482bb0f1a511e337834aa88b0ad4a21c10705b15106389877ea87f0d8c58a53ed894e4fb258ac71d162950f62868596a8771a2ca075439a872336428a8d12a87314442868cf6a86f03dc09154358d12500aa19c23f279950c661084751821) (q (ReplayFast.packedGroup 6 0x5812a67c68d0e46184cb0194cf28413a0e04f835d1d05022605180892a1d582e93284faa7374e6c3cb536d892a4db2b04c6051125581e15b83512039581615b8241065a207c40e87e910021c8c0ea8feb05ae0a4c1848388aa87184caa15603861e1cf43ac54078d62501aaf5c2372bd54ba634192e8abfb1a0cafe5305849e4c12001c0450005520609d9480a3b315748ec534f809a4d3a91dc7432475568e03b9490918b1c7446254a98e6e568a3ecc57d0fb1486e2be921a823f01c408f5489847252a2407c747101d4fb632d94889a231d249f6490380fe3442465c6a51205089e11388caac030ae480e52ef8d424bba9aec04926b917ae11685eaab53108cad45395828e4e52a5ac13129695276207949ca78f15dc43952b58e724ad22bac575278d525e206949688bb100c22e548f8472523a1dbc409076d56161169584aad3168cab4511f8d02447a461c6a9118553fe34a94fea87f1594a1f55ff845e0782947c73f251d4fbe2bf93ee91671cfc45948a58e7e22922fbc1472921001e01f800687fb0ff42fb4a2d880e28b28fec3fd23f911661ff845891130ff444447b780761eda91dd23b266d4ba697492eea9270afca4955fda7364bba948d291279957eeabe85f8abf31a4c63655f78e862f3a329c6530cb2521aafac0ad0d6215fc3ce88dd2526210413b866508ad57ce2078542abe31c142a75311889e4c429a8c23526a1148e35d85fc8a3f22ac404830085d70524175405f8a3e017c29155ef87ee034c3d155ed81c20292af5d34d0c9d0bae175956cabd31af4283429b89ba161caf4829b0a4157a626e8447078d4fee0ef93fb03c1579e39485d6abcb19b423655e381be1afaaf0c0d90a0d577e33a867b08e1577607086beabb71b0424e55d98e9a142292dc23724b5575e04a80930cf9575607382370db20ac22f4c0e5094511762f4845d07bd225644a820aa9270af401541c38386524aae9c0db0935574632495cf82b200aa9aec14126b9573613c95cb81b23c92462c561118957262098436ab8f1bfc3828770916314043a688b109fd57162dc85b70e121c0c27f828f87fe0f7a143c28f0cea0a1a377c6a504e5199e3778666ab871bfc3c9455b8d32156aad9d5b32b7f56fcad08ce6ab83236490393c0ab7f56ccadc47d98fb2486aadec2bb06ca475a3ecc7d911c24972addc62f0ee93d6e7a88eeb098e3d6aad8c57d2b6156e62b28563191956ce2ac95b2ab5f56bc0d255b7828207b2a66c681299956d606b9274ab67157cad555b190e6486cad7c7d711bd4d261549348ab5b1bec38382f2ab57157463b55a98046009c25a815d0a9d569e06e86beab4b3ae40bf8fb4ab471c4ca8e55a18ace1594636559f8d6617e2aced1e310e54c5698a88650a4d566e1d9957d073a119aaccc6950bad565e50e8622a92b03fca4a5595806a0fc498a55938802020aac8c74d2491563e1ff845f07b9563607080a0ab17036c05b55898b3e561e0a785428bd717ac10486b70c9d523e0a8948eab0b17c4105558388060f82ac0c1510ed6103c29f557f81ba0282abec39b07fa0eca1f5c3eb078d55ee11c8082aaf3205c3e455778c721a5436e557588020f72ab9c23324e155c6078954caadf003c00b8082aacf559c086556d81e60432ab5c07700f6150aab4c40b01ca126aab3d28101e555963a6874b07c1558e11c864caac31244747555f8d7217eaaaec2e52541556e17287b4aab30224045867c876f17441db5541844e5502aabc145286d116e22d84610cf90eb61f48395078e0eb4414883088cb1a54710446388c6119433e427984f209fc33e555581160282aa9c07700fe126a133c07d00fe17c4327425d84ba196413347b38f66205c18b555180fa02041db8027021d553e0148025076e01fc087554d82960432924c07b2491552e10981c103ad209e11c82310bad000e413931500060f1a92dc0e724b5384e01a83f32629378620283b285d70bac4a748a9915238bc0b18e3683c71cbc39681e29b3313846cc487990f222126e1ce0d0b12384a6bcc08d0f5135ce6b98dc31bc20b546bc55498186359aaa1c60b19d152b63028c989ba72e245c6860b17153726a568dd31b91035606a8085016954fe40a831c9b8b052c2a14d7b827e03bc0864d739b8a35ec1678d729b8b0b441698dc4a95b087c10c8dc09aab03240688d549aa352b46a881711af552b60b994ac8f830b9c3e054ad82ee350a9afc8a3103e0cca988c4dd19454a260a38112a4f3061c93bc7d1104133ce676860519e549ae0788110a49f2e2c3038b8e8f8316d42dd87c09c17382c68c86131a41382e303860b1a3537ee91f87fc9bd3007c0504db38b7e36ca66bc5b50b6e335c3038cd49b2f1c0c3848502995f386470787551bd1299634583ab249d29066fb84c71c1d28b62da85b9076d287643487b2941f10141db49f785fa361a4a7c149022524fe2da85b700da01ac325492f81c2128a473c7030dfa10349af482b8e061bf493548258afe32ba3e0c23103c51efe39185bf05ad1d9e6fd8e0b09c2365a1d4c68b0752105421f45f58b6a16dc03f807d0c95174e20686d90b9f039c250455b8e5a1e4a27dc6a10e6e1e5a1d8c403129d001e02080071dfd0be6944852085db1ecc40b927685d319a4337828c8537209c432405185a6043c775404f828a13dc004c4010a7d) (ReplayFast.packedGroup 6 0x236cbac937910f6170c1648758aeb3184c2d887370e2e237446d937910f65ab44565257856e090439b85b124ad5d5e34b8790aeab0cccba9d23f10ed5d461a89746ae9f2364ba6d2072c0d5d2e31486dcae931ac420992d8ae8f37cc92b57458d2a488ab9bc5652e6d5d0e25296f4ac3b586cb0e8548ae83231c8f1923f2a0d5cfe32f8330aa471ab4a914479a84611e4a89568b8b665a2a973c6a725cd29161ac82410d222912b9ec6912805430e8618796ae77184c68c42ed84420bb2b9cc77b2e6e1a0c622573786b61dfab9ac73b0a1e129c9a1887b09ce4e1c8235733990a184c644547786b251dab21c1df2c7e590ab98c0d7016d5cbe14c93ccae4b5c945a6572d8ac24792b95c8db10e55ca6345940eae4f1cb42eb5725970611dc5ae5723abda037c3704ec187563b02b90c6970f154d2e997934aae3f143c2be91caae3b15fc6605359acaa4d62b8dc2e10e1d5c6601d803905ed5c5e356841329155c56b54881cae2705548f6540f86120eac38b886710a2503c14b81cf0eaa0bbc08084d4ae231bdc196570f87b61d3c35c953aae1b0f6ca9d570b8d5e4e6aafdc6b32bf550063a79400ae1313ec4e79686ae0f18a4a115705a4c21a5cb81878d22d21cbc1d58b7eabf718a4afd9222ae0753ac1dd84050db55c067e491c9098e46a2b7fc1f725cd4036903900cadfb1abc3cb56fb918e478c27d48258afa2092570c6af15c15be6350868327355bde309911f09821d5ab79c81d2de55bd69f686f9115a4cf4b79c8db2a0d4fb633193ecade3029c13b4ae18d5a2b82b77cf430332424297dc6b725f55bb68b89169098e3ebab75c4030a015ba60ad81590f515a4eaeb9692adcf42d47e481711dad5b965c3941d17dd5b8e59d941d17415b86a8288cc8fab055c3ea56dfa2ee3d0c0d0900aadbb12dc0ae56db867e19f2806d6bf11553d2e7a5900d032a4252b6cc40507754c8e0e7872d264539560be8e54adaf593ca9d567fabe6103cb3f56d5880e0eea44bc8972b9159be34c85dcacab00f401d85dca6b35954b3748a7914e1b2a3afc71710a221ec3af875b0c061bc49ac9222ada7109405156d188265a32b3ac4a72ce94fae25393ea8b831d5c26085c0a9f70a5c1d594faad9f143c82396b709955b3640388d2ad97556405156c9aafa488ab63c47308795b1633b870ea4b30ae438e9258ad870fec98a52d3857a4b4ab60c71d094e59e2b5fc6630dea0cb292cc4a724b15af6296874d28fd0ebe2df83aead771ca46d056b98d7a11b2b5bc603074e488ab5ac3f326295ace3a585f8ad63104c45156af888e178a92cc74924b15ab63ab84bb223d5aae0e781ccad531cf415a9504ad4f1cc41f256a583ee226ab51c69f0c161ce42f256a1806a00bc220569f806200d4269569d8c161ce43ac56798b6659e2b4dc0771bd15a660798110ad2f107c2a6569588ee5722b49d49502b95a46265968f90aa2262b46c5b30d52228ab45c6a925b15a260aa8332a08f1c5c82356518e2e59424bec6bd12f95a1e1d5911ead0b05542a65683803e0432b40c6bd08cd411e39d9046acff01f4328567d9f3a037c71b54d5a23e5354363567b874e134ab3cc745115959de949888f04de1b240f493d88fbf1f7c00656758a1e133aa82c7172a0959ce20383b2acdf4224b3785d6ace3008c013815ca7d71cec9f5566f88120ecab2ec3ab2cb908161029042acdb078417a541d8e7a5072846d57d0bb1410e3a78aae84c7027c34982629f3f104c21f4e959f3e410c0b38e949f573eac754817121193f8634988a29fbf3b840d08f649e273c4c0d08fde9e2b3f840d08f14acd705f40bf908c916b111c45a56699e2e3f8c0d090b29de759a480481991de559a60cb81951e81599e7b28f8f03423b82722ce7d1c3e0684722566584920d222f9d22f0be60d2ab31cd330c0e34e2b30c6131a75534e34094d2acbf5564050565d8d02184c88f94d50d91037e06f80a4873b0e741dc565b8d4a1b22b2cc62b200f1d2c2fd4f3f9e7e42340ca9006acaf041c7d4565583b600aab29cda12c7e0eca425c39d07651216aac88be80c7018c42584849e3b1ca4315886f2afa176a6b0cf1d1ac205d40bc8e38aca31cec287875aab2f0fe4acb564f809a0f64015564d85120a1c35e927482470514091564baafa488c2019640a6074c0c33d854cac931c3419e854eac8f16d433e841f084a108cb2383b32a82177244ac5ef1129591e1448d89052117beaa085ef0bad49fe93f96459c2e142294dc72d0d3258fc88690a72535590e32785d6ac8354e432792228bd755042f5929aac7f3684040840903be175ab1ec68704c558ee91796398be60d326d0c5dd2a72077a6a7cd4f2c6a3682b1bceaf20aa58d604380a2ac6707dc180826f2c634a4c406562fa1c2096c75e54db8df6536aa6fc6bb0512537c2fd562d84924a0ab15c29d017a023c1a55629aa2e049409f82f2ac4f027c63a56258e6e1d0c5eb56238c06588614986e2ac3f1a2438d85c2a5a71c3415f92d30aa15876212802aac3712d42118548937326e43be56198d6a11b2b0bc61328fa13eaa65c6a10d0213ec30994caac2b1a2c2d881d5047e0d7496c87e524094ce60fb93392c27181c4495611918e197c734560f88060f72b06c77d255221cab02c7230c26580aad7c6af0afe02b4ad7879c91432284364550f86a2))))) (q (q (q (ReplayFast.packedGroup 6 0x89c6f6917b86a63d1618782b90e6e5bcc9f696a89bdb089c1258ded170637ce69084fa9bdb5e6c1b58227049609046f68df30ea609d411382b90e6e092c67f8cfd2d5a20726f6c2411bda37ce3508357247537b61208c890d26027c1ab8ea52e2e58d48f68cbc9a4323649038cfd86ae58024f6c4fb25da34821f5cb8307d62dfa42bc24302ae0cd21f5d75909f50c4667e881c84975e6c12586972826089c38b831116522fa415b8351020e0fac5f389ed2ece2aaa1f5c6070d1a4e22188c7372f361a5ca0982270e2e0ae418883eb24c20d3c6f6885693db1cb434b94130d6e42fc4f6863b096a591c123965290af1d4c13a871716ee129c28782412e8d0fae11387532f36092c34b941307d61d4c13a8b7717022dfc6f9850f0c0e53ac8c64311844e0ae4bcd824b0e2e0c44930834f10ae37b61878cfd103a581a67ec801288527b6396869728260aa435b90bf0dc24acc31d85e72c8e154412396712ca5215e930834f0d2e504c4f68b808bdf090491d4311af36089c39b875304960c441f5c3eb061e0ae42f78d191606581c331c1f7103a4da418045ef861e16c4b0383512e290fae34b82a90d6e42fc370840d0c9a558c995838e86235e6c11384af0572092c34b941317022dfc5a68607254621dc43a923f1166224c0f48a9705521adc37082870512179c11e94c50aa1092e113979b0d2e504c1258b29056e1cdc38b8753062209d45ed84a70a1e0fac2a98bb306a6041c9ab85b10cc637b45f3878710ad0fae34b941316525d5c97f834f24ae2f9a188c69728262ca415b87370ea60c44a7c8aaa84970fac35985b72f361a5ca09824b083e19f411e8cfd0e5a18a4afd85ef2d9217f267ec75304ea089c15c87372f361a5ca0997031be63d1440e96ad19f93d169c6822699fb31e467e83ab22fd37ce3a9827516ee2d345bf850f075645ea125c3eb0d665e6c34b9413044e1d4c12582af1be61cb431495fb29fe17bc9c34df38ea6092c1548ae105721cdc38b8df31e8a129c57c94f986a2521a7a2c75304ea0ae438b8f4519fa2c0c28782432ea13d1615c8f44a70f17f41ff849a9be72ddc5ae84a71be53d162d886f9267a581a6f9ca9716fe2d34121868d0b62104ca7c43eb87d61d3c11386b30b6e5e6c34b94130ea65e9cafd970304960ab4ae581e71be62d7465c830f2a1e07541bf90c89be737ccba793ee9be72a5c5bf8b4d015a0eac7a2424b8d661b7437086310c66092c24d4d11804a05721f5d79b0ea60c4634b941305521acc37090bf0c66092c34b90bf0c621acc15486e12f4e126a125c07701ca0ca41c7422797421cf44ce89990e2e092c62284fb0d42237446d932d111e21ec11384d71a22310c2d9860b2d3a5a8c452875706260c4417d88ad0952302c34286c90d8e11dcaf7882f07d5089e43d8ba10e7a5e6c38b875304ea30d4253850f2ca25ab48238df306120bec15986030c265b8c8818c410e5e0dac34c85d72eca0404113513f828a57ca688c4fb11b64d0c5d0873d117230d4bd387ff18362afc2bf80ad1816104c23b8842917315f468847ff8d76237444788410d421d3cbd38c1b0afe302c23b86850a3f104c363938708a1092ebcd8ba10e2e147c62187ff157e1a5ca098b3b056a092c61a84a70afa4fda3ffcba10d2e504c59d82b5061e1cf438b81f726720c04620880924c21ffc1a7944284971a5ca098b3b05521adc85f86e10c06092c8f695dd24d6302c04f875d820e38e2125cc1b27de237499688b303d20a24143824b2b15147e5d0979b0d2e504c59d82b5061e1cf438b87530d665ea413a8c35094e143c6f9913f1156147c45c81e90eba180c36e85fb06fe1bec98e57a9af525eaaafdc6970e5a57eabd5cba12f4e4fbc60d57a98e9e2e84bcd869728262cec15a830f0e7a1c5c46e88db26f24da418081e9155e180c3148c41052e302abd3c4af2f0e47b2bd2c6950c5242fabd1c56b25095e862b29788af3f5e5c5f7579d82ae48f6120923caf3756ccbca574186b65d04b9b5799af16237292cc56506b64962bcbc7172f2e0d6cb9b8737118e478c91f87970cbe1ab4198971317855e5e38b901d85720d6cb9b88c7247e4072bcac56b23254ace143822d25655e4e1af939aaf2308fca35574b8d2a5d2a25cc4b911595e2635092e8ad5b1c5cbc455098e2e184cb56511f8c26542488f578fa4d604441618346a82f0da4941866f282d5e363019602af1709047f0c4131fc15e26253850f1be622b2951c71725455e1e3a783db2a265e16a4d8508af0708b4106578183ee5a8abbfc60b0bc55df639b930eaef7487490484faaef316dc3238e18aeef3ebc9359054ad9f129cb67538983aa50849c482dcaeeb3ce45c157739e72302abb8c6ad02ae15fc905879c9bf70adc12081d5066637ec16e5621813e0eac346937910761fa414b844104c6180c2399620aedf07541ae8f92aedb0aa4986576b82ae487493b818a90af027c38b84cf10a6215c42a87e90fa623049028263031a073c14981ab0bae0e3c30183090eb95da63539250aecb143c253871710a221ecbb284d0aecf0adc39b94878d5e090ca435765ad6e411a9d7d21d0afa4ebabb1d5d702b95d860ab920b0f2d4d5e38b84a70a1e1ee49ab575f8c261a0435088dd0592223c54b975d85321b22164c6130d021cdc38b82c8aeb70a64a6542c991ba) (q (ReplayFast.packedGroup 6 0x27b4000836701120dbc0e886970d3207bc188831309f65dd468d431391b6200418986f7056a50745bf43138e2e5d1c1f54311ae0632220f7c66f0e5e0aec1a58895039e1cbc34c86970cfe1cf438b81ef11ba4de43f483112876027c68d8b03047e0a641304311acea32120e8c9ed00020d9c93081d106260c441f58001020e0c3c044836f0e2e07bc46d88012e290c4e0e8800101120dbc15a831117062dfcbaf84fa8623504c4f641f58b6e4d5a0e8c9ed00020d9c044836f263a5d5ca0992610df6154c0e889ed00020d9c930941301120dbc39e81f52dfa2a5c5688f39160507d64f6800106ce504cbab808906de1c5c46d88012e8e23749bc91e30aa6498438b8a9716fe2d341d58879052e2e0430186b30db65c142398ff283a31cf437a82b5152e2dfc5a6868b075621e45c086b310b22ddcbd38b5d27de104c87488dc800327b4570800103ea0ae439e87170cfe1a641ab8cfd0482207c99e937910761fa447084fb148e292c6448d1b013e158c90282630b620a5c30c83ab0752074437c8441087e12ac0698413082e1e7c422848683eb27b4a09800115c207d4930834f1e8a5dec5c141f585721c5c1f581f5061e0d4c18841f5ac0e0faa0f7c73d2b15000657089ed188a13ec46e88db26f220040f780010e2e0d3c1b59233167507be38b86991882302c309829680032b8462284fb11b621ec40089ed0e2e000459d830f056a5814b01810705b64c8c620400195c2311404484fb11ba27b43978c0b0d0a1e4c2a988db10f64d0c447932d10761a844ce89990e2e0dc445c8c350ffe310c305969d2d4651cc0f781f50d8e0c4c17d888708fe120c9ef87b1000212ac25487a095f35dcc6204ae193da1a5c0448371217e180ca098ae110e62be42be8b7722f630d257cd2ed15f2310c8bd8b8095f31cf43cb86ad2f565e9c8bd8b5c95c327b434b94130e2e236c46c887b240e580c67e8b3a93db022438b8ae115f20dbc4f68d291612511427d88dd11b64cb440084af2f0234942db874f2eb6347c58296a72e8e5312582c5b70dee1bd415996e50e624d5a4f6c73d160a236c9a189ed0e2e1594bc488b919fd27b639e871713da23643d293bc997723643d28be98aca0b2a57ccae115f231246f98d28960b4bbcb7e8b0495f32b8457c8be925de4ff44394af995c21cf438b8af913db27b43cb97a729f12fa638b8af991b21e942b2973895c302245f4836f0ad656e439e871715c247cc6468b09288a1abcb7e88dd26f22104996921919825c74056841308ae0ef457c8d1f19765e446924cbb8d661d3c31485f895f31c5cb0982971a4a180c359950095c31cf44638af923c61e5c90c8ae097d32fa4624856b0e7a511490c8cc12e3a1ab49284be981120dc4154808906e21adc39e87172b725b8c46391e30f2e1ab432f887325da48fc2b592a519762fa441282b9066a107cb424cbba432541c65d56e3ae5a1dfc1ad8c0aaa0f5e5cba58c40a54b56e439e87170596541c46391e3247e1e5c32f96e3254a2fa2b71d7972f555b2618796ad820e0d4c16c55078d120b2c97988c71886478c91f82b906b6541ab54d6dd0a914a960ab92a4aceb16f464497330d023c82a0ec8db0e2e16c4baf941d17052166287857d10b121e6b0988792545591e3a7970cac871c5cb7b563f81f2049a46bc8db11ae22aaafec35927a24cbe9978782a9b31accba554459a065114a6c55638cda153aa6cc8b91a05535645c94458afa4d0cb9554178c2653529fec57d19fd4b062b09788a57f1a84afe4be9981630d42b0868f0afa500a2f5c80105ad089e3599734811317ac1138be917de0d9cab19417165204440838bb301120d7494dc09f1c6d2fa639b85eb044e1c5c94d8b290aca0d84083877f119a231c42891e3257e2f6ca918bc32f4e4bb45f452bf8e2e59d294dd3d515561abc93ec691258148ce1879444a4631a0c3bd4ded846a49f26d0c0770561225615d94d88bd7089c9fe83670bd60d241a3867b246117ae11393fd06ce5aa4bc792332d5a4a6c34c872d2a7a3684b1f85eb0e0e1c3427d88db26862254b648dec912b55f4bc294f28bd7089c9fe83672d525e3c3a992332d5a17ac94d855b0aa61a64396953d1b4258fc2da8345257e08f433d839f2afa1c3ca6088952b3613ec46e88db2526590c43d93690e7a1c5c3a9830f056a580c181875f0c06045428585fd0a021d42b21ca972e5e2d7294dd6c9170517ae39683672a7a1a64b1f824925fa591c35d929b0bd6590c03c964cad5b089c91983672f1e5b8c113953d03ca5ab4ba78a97299e2c0aba7c73d2dfa5d7cb648b7eadc7089c1b392332dc55d1e083830f2e2b0d7416c5703969a533c64256e3844e4ec415992fd24d60facb64c10706ba3ea2b56cb8323f2346a919c3672a7a1a5c930923303ca093c8b090e12c5e095445f9128ad53089ca0b93fcabf70c3c15a8361288557be1ea83a4ab175bf427d8b04aac70b0c0ac8346aa1f1a449cd54f98d421ab465e54c5970e5e845c153fdab725e529f6c14d037d4ef62b291f295f31cf446688c72686478cb7e88b915f1423631486b30d2a54ec55781c321194e362a185049bdb22e45bb4621a44655f4310424b8b664ef2113c24b044e37b4bbd8beaa70f5d3c27d5357895e4ff292bc1072711463630986810e6e1c5cbac82c905662ca43978f209bdb) (ReplayFast.packedGroup 6 0x2aaca7c91f703f631daa7cc5b523ee53e434a82d704820d5c04f923b1d5e1a74b65550199ea584c57b54f983f633e2a62c1fb23ee0b5c1958aab19de1c543468c7703f647dc16b873d057209041ab809f2dea5c5cb1b84a5195a52760aa921483f70d640fd54998e32580aa17d42f24094ff638a9510a3ef4ff4a4c91f706ae0904b00923b267a1a8447093c719c547dea4c82d72eae154c98e87110d2e504c39e82b9065609041ab96f30ca6458491d887b06e2197434e88d72f1a47daa4cd3fd011236561ab8d94916f0c3c3ad88b728eb15dcace544582aa58da8fbcb4906ae47da9fec2d7106d4ef624785ad07224e3c371866d277948ce9198390866b0ae41208334a77b25e49d7c23929394d663018e208003000467142d7869e365416b44d9877a229223fc6b705150b5e16b847f069e07ec67384d90cc233e226cc2d708fe0d3c39e82b9290e07ec57b96f310f60aa4120960124764cf435386ad11c233d4656887329b2123c9c78cef0dc619b438a860312f25bd43ab84d919b907ee39e87130625075e0e081fb03ad47deb00881f107647dc04f8293087a11cc37042d7869e1cf415c948708fe0dac16b87150e322db454a824124761a843538b712f4a2dba16bc34f0e7a0ae4b7a84a508fe4d641b5834f05721cf4b79887b1002521c23f830f2c060b5c30181cf275e4b249c381d519d54ebe0e7869711ae5c9ca99535986d60d3c15c8653290e4d6454a841f0482580491d8549103e197435085530f1220ec5b88b492eda027cb635359a7fa2d62939c56916d547ee97f878b0d2e2e2a8bdc57323f53fce1ed850888ff11fc1a78ff2a11b15ac90b4ff3800236566ca93c691af1a5c85f466184824d6223fc34f0e2e235c330847e91af1cf418946618e2e0d3c39e82b906d6198446b97432401235e2b482b911ae4a140aa832f103a4cf440088e109f61cf415c917b2ee22d8a46bc56911ae4f040aa8cb78a96153437f92728cc30cac2b495a906d60d3c34b878b0df61bfc9008cb7250a4a9c339842502ba0094008801901ee51d4284852b0a5e0f7c9a686dd0cc21b8265bc5690d2e1e2c37f920111ae4f040aa854a91af207440088d70e7a0ae48bd977116b5235e40e9343117111fe23f8cb7069e3fcc46b4d95a77a236265bd08d069e11fc9de8753065632dc20f848f0d6a4e3cb0c86e308ce19bc36193af05120ddc2d6804f1b294ebe371840306e24ebc0dd81bd016a008cab7863307c14ebe919838ea11b0d3c23f93af277a0dfc1c182a9055a0abc3a98cb7083e123c35a96190b5a119caf080b5001210042a880230042052c37f870d0e0a0f84846966c996f236442d873d20da1e7435688b9196d507624785aaa77b481cb00447f88fe4ebe195836ca2f71c5c15c96c88cc318cc9b6447fa75e1c5c1a782b90cc20e0c9de87170e7a11fc8bd85eea77b1ad49de4661a75e1c5c1a7873d05725074330838f06120b94b7a96f31f7221eca81466185260aa4a1982b90cc247de12091f719f950ce20f848f23da5784b0c541d869e0ae4195837106ea1adc9de847ea7fb580490493ee88ff0ae423f8661aee231a223fccfd103e20ec40e82b908fe1984239976d0d2a5dc466346618d26027c2b1843d0882198445684bf2ed54ef6221841f091e47b49c797a70dc6119c0aa86950c060ef4197881f26f24cb44528c9b052e26728bdc6af22f54ebe1a7873d0572194c7f98c9f048248ecb8b86a7199e5e9c69c4ff38e7a0ae4350976086270ae4329877d06260ea2692cfaf1f22058c0bb8f850d7e390a555c73d0e2e0ae4ba08ff31a4a535455553598d4248ea9abd2a7264719b433986dc8313062441052a580f201dc1944ff3811234947f951f78f5e098a7f9d1f71fe548ce37195810b5947de8fb82a91be6235a8fbcdf311ae47dc19081251b2947de6f988d70722515c6cac2b90e7a1c5c6ca83572ee232dc9c78c830d2a11fc6854d958e7a1c5c25388b90afa046c42d8d951155235e15c873d0e2e34542be84a71172216c9a188d69a4b34947f9518d82da39fa8bdc6ad15d13fce1b8835722c13d161b8838c96132c243ac4d259be63d1415480df1a4a327a7a2c2b90e7a3d141c8830919fa0d5c40e917721224da40cb83029e8b5e747a286a70d5a326cbd38c689e8b5164692c09f06ae3aba5f7c6b30bf92f6e2d9949911252c26301936d0dc52c16318874f0d660f4c2fc4ae187220e2c568c2a906e12aae8bd8b7c949716c41d59690948f154c90c856318d127b614c9432933b34bcbd38cc691971d3c2814879900207ba3cfc1ef2d9a4f4a044c71700021e7c1a7808906ce0dac5d08b292c0e041c15b881d104220043e882dd03aa2f9c97f85531766027c37cc157031502260008bef01121e7c38b873710f22e8437c93af17b521e61a7836f15561abca87479f8f3e00049308be7176621e45f5869728263ce459448798f3e00048c684fa90b31c5cb67484586ba08fc14c826290330d6cb9b815723ed1e7e0008bef0e6e02243cf836f15561abc3ffc7970f4323643d2943e8f3f00045f7875317421be413a8bdb0a1e0d6c8b8479386b64e6a37cc00117420004bcf46f58d2a1cc49ac41d190f61c5c2d881d088ff158c67e824107d7588440f43a98ca64e6a189c8c70cbe2062188c60b03ee232a0f7c7172bf50746a8488ac8003))) (q (ReplayFast.packedGroup 6 0x4d2e9f78c02a5731d0c601527d8d421e6a823c2990ddd38ae226943c961f4f546184b0da5725a52585c72f0dfe423257dc561052e4dd43c14aefad5e1b1a571c99d037a141a23cd43f02ae4d2a188c72b0e6211e45fa872b08f21cc45718c4f057233b418887110e865d02571c4790e621cac9ea8b0f19da0c443d0c7a125ed1ffe3a1831288f31cc423c831117a21ffc57786af0e7a1c4493e47ff8e6211e45e881fb27aa30aa23cc31116164edc46391e3119a21ec46787e91c561cdc18887ff0e625a4c1b1879709f6197c3568b0d15c6123c23c8ad315f6098cb119046ad274edc46391e32adf1cdcb7e44798e221bfc23c53b7a87e0c42715d3d50e6e0c443ff87310e224edc3478561280615fc2be8e2b12f255bab21c68325c155be61b81fb17b9550e36a867ca52f1abc121835b252e51da961c04500864b9a588c031006a1352585cb1101111ffe1888b0b0d5e1cdc3ff523385264b0a625c5970b2a04e406887b296172c2c188873124664f543888c4b0aca452a919c311246623643d29476a4671cdc38887970cbe2062715cc1d03f62f12585c73116161cc4188871115a634d63478c958ac24bca588c577134f06c44d343118e621cac3978d3519de0c440448c9516221abc0d885770ab2531a64ac7310e561cbc69a8bf703f64f5462843118e621cac3978d352a861cc4395872f1a6a1c041b293d517ee29ac53485f316223254677809f2c6a38ac22194d5062138ae5888cc72c5602b42bf8e2a933b123cb0c95e1277a48ca188cd0b133a07dc20f823f0d5e4bdc18888dd1a664a4cb789618aa872fdc0fd8c50983f237446d937910f6307aa3ec4a70e820ae445553b7981a07ec5da52878e6e51f4bbe526d99d633dc3038cf099e7550c679510f99f233ec3098cee9eb7182c3028d3498ab01fc03e864b0ee9314e31c86e29887094c21f4c398e4e4a1a616c7e904c9307e39b96429587303c60f8ac31886269462b8c2d0ad256a497f8c4b0772443a60fcc2d0ac6303a5d2c1b1298d2b0e0d88ac2967f5df4240849e9587303c59f9739185a2b0c28a8c550a1a30e43a689a518ae1c9c2aa8b3f11be1eac2cc91f70902307c62991ed0d2e1ad470a9692958730b42aa8b3f0b2e2b0c4354b3f934a315c2bb8c430afa15fc61c96f5183d2b0e8f19738934f155c38e85150e6e4eda4d2c4e7181d15b6046926c89cf15b42738c2d2d4e233c46391e32e6e307c1e7921923da5c0c20f84af119a21ec40093790e3a26944d397391eb65af42818c550df61c1c39a8ba525ee07bc27d8ac3167e314c2479619055216b405886e305ae06ec2fb808304660bd27add6710766107c61689a5134e03dc6bd815d011a58646298f5b03325b3427d81bd18aa497c3ba8603052e312c0dd86412add5ce64398ba4ae6f12bc616857f2a461cd439b8c550a5a5af49ff84ff0c1a55f446444e7985a5a9c46391e31872139c3fa8c1e89cf30e42b68c2d2d4e231c8f184e70afa1d049878c53091e470a273c56d187230b4b5388c723c626944d3847309ce142c2878c552a56314c9c2c6a126df15f43a0879489cf11cc20f8c2d1872129cb5388c723c623349a1857d0e821e54273869d26dd476e233913188020f822b6cc2d2d4e23443d588cd10a2158438e8c432e6e30e4253856d0ae244c428684cb183e12041d58c5318961ad49c2869518aa1cec8ed5737988630b4b5388d10f5615843bc81b118864e0c8fb8c1ea87b15c4a1e573386c65832b97c08d02b95cb63fd822104461d629a0c6950c7255dc7f68ff90db64d043b752e38afe4b8aabdc40d2af551467b08195204d4e161d383ab0786312a21ec83b0fd2110421e83a70cca51422b6c4750ada4e12b8ec56f0e824c3ab8bc7a505955c5639b8794ae1b0ad439288aaae0b4aa4b5357038a5a3154616859d0a5614bc2858c0f0ad21cdc38b89a5134e315cb5388cd118e21ec8f187570c061b9427d8c52adef1a5c60a56f5895e4802b79c84108ad5b962a2870eadc70494090874d29715b3e393878aad9b428c85884c71f215b260a3810aa49b027c349924cad8f028cb1a824f06955ade1ae938a85370fb414d45eb8bd6233246ac24911a9084e96495410bf5075e10981d6ad6316d4bbc43af87ea0ebab35c1712cd558662479618823f01a408f543b8e4250ea973c73f25cd5a9e38e972c852f1c8414b54218d1a5082a09c69728253c8638a8f20a7171a34a1081d527155a8e99793c09c8f391c8598f8f02fe39f2331c2b90cc63fca1e9c74f0d66508c36e86db0bf20abc1e9849aad3b102c24d56918d7213f2b3ac5630aca2d5ab36c5650ac6320aa83c07f2a0d59560e4820eac0b08bc1c8560386d620daa71c72f29c52166428887b10b157ee34c9654ab931a44afe550987565422adcc6290bb156762608fbeab17055cb009277a4ee4762a99c7af240925e6257841f2432544c2ce8978aa2348fcb00550f87760e9244bc413112d542623a95c8aa0f01dc24e5503ac6a027c75b54f98d32504a8edc515119a234443d87ab04d6476c2ca539183d20c1a7f9c2b9272136563a78ff283f736540fd54c58d421b1aa04c6ad1fc148ae23d8c9ea3ef15cc9154df38d6a50223efc0330fbe552a21dc6c72d6e10ea0fdcdf303f52c261ad92be95571a3cb5842d786120c7c1908b0883f753148fb82d70656) (q (ReplayFast.packedGroup 6 0x2ad40d886af298d3f6639b977d24ca4ff273ac5591ce93c2e1de95f49ceb04dc28a887315b3444c46f4987826e1cdc188872f0df6261c43981fb11b6236446f887b0f4a1eac73a851529aa2b6413593fd18b630fc301860715861acc55794230bf207a461283bd2bea2b2415485590b2a45ec23996f70dbd39d609b898710e623643d281fb06221cbc73a8c32930f0c4469b88d90f4a261c73ac55f0595261e4c3872f17b1261e69b88df0f5623643d288db06222b644c34c4b8d661aec58d4987826e0c4443d873704d6186c30c87110a2a1d6c428872f058e15645888987189534de40d81368c131cbc5d54137826e182490681370aee182409b83110abe0b2c46391e30e5621cc5d4872b0c1204dc2af83110596231c8f1887328324f545594c438aee506256cc68925c1287ea77950893b31434a2d499d84ae44723ddc561287e2b64467454f86b20c4a1cecb0725ee2fb209bc1370f761cac672831119160eac30485610e621cbc37f856b06c6027c75491632c6a0e742a747bb8e5604dc67283110c121a2438883650f762764623413786221824344872b0e2204dc4ce834f06ca30c454482410f06231c91f933717ad267639583110c121a243888a8906c6589c3c188c7247e51143958a1b143e48742f98c30826f0c44304872b026e233c54482ca8f770d3c2b28782826f1eec4ce83110c121a2441d856107564de4a1d8af5026e1c4456c4b0b9076104c621940895eb19946214ad986c658824cecaf506221824344872b0e222674609835b0f062766463923f2439267639589d713b204dc380836527aa2b645dd86af0e861e742f992f90afe319c35a848f083e13f44ce81bd01692bd6304872b151315942b38c748f7723643d283110c1229641b186088f370eac345855515e91826188872b0e5e32843458cfb07561eec58e86af0f3604dc2d887311a6e345c30485810aaa2a2457a8cd095131cbc9c1460999421a2c58e85b10c1221dc8f1974916163342304cca10d162c743578cfb0b620a5c301860919a2104ca03857f114607a446e90431fb234ea304ccfb194250ec14b821f1a560eac5448a850d82110c20f91ed091e58641e789792c6a141c06b83bb1a76027c73a80bf0c123afc0d693549a6f1cac397831119421a2c67d83ab0f762c74357879b026e16c438886ff0e8215f43cc88dd11b64de44518851052e1044209860319a234dc695848f2c321544af086e29a6f15542654c99a866141c03c8b0f8c9a1b8a586c7410afa4942265c4a709952c2ea0c92ed0afa15dc69d8d1712f234aa539c8dd28311eee395872f27aa31743cd8cfb026e0c443888ca114e633443dd857d1a2e48642a983eb86ae0fac90e47bb8e561cbc9ea8c5d0f7634ec39f97688997143426547bb8e561cbc1888cfb0f3632845398cd127aa317409b85b10e221bec3dd9379052e180ca118b0b1806345ca3e88088f771cac397831119f61e6c6508a7319a24f5462e85b10e22300cbd387430572345c25387ba9617508c5578c031a2e07a49e44a738d1616c45394b098d5a104c451881f11ba506c1964af588ea225a539c6ad0826228c46e934a8f371cbc395824118ba08fc9ea8b1c8de71bfc37d964509fd185e1ad96a28c2b0ae47859336826f1cac09b8cf70d421854b12872b18620c443978cfb0d12286c50f87110dfe1e5c9cd88d9069e1e94165855323aa05540bd8b0f242e2bd4ad78caa8c2b1cac09b8cf70e5e33ec3888b0917ad120e1ad815727361bcc8dd4137a6121e6c395872f026e16042b784831a264e0c6664483961a04dc395872f0b02155c9848b0b18ce1264240856b238104de984872b0e5e1bfc09b908d197d04de9848b0d0e561c449db8d37026e319c2b086a125d22f2209bd3b71a6e1a8426b8311161a1a2439587110dfe485c4bc85530596233c46688c726f220ec42891e30f2e4bcc3788c9914e629c41d582970996134c30b8615026e4c54241809d088134de9848311161a1a243958711199a32744bc856125e634da9dbc79b0e564edc2be8d12a76f2c343958711276e1584b11978917c5588e2be879aa76f1e6c395857d19014c262bf879a961b1e6c395872f1a7a15dc6958b0d0afe3342586c72b0e5e32841888b0d11ba4de414b93b726112c3658693098afa345a5f4c09f1d8d2c364bc92ed1a751e6e3958b0d0e5e2fa469593090d420c4465084810aaa588c668879b11ba237c9bc87ab052e16549db850d1a2d2fa61888be926121a849bf543daf4e348a586d3090d420c44340872b0e2250f4b498b0d06c654743a18bba961b1a042b083ab161a5a9ab49c72b0e5e5a4c2b18ca0ad274c24a1e83110e561cbc65096238d421a041d59695106a478c95cd2b90f2950f635083110e621cac39786ff0df650f446e88d926f21e94b1192170aa60b2c65083ab052e180c3028d3b0d7217e41fe91aaac470c44395872f17d23342a1ec72b0f2a1d0c3a08bc90e5650f44bc8be2a87b4c943958bfaa6131caca1e9309199950f6b4988c723c6588a984d43d2d261cac46391e3264a34dc4bc9308ad271cac3978d3d17d20c42b11c72b27de2ffaa1ec3110e561cbc69e86891a4e4b8446391e32c463334356943d0f29588e3958d270e5e34f4188868925c2231c8f19325030a5e9c984d3091a2550f63a18bfea76f180c30294231a75) (ReplayFast.packedGroup 6 0x15fc39b8acb19765bf2082c137036a0c4434482050dfe15fc2be87370e561c442a485530596231c8f196fd020a2b3c5658ca325e62b52082c1370e6e06d418882050dfe15242a982cb118e478cb7e88cd10a2233c41d93790a3615dc2a886890afe15f439587110756289c14b943b2546186430d8033020a089c1f584370cba1e5a1f5d355017e027406386bf0a0e38b2113c8ff11ee328c48541058a32041426a41b58a3604dc18881b52e121cbc18881370a3608142bf81b5044e0fac398841f09b215f439586ff18b636542158b1a8e635c2466744d98e5e0fac398869b0e561bfc4fd8ca30d7a04dc113855106221cbc38886fd0df6575c0ae80f70a06142428583bd0f262ff21f5c9fb044e06d409b851b040a15dc044857f06221cac39787110dfe136435b8a470a92154c1f58ca3091e119c1de848f05521b8c301829710ee2ff443a8d3687d7309412083ea948f107c51244d9840a15fc3978a47026e2ba439b84d9267a2384b7e44d9840a15fc3978a47044e4874612442b8dfe15440aa85490aa627ec0da851b026e0c4495184d910ee1bdc91f842a948f27ec09b851b040a15dc04487310e561bfc20f921519460f3c2478c992c3127ee1138205026e15f439782d7987e07ec5f24227840a146c18881b507561a2c37f81370aee02242bf857d0e6e1cc4395872f0e221bec571836527aa4bacb848d95044e332c83689fb13fa2ba43598a470be65bf40ac88db0de65b5c43d940f07fa54f48a3837905ad06d610286ff0afe15f4395872f18d2320c65181b51935365668a8ccf194634e262bc73718ad2b8e57192ec955720ec9bc86890b620eac5558af528752ff65fe8ac29a6f181c4524ca3a846544c4bc913f1b2906d609b83110c0e1cdc38886ff0df606d2462c50f07565a9c99d88c498af582c9fe47938e6e1e4a578c1e92465136618881370c0e146c38886ff0df64a8c53288770a1621d426c84fe944f5a1c4d2d3752d4d146e10285770a351e4e30392531149146e09b87930a36081439b83110dfe15f42bf89a515d6328cb7e8d37242d269610281370f26146c39b83110afe269456e8c5f2dfa23643d285670595269609b879306221a2428d87370e221bfc90b92152f0e154c16588c723c65bf49798af08f27081409b83110e5e288c5138ce717b207ec61983650be605642be857f19ba32b44bc8c570de5146e09b872f0f264f5428d4793826e0c44344871127aa2f4c3c98c07134a159c9794bd3985207ec5e749a5a7aa081409b89a50f262f4c60b89790afa309a5e9c57f04091e4e09b83110d121cdc38881fb17a62efc356879297a704dc18886890e6e1c4437f9217242a154c0aa82cb06b6231c9cd923f2e7d26965e981fb134934de46c85532e2d06d6a3992ed077a236c27f887b0369315e67a83bd0c0e51ca60fc6b508cd2ff60fd8bfc95c7273c9514a25984a07ec5e546098a2a022220dcc5b03f6300220cc1fb1779089e90a841f15c65862102c2051fc2289409b841b06221cbc3888227083234dc9ea8c1e8833316cbbe86132eb24a1c46e88db0dee4de442894fb1829089e7f08a251e3e089c4398608844f106c188872f1fc2289460a83ab0d1604dc20c8089040a16c437d88dd11b64de4951943b18ae2c2c1138c2512f230fa78fc13708360d949ea8fe10e5e1c0478f910f15b62ef4a6a908c9e3f3f8409b873706221cbc78f879511ba4cb48898adb177a584c64d51138e02443eb639306a11b320cbd3962b262631a260fcfe1026e106c188872f183e0d9435788db10f623744209379040a3f8409b84190836022439b83110e5e1c4437d910f2d0e4234b948ccf2ca21d6c20980ad1a2a142c22b83bd15b1443e357888f193e1a04309975ca11b23749bc88db2d0e4a8c69c89790d725cd468a4c1f91ba4de458d968715b5081620d8563062204dc20d85c11fc228943978c9f040a30522e0cc1f2ef908162a98fe1026e106c39b83110b621cbc388868d177a277c4ee887329aa237446d8c8326f221ec95392850b82104495b86030c0e47ac64d820515b53f8609b83110d12106c39b87110aca500a57ecafd27aa30ea785c3d508cd17e635990430bf207a47854e758d5a1abc55c4ad98dfe1bec27f4a259a6e269e46c92072439261e053851d883e586220dc51d06221a2420d8711130e0d8cb068b9c930f04dc28e83110e6e0d648fa8a588a3b1cbc09b841b0a3730cc214c1fb17b1106e20d872f0832339c09b87370e5e4f5457b879911ba223c35783110e621cac346842919f2443cbae44298e5e4f5457b823f062216c409b87370d1a47ac3cc88dd0d5e10a46568fe118ed10a639783650e02123c63b96c7238610a476c441ba7aa04dc18886890e22106cb998aa688371abc1b194a8883310642af8419134e1cbcad54419930e4f5409b89a71cea1cdc3978af70832055420d847d836256ba20dc72f026e269c73a8af728322374996831117b25404656841b0a225e9c66e441b95b2506220cc137130e269c73a872f15ee506446e932d06222f64a8083650e6e16c438086fb069652c433a824f0d1a47ac0d8953b077a2f6457b941911be1eac5108a23144a1cdc2cb85990a36144428e8cdd2e1e5b5c65680eb08fa57d420c841b03d651a273ac1370e6e0c443889434934f04dc4d381370ab239d44c3872f27aa)))) (q (q (ReplayFast.packedGroup 6 0x7c60f88c9c8baf041c7e541f183e2027c3c941f183e231642eb858114fa29ecb1a96d30be615341b3856a8f271cac76c418986ae027c0c4920e83e307c4395c5770bad07c64d381f08d534c84b1882768baf175c00646638d5e02a232bc6912f25175e2eb85691a7a327434793cb0aa6195c62c835b0f06231c91f960117fd195e2eb8bff0ad234f467b8c9d0aa61d0c1b1943f013e233c46388d10fd2478c3e886570202041c5ca810506ca4f549138b19039e08fc9024657831606340c987988c4b055c85045d78c4a34f42eb930b19ed18962eb961b25fe33dc1dc8d31107e32722fec09f1d55175e2be857f1a264864666451982e23a92256c0b50a0e4f6a220c1911e9910dea2b838e83e321cc5ff400d83e2349c21b8d2b001a504c5c2400d801a311c1ab8241086e34ac0f88d270d2e322cb03881f267a1fa4470920525da073c0ea8d231a3a18a4b9341f18d420034623824106ae07c221cc3ff07c110de348800d188e09041ad8bed0a3226e21f7c7450d510e76b62855087331d1c3314331918e1e02186d33d11a61e02183c24306610a5622086570871097e2db85b50c9907c691d8bec83d75a9c9ba943a81534ccc05486ed290902a63cb86e72665017e341877c801b017c1ce92fd160e08fc5f686af001a348c0fb80a905760d2c33a867b086e2374bc89293265a32fc13b92e7014e0ef423840a980be0e7497e8b0717da003469181f70b661d0c357823f14a6293c5c282b503d61c4421b88dd11b65e44949932d26d222b413b826f11264b9c183830126420e64054829507de04bc93341eb80be0e745f68b85056a4bf4583800d1a4607dca58820f0e861abc11f81f126d20c1c21b88dd252609dc44d819b1a4e07ac81d41f180be0e7497e8b070d5e236c21b41eba63a0d7c695400d80be0e7497e8b070d5e10dc46c87a5001a2e1402f94491a5650fc67240ab84660782006c05f073a4bf458386af086e2374949937911b6003468e85b117da1d0c15a8723284222b430180ab03d61d3c3958d0083d7017c1ce92fd160e2abc2fd8d270d7227b465f40ab801a3474391868d00be0e7497e8b070d5e10dc46e937903aa171ca1083f517da0ad446d93692526177c3a194b114a6293c0f482070f26226c1838301042202a4312812f143900362de85df00be0e745f6874325fa2c1c357823f296229545288a53149e10dc46e88db2526223c9a1825f170a041415d94010696340433a824f0afa046c1868d270d0e0a6444d89ed0d961b2413981e903e207ac65f83f90c06188c05585fd07ae21a41de802b09de03ac256800c861b0e7402f82bb069619d43378a5114aa0414a008d0125fa18a42eb81c30bfa0ef439584ee84bf017c1ce92fd160e1abc21b88dd061a097c14994d884bf1a5431492930fd2017c1ce92fd160e08fc13781e9155e1bec98e85d71a56073c348835f04bd0c3602f839d17da0ad497e8b070d5e10dc46d936911ba223c94985bd0bbe1d0c11f94b114a6293c69386870532226c4f6827303d632fc05486b92c8e340408d8303061a1b2cacb86c88f27017c1ce8bed0e864bf458386af047e07a4861443780be2fb49f7925d197e15f48f68d00873b0d945c283671a56484446391e3086e0dbc1ce443786ca2e141b38d2b2422231c8f1839d00be295452882492c71017e02f809f1915017e0ac805f067610dc0e7836f03861e6c583823f17da055464596351a9e1a4c9028e8b0f261f940fb8e9d2e92348c17e8cbf1c965e9c42e479b80be0dbc583823f17da1d0c21b81cf06c60d746958b851916504c349809f1a4e0a6413087e523c61fbc3cc93ef113615f465f81f7287a34023c9d2dd06f639c472581971d5510de02f833b02b210dc5c2810529ad10de02f833b058e3394083835d02aa5dda02fcbed02b2294c527879b09ae1e4c69588f70d220d8c6459635086e20642b3809f06ca1834090949b170a38e4094814102863ad438f8619020e39cc74f805f1d724afc46781af061621942bf883b2902384c220479386ce10dea9e879b17da29546459635013e3a941ae8b8527aa10dc5838d23041e1e4a47bc1551a560d8c64596350ace027c75283651d722e140cb92cb0c3120666459635013e39323cdcbed1a0221742be811b201d1e4e0fb8e8c8e630cec7dc46a98d524af2397c09f03aa3a1a395c4a719c9197e3928ab08c37044493594608c33159c34793468a37478c8f343a98ca60ea4b08877c8a331c7467244d9820a00ec01c82f4886f041415d971926510bae08282f105d60bda215c5b10f3510461a1922e87d7123c2d243118ace4792113c6b32a75081634582970aaa287a0dac9a5052d04de11f87ba820b089c0828137036a0c4434486ff0a361cdc38883eb040a485c2a982cb25e6231c8f187970cbe20649ea8c0e87d70fac102c227020a04dc0da82050a3615fc39b83110e22159416588c723c61e5c32f881927aa30121f5c227020a04dc0da82050dfe146c2be873706221cac3978711194659b416588c723c61e5c32f881927aa3022113c137036a0c44344851b0e6e1584b5388cf118e20ec8f187970cba4c5a082c137036a0c44344851b040a15fc39b81050cda1044339841f044e0eac2b096a7144e233c46393791076478c14b84372dfa180c23986db15c9089e082841f026e06d418882050a36) (q (ReplayFast.packedGroup 6 0x373a6d3c1391bcd368606895489b3338346cc8dfc95972b2c70c4d019a0200326cec681282d316662c8a328bab16d42db86d90ba9365625384d29b2308b41454d8d995e07c46bcce191596381a6b7c7030e121c2c37e839c993b32746fb47678ece35bc26e84df1b1935be6fc84e51b21353e0a094369a7b039469bc14f037d34c606e81be9a5701fc08644f7880213da693c7030e12348e024804d0a0934762058dc49a27311c3c64d018b6a16dc70547e38cd6340218dd683014107e609782fd03f20c6c3f188149a031bf43c54cbd808e32f221cc5b70b7210e267fc09f18f133de06b81be876b08a413d83b499cb16d42dd80aa999b09f42834cc9810a22fa0fcc21705fa07e2148c291197e0a32662c22d14a52a0e38185b50b6e1bf4541876e997f16dc2dd8229041527de4fb8dac997b00e42dd85b9011a03c40154cbb86765cba659c22d041527de4fb8da8993b16d42dc83b8993336d46d485e11b79316662c8e18991737d42df8dc698b337542f08dfe988f0b944a74c3f9c3237dc2df8dca95f71c8457d4afd95fa37725cac2390e0616d42db86fd225a4d845ca4c0fa8425d4cb034b85970a2ffe0b881611add2fb611c8a5297cb08dc12f4b958ce219ac3704afb8d122bea520ca411b092e166ce8d70963320bc1e344f78b6e16e427b83e0962737042df8dcc960f36cc6d34afd9aee131c6eb4ae99b96377c12b8d5c95cb16d42db8ae380f601e43254acb8d8a377a558c5b50b7657fa541c771081e175253ec0f71af129eeab58a5588161282529c40d04bd294633786750db9293e527903702de39fa527c16502f2399a513ca271f2205e47214a2782ea289a526c40b26da150a524d325259e4b9a523c0890019289e0bf8e7e943f42d48e48593238128763e8818693f7041c0ea8f9893eb44bc87382571d9927ce33495e4937335746c281711b7d25e601c803700763e64744817120e923fe1ae89548b2316442c791be912b190c322808290f33d5c22791ae8f53470c8db84491ec11d76034806d0a751cae766906102ce3f0a379c6ad2e2912ae3a5862b0bfd12a635a841f0dbe572c23543cf8c5e5aca104c36100bd050e01d9572800312a40008143041215f468a4209937207be1b38836828712bc0a181ef23da05640ad8577149229346948ce30f52022439587270e9a1bcc38741ef828615dc2bf8cbc828712bc2bf81ef0956333c3ae857f0956333c8f6833b150612bc0f7815b12f2107c67c8c9f2c6a027c10483cf020a2254af781432ba207c40ed8d330c8e598c1d58ec4879f33e49358b97263e041c71b4209993e027c8f6963506820cec0ac89791a720f3c90c841f2afa0ecc01488790b3a167c233846f0d7a2c6c28380790412045c70b81f71cd6065c7244879aafa327c04f94f315b214043a68d7b25ba07c408b82f3172e4c7c1878e9c8ebb47b40ad8159083e2a0c43c953d00560f543ae86750492577c23380db095921e68f6833f0ebb327cb1a809f276a33e4935875d172d12ae25792010ad232a46329285254e158c33687910676540a0f7ca81240227ca000c4a9095607bc000479f8092013428441ef8afe045c0f789f5254e154c4fd814303e223fc3cf897910f11e7e639879f16a521e69fa868f23ca4bcc4668cf110f22e3a379c90b009a1bca47fcca918ca23fc5b14143895e15440ad81590e9a5af42968049024254540388143077a1ea43b9870f0c060b0437994732c9e33224fdc4af0aa2056c0ac92a70aa60aec0fa89fb0e9a5af4a618049024201c43d449fba79627ec8a58c9693f71a3c8f292f3118e478c97b93d5162527d60f781170afe107c6548c650e3a159434788ff16c60aec0fa92f3199123fe38e88fe83df045c08287110afe1de40f78b7116a659d45b1868f12f24bcc5c741ef8e2215fc0f78ca918e625e4347856725e633c20f7c57f0aca07bc632897913ea1e7c0f849f5992e1c443949115192107be1b082b50e221bec2bf8619119e23349bc932d100207bca21872b061214b43949515077a51b414b88a5198a25e469649ed856a0c3ca8246f3858248b448540018aee15fc5248a4d197a47b490c815902b6154c3d4800117060d8467181110112041c395874d2f4e222c37994c306820cf47d446f3822e0ad41b0871f149a292438086f30e520ef41ea8d1b00561a241269347119e2334996880125ce0b740f496aa800312bc08283e50e9a00024dcc57d0aee33fa255c57d095212ac0ac8c7f0d1e045c42e89b90e8631fc57e86af06c61a3c66c871d273526e666c856502aa04445bc9347020e0d8446887d1030e065c7b5833b1ed9269e2be857f196512ae4d3810506ca0aecb8c834b0be619d433d8047009a11c425549a78afa31fc66c8b790ac218641b0810711a21f4404f818d0326062a4d2c07d1b41242e383927e91ff0d8430c82b5119a20040f794430e560c243a694f491ef0eac9b844ab946e15e44fa44a991ee242c62d88ff0aa615f42bf8c3b184225e45618c110d1e30bc0e9c71d25e5026e083861911a21f440c5809b013a061c4668851119e4de438e868f07562beca1d937109aa087c1fd81d3095212ac09d90a491ff23fc90c89a49217242c4d2c57d1875242e47b8569243223fe2bf8c2091ef15dc6224001822e00040f8481989ba1384813479b809a564a3c9c1212719) (ReplayFast.packedGroup 6 0x362c46391e3119a21ec9b482fb0ca20c4c389803b007a11a42ed85d90df61bfc38086690cde1a5418282ed1b1623443e888cd10f6194418987130e6e0d7c25c875b061e25644af836f069a15840aa942a897319441af807300e20a7c1948d8b119e20ec46682fb06261c4c39b803d0a1e0b644b9896b12ee257ca118561110e258a16cc801061e0ad4a8282d9098e3792182c73712ce284c4968a170bf60c3c15a977d03d21d6c182850b022a137c2818a0088d30a7c6c588cd10f6194418987130e6e180c3ab84690a1e259ca4c892c88d3362c466887b0ca20c4c38987370c061d5c2858759119e223c17d869100e2004c234830f12b225cc4b5824906de18a43a789770d42537cac284b288d3362c189829f118e478c17d89430c520bb627d8948853f362c466887b119e223c328869106261c4c39b803b007a01cc03a82c7020a4f5425c90890bb61a54301864f0eb21d5c184850b09b21c1c386829f132626ac4c6850f0d421b1c4cb847708d2263a14fc13d005a07ec4b388e312ee145c35086c9053e0bb225cc97103f6268217dc6510d220c4c3898737007200ec2d992ed11ba236c46c932d10f61e94908877b0efa0d3c1ac89ed13ae22cc3ac875706120bbc48c892d05f612e26c5c6510626352e3898d458d224aaa4f6c93d27aa26824ebc5b3007600f4301860b0bb2176c34a810512ee285c4a4835f13d90c4e3288a1b0e3a00ec01e8d4512fe1d0c18989ad27aa0dbc4a68d4b0e021c346c585510cda17744eb8f3914c5362e01c833d2cad352e4bf865114361c743a18d45062626b49ea894d06de0924348877d11a21f441a681550aca041c0c5809f13ad3516328835f06b225349ea89ac8ca319446a24d3f8e8618524cec92d06d2264a328c823133a272c4eb8d3f1b16249438a87370d1a208c01c8037007601cc03a941305de352c32883090d42184ca6988a104aa095c7564d4ba8264f546a54d8b9a7e275c01c803b2ede041c6c989669a7f0d9c1b589d71a7e247c0fd89189a7f0d9c4eb8039007634fc4fd89929a7f07ec4af499d807200ec6a28d991a7e0eac6c58d9f27aa0dac4d682ef06ae00dc01d803d21a2455c75383791339367e79c894c9b1736646c58d9f1e7224626cfc3ab104600dc01e807300ea504c1b586511b3e25da6c5cd990756208c01b803d00e601d40fd8d8b27aa504c1b589ab0ca2367e35086131b41362e6cc81fb0756208c0388037007a01cc03a83291b3e247c1b78367251a1c0498e86511292362c3508da1acba3b1412c91669b3f00ec01e830f1b3d34fe6a28d99104601c40398a6312e234fc9ea8329127a0c3c01c8037013e041c71a4d9f83aa432a6ccca1b12ce07ec4c993d5125a364e0fd8993104628341b393b1299e1c0498e8a169b1f131c8d34d4594462a1c6a293d5191601cc038832912aa00e40838fa69b1724f430989489b0f010480b4d7d9db646b421891c488d301c400883db08d135de8bd921f0de51efe3df91fe9adb15cc3794d698d2a17726b3c36b1335358e2d893669abf1a0c3c04d59833e066c7f24d559e3206747764d53a05e512c7ee4d4d9c6e3e240b08f7a9a9726ac0fd89769a8b26140fd89b29a7f33240fd8cd79342208c4d94cc992e2208c4c24c8b930a25541878a8697b716c496c87e51fd529963908a6496270f7c2844b07813e0d74083967c95fb0adc39285610d1e0d54997832e93ef1a0c97948238e5a57ea260c8232c0d0f262be857f13d10eb6a3381052ad902763a38bda80b70f24a2c805a810b32741d38a4080b73574065805b191613046cb843913ee37646c580cb1bba13840428dab017e29f406580c11ac602fc64e83a71aee2bf40b3809d1b3e0eb4221927493ef13046458d97087235740608085017e32741d385b50b6e17544fb8cbf070a361c6af8db71b7a32646da84e11b62341413e8b070a0e1f045c249f78982322c04289f7197e1c0c2ea86fd0ee6365c21c8ab1195e16d42db8bf517f62f8c5898d9893ef32fc4fb8cc91b360bf46ea4cc986fa378a260c4c11ab9322e02d80bf1a6e0f260428dbe80b7357406580c1019a021464e85b700b60f2426085a3087216746c38d5f1b5636d46dc8dbb0baa0ed42728435193231f2260c0cd1c0d0f2670387030e12168c6af805d9916142202dc7030e12140c6ae80cb0182021464e8cc919ae017402d8d870b421d9c2608d9280bb32742db8db71ad237742d085d5076a1d9c7048dd1086a31f202dc58101960304042805b00ba32742da85b71a7e357c6d58db50baa0ed41ca84e119320f2463e8d05105e0eac43085209a7f32742d087670982384266bccc91aba030406686710cee363c6b38e0308ce335a260c435098231aa66bc0bf033a49d46d14cc99aba03040668c9d0b6e16e421c95831b1e359c7008e051c06137c0ce8da3197a35f42638cd694fb051c0df40858192021453e8d45032e355a53ec0c9010a36846aa85d51ab2030c69f83b51a9a322c6a985e11a96011c53e8cc89a9732742da85b7007629742df8d4a999303240428d470326355a042ccc9018602146b64c8b88be371a589cc9d074e322c2f08b12810b0214ac64dc78b6e16e414745d5881a17526e0c395078d36860678dde999b03646664cc981a2033c6d08cc91bb5335e38186fd19ae1db466d4db38e464e226d4c0450086))) (q (ReplayFast.packedGroup 6 0x478c97b8958801f0194008800f002a1bd21cbc71f12590bee3a0856f2a390b6635983ce859702e450b42538486198a128c0b9137d04de48288f111da1c6c2a740b981720944129803d07861c7400588ed12e204dc4af41d18d2a0742129c00b11da25fc35787370f2e23643d296a712bd09464bb80b9801602e448692f711b21e94b5389d28173002c3a187a10172243c0fd88f10016243c38e8071007a01cc0f5832911d648441af830f119a0b649e741eb807200ec0828365244d074601d803d2b7102e6039800b0026081c38e803d078642ec48289090d123254479407591b21e94908405f856a358a016d30f255248c2005c2fb03d615940f5800b05f61c74bc481eb005a002c17d871d246201d40e888cd006e00f44af805f013e21f49ff8ec71ab60acc4b584bf0e8222b203ac2fb00ea4f5405c896d241a256205cc2fb03d61c74bc4800a80eb0bec0f5871d00161a8401692e900bf041c48c400b805a07ac00585d9055200f40e883c303d60bec38e8037020e24f44928363075622ec3dd809f04a23a5a005c1eb05f61c740e8810510fa4f5419187070e1a1dbc02f800b203a26aa005c1d105f61de4038806f0022003c03980750d6e0aa405c862f0cde002c0ae828b242a02da02fc1d1020a0c8c43e870700be1dc428593ff056607ac17d871d007a25dc405896b07861d0425389711496257a02fd3d500be139c4ac405f83d60bec38e854f04a500b60f582fb0e3a074430a82cb06560d64016805f072e4ffc2a784e785f648344b643af8bde2462016c2cb0c2a00b417d8359065607ac0e8839710fa0acc2b282fb06b21a440f5871d2bfa1e0c466897712d60aa43a084a70ef622b21cbc2fb0ef200e401b836d09ce38dc1d7825703aa3e7415489488597185417d805f059607541d78363072e139e01c803725350ebe4e981d1007a0f0c4e5439785f61de402f825306da0dbc01c8037013e38e2165c25303d600e401b803d059624941d5809f1c75094e17d81eb03a20b1c082887d27aa0c8c1658707287e233c3b793790c060a5c4c6405f8c2a00b617d86a10d2207ac38e81d10ea600e401b802d007a390c7df8d8304b6095c1298faf00be3e84467837f07064cb444788a31f4e3e442738397085a087409c80c90b7e0fd41d7882d105221a43d892c30c451dee01c80371a82095c6ba4615807200ec7cc44bd807200ec4fd42fb8c2a277417d93d512aa12f40f5461585f60cac0f588230c2a27b425e89ca8c2b0bec0f593d506ce18541d58037007a2fa230ac039007647e449242fb83d6074417d8cd713660d3448f8f3913190bee17d861513091b2646e888f2989185617d81d1069a07ac66489191e72257a2f5c7250d1a495a17dc77b05f607ac46287210b621b243a1803900760904471895506a2075430a85eb097e3e4a471c6c903d6074401d803d0e4e4c744a489d306a207541d590d0918b074417688230e4e4c7452f42fb8ef607441a79601267a238446282ed1046297c17d92ed14b923161a79601103e4de440e82b90e8607ac0e885b10e4222b425388c5147a1d344ee83ab052e17ac3018105275923160f581d1069a231430188d712923ce44e948c5a8420a5c49247f7890246823bdcd2125dd1b260e880390076266a328c34f0cc117ae4aa96012ea647fa2a7c7430a9d1766083894889cf1a8436444d98d2e5b3a25ec039006e12ee083809f1c8512e6349931688d30d9c97e434d807200ec6b3431383d242ea176c03d14d20f0c54042cb83a200f44f683c313564f544a441eb83d6074401e8967141a208c1e18a23142e1a84165892d06be1c7c95f42cba7aa264c14fc3630bdd07ae14f8967059607aca6e8a2283d726fc0e896cf0d2e285c3508039006e00ec04f8ed71d12390c0ea816b247a07aa165c29f05da154c165856914450c160b0815f1c850bee31788d685db259c1768967053e236490382fb14464f44908899327aa24b217dd21d03a200ec4c981eb06de1fda14fc8c723c60a7c4b382ed90e615dc503429f918e478c4b387430f2e074434e86a10d5a1a9c50b89e3142642ec317848f0db61b8c336827b08d907ae4968993133a4e7a0e8c65106261c4c14f81d112ce07ec4c993d5125a48441af81d5061e0ad42f541d1853e194418981d103d625641209477119e257c9bc85b1118a06d4951940912d6180c4b9942312c507ae0e8829f0ca24f5448c81d503d6257a0e8c1d106c619420e8c65106261cdc14f85b103f61c4c52c88cf119a4de417d8305115a129425381d127aa265c2b282ed131e1ab4555898c85db263465192a309cd074632883130e261cdc14f85b114b2233417d8305115a129c467937903a20bb40fd8691002601cc48f8949126a092435b836f05520a2410589250ac20eac0f581b51616180ca118928860b0c4c184829f0ca229644668851119e4de439b85b105da1c4c3bc86f705661364b3a94fb12490bee189829f0ca22964466887b0e6e16c417681fb0b7a1c4c3bc92b50eb6594417d88ad05660c1426c8733128607d449a430580e201cc19493d5020a2b0c0fa899685f700e401e84bd09763efa176d21106be0c3c15a96e0853f194418987130e6e01c401e80731b16233443d829f06520bb45068971127a0c3c1af82d90eb50bb614f8d8b118e48fc18982ed03f6581c48c42ed853e) (q (ReplayFast.packedGroup 6 0x188c0e144e7829e139a007c241001d07e610b81f892171c3448546598cb22bd2494c08917a5249639196b68fbf010c3ef491f8d1a36ca405c5591015198e0498662866711dc1994919828206fa475c72511d522861a888a090fb1c5443e44cd81b6133248ac3e91b8112c625895ee921f04147ac43e5820a0f92486c1052aa10bc608282f085ef041417b42f3820a0bca399c1050e6524263909620920b041479048ff8e42292a3efc1c10fbd23e61ab976a91ef1d1c99c48f3820a58a2478c3572b1523b6391938a91d70adcb5648e38e4a510a462c715223d22863918dfa90fb1cdcb0b48698016103c11b93629053051c08593d502b901c6414916124c220b403881d521c2079c118822f071101c659a809f00e23af2416c35d167920a68b092612a7a0794870962f04aa44a4af192349047426c8ca81991e9d202e392945c8fb31f6408b430782ae0c1a3ddd0231ebe065485a47b183223bea3d0c6690cda11aa3cbc555075646723bdc6fb0dfe141237ac04d009212bc3a685048dd7013402484af2bb1112680a84492031198e005824d2b9d188e00586b724d21d2caa087b7020a4d0217ac10505e9185631993648bb3002c92f451f801655ea273d29f0a811356340868317ed133622f80b6897f1164a9744bd81ee220a228c07b00f2193a1e7c00b0e0a1db4ae382391ff90ebe00581bb26990eb6389871f26010e5e0a583ac86d3002cb7494c2869b1a8c447884108ee147a199c4130d461142189c881247e1fb4199816704c9005615a830f00290bb67d781711d5d0b4608282bf05ed0b3e240847718350b363a58ac28597135437584cc8413092414441eb8016020c9a882370edd074634a86392bcd04de005804926e501ce31886da80e3516406f838c80df08fc1ab82630f5e3fca01dc71f041100e6b0381d5247e3b8a01bd1211d36096c86340158e465042009c6971871004635a848f2a15003e1ab81d52a66581a005c0110026003c0058037002a04dc0ea8070806f0a644a4400b80260054007806f001601cc1588037007600e48638e9b04b644841b38369124900e60378013001601cc15880390076431c7d082d305aa44648908373225104de037800b00e60ac44118039006e00ec52f893d0532431c7d08e9b026e0b4c8909119070205c48414137807200dc12d82d51c6500f61a98396801f005400980110d5e003c01c803b06d607ac1778309007a1cdc09b897719921c5434086130532228209bc0130022003c0fd89ab2eb6335a01ec01503d60d3400886af12fe5e744d64015807a0054009800b00de00ec03982b1218d00f6007801315020a640084015801e004c54080110532003c0088039006e00f47d08e9b047e096c890801512aa0b4c88c83cf1445005600a8010807b01bc009800b00e60ac2009c00f007200dc00982cb007a04dc4aa81d104ae288c0838e42807b00f400942cb802600e401b9413007a074412b8eaf1c860d9c16582d31d460dcc75e42cb80221abc1d7891e83a3004c038c03d0076435401d897906ee438201ec03700761222009c03d00260d3c0e8951b282601c403982cd06520b2a166c03900760b3c1688f98859700e401d90cd05aa3e9a009c03d069e0744a8d94131046004411f86af0016004c49e894d125a246497b88dd25264cb41399613015a250ca6a89290d66591c49a41d1807a0d3c0078039007607444aa810505de489c4c28323136607ec54341d1801e00f416388fe807b004411f86c1001e0b2c01e82cd05da29a40e8831314ed0f3e01c810706fe3e821cbc2b7290d0c4e0078a870e6e2554357898519160ad4b1942cd801e00f416589550076075416690c706ea4382166c03b21a900f61658039007600f441183132a364c746f790d51f5e45a438882cd03aa24b41d58924859b24f45318a0d05a60b3439b84c7097e51ea189c0110d5e08fc1658823001e0d9c1cb893d19ae581c15b881f290e4a4c39b873f04de298c1898a5c872f0044357823f05960d9c01b803b007a1a341cb836903aa2f6c744842d21c50da6008823f0d5e247c1b48262872f004411f86af124a26347f58369a6621f92165d413026f004411f80158d5e003c0f58985247626ca008c00f00162454008941300220054005800f122a243435082cb06d204da165c00b002224343508015020a00e401d9227026f23b42f788f0802b0414007800b122a00e401d834f244e23b447881fb069a243a008c00b11f2002c475800b001e245441184bd1209003e008800f026e00544af897f04a35becb53401580220054bd0800e826f004400a800f0d4226fc4b3856725d10056389871d1435004600881eb026e159c09b80150e3e003c341803b24624bccbc488c712e6259c8f18f1d23ce25c437888f6826f003c4df895f01531c74bd04011801e002c05488f311f25a9c46391e3002102a600780a9132628c44ac80b98e3a5e22054c00f0d0601961ad8252802b003c48c892d0e3a4b02008d2ef11d9003e16582510d1e02e4005803d001e0e5c00883c3125a286c47c835f0e6e5c2a008c0b9001623e400780b9002224b490888c723c64bdc4b8401186c6094404f8a59118e478c97b88cf0fd2094411f868f04ca075448c400f8016003c0f5813704a2003c0f5868f0d5e00444d0823f06b202a2008c1eb06c61c6c5228a59118e) (ReplayFast.packedGroup 6 0x15f407989e6890f14b42be89e6888b078c001805300aa015c222873f0d4e26dc01780330d1e121c4f886390d2a42fc47a823f0f3a23743f485c4890f4c3c46c87a52d4e2782222c05303c6000c02a80570e521a9c39f8333088a1c74243930f11b21e942b29230890f1c7401a8c9d006227442b084d110a2138c1658a350a161d349ff84872d3255f47de44d191b61e72222c05303c6000c02a8057088a14dc29a803500623f2c8d59491073e4852222c033006a00c47e590ed2356472cabe85d1090e46dc3ba89ff10320c8c306443f92ee4b5a199c63908c9015e4f58a0b0e7e1a9c199896f0e3a10fc92e88db10a2015c1de84871456138c4e4443f806a00c4285852d1456129c26894c910990cce199852d0afa28aa199c02f006a00c42be8a2b090e5af48f6957d1af603dc71d812100ee1afa02ac0530006078c02a857f066625bc9f788db1416015e39f871d00ae1a9c39f80330062200496385e30c061dd41848323118a24ea199c3bd078a28ac02cc52d090d015e01a80310a1614b451584a7255e4fe4268405583c6014c21f87f500aa259446c87a52d4e257202ac1e300a610fc1e286a70e7e1fd446e932d0bc6236c9a188410af229240018055066626f49a184a7088a5b0202ac58100b2015c313884910ca046c02a444585fe13ba02ac05500b213bc27684a70a5110fe21f844513fe142c01a80312a4a236c42885650595111621f86a70e7e134c191877512d2180c31c8a350d06549446e932d111e178c44986c711f611149ea968d04822652269c43f0d4e1cfc499871f0cad10fe29686f50a5a03ce3a693ff0e521dc43b6863f064e0c940418977006a327401780310b5a038472180f32541014e02981e2875f1a542478e21271e18ec1d794fd12d5014e50c8469150a1c7469a89d48007078c23488c10d16014c542871b13da21fc42a800309c62862001c68b08d22a144f6887f10aa20f443b88750e36160401780351432158421f82951426197400144878e9a5452029c8c103c6137447e868b13da21fc41e8867119a215443b88750e3616040178035120e10fc14a8a130cba000c4ff93ff0c3224aa001c05300aa016402b803500622c4426985270de221944198003090e18142f149078aa615844ff852d0e9a4a9ca8a84590b4923f638d868b13da21fc42a84e312ca078c34589ed10ee478c403c6a70b8f15f492e44e3806a00c42b08d9489bb11a426e874713051376234898309ba1c8451044dd8d1600cc01a85c710fe215426e88fd14411376510868b006a00cc2e3887710ea220440389070eea180c45283bd0d4e21fc42a91e3006a00c4458879d1476137427184d0920f00cc0188309064623144a948fd806a00c4285852d09a2129c51d48c183c611a446089da918b0ad416d48c183c61a244f6885391fa21da2e2c36304c911a623489d508d24a2c530856929c6252c79c8a1888d31c9c018856925fe538c26c96cf0f1e19fc1a7836708d2262c49189c913a2181415b891e88d31a9c2d9803308d2090490287e70fca219c91f92d90826171451884a9128d171649d89eb056e5a24b4b44a9806600d430285c488d324744cf8f391321078e0198a0d14ea11a4521856903c629c439389cd0f1e4bfc1a78a5b117628420f1c9cd03c629b43508737141a29d42348a430ad200d497f8a5b118a367428584730b49078e5068a7508d2290c2b48033006a00c434b878b14224bfc082856323523f24875890d2a9e078a235c157114111a62348559142111a64e6846914e2241c4f7841f0e6e16045068a75006a3274017803314222914429885526f220ec460943b052a09ac52d84730902180c3968699244629b4abe86b508d612a413c86de920f00bc01a84751ada4a6414a4469941a29d40178035120e1f3c234834f2a3629b424082951072219c1a78a0d14ea00cc508943b24c2296a483ca0d14ea00bc019803526f220ec14a8473090211d453689ef0d2e1ad436d8a110c7250ec52d4469805e00cc01a8031031a062c0aa924d10a211a490287eb107a0a542c982cb142111a65068a75048208fc5618469120d292e0d8818c948b00d40188609059528f62408294946300cc01a87230b8d288e9d1826494372144400969f0dee0b7250bd37513d9284e01780351f3d283650889cd0d1e0d8c0178033006a1c742b28783140f233c41d87e92495280661688ce93db00cc01a871b0b8d083e106820f010200a41ef400b80162e524f1c00b1499225600588948f37002c3cd49dd801658ea208c00b08211b9600586e493af002c6f945f3801617ca4e9c00b2c39272e005964e937f002c96949b380164db24d6c00b26b926ae00594929343002cae8499d80164d424cdc00b2bd5265e00595609327002c982498f801654aa4c6c00b24b52616005952692ff002ca8f497980164ab2153c00b054d25de00592ba92e7002c96d497180163a3a4b6c00b1d0125ae005934c92cf002c8ea4421801610824b1c00b256d1926005864892bf002c938402b801600aa041c00b01052566082837706f617dc8eb82ef0e0e0af43b78639015525260fb894892ab3abc12b90d482331c6c08c494d8d121c54979494987de4b3c3fa4943841a4ea41168774927b14b42d248ab8b621c8c15a88aa926b1c2438286ff2a8d24b6005840b267d20a607888288c47)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x504c1dd84db16690eee1dd894b03c5136e42982968777546c15a81e30c0602741a785ea83c71a5c85f8727013a546c1b384d31586504c0f192230a260eec26d896912ee253c1b981d512dd25dea8d836709a62b0c3938697217e02740f192230a260eec4b4941309b613642b490410eea1d34a33924912860dd44a9896f820e3e524a9c9530b7e44f24b4cba303ee2b024a9cfb705a6450a4a1c6e30dba1ad4b4e45138d2e1c9c0f1922309b215a4a09851303ce020403c807d064a261429d874d20810eee34b8727013a078c91190bf0ea6546c26984d90aa6000c1b386c10776037c1bf838306ea001487b90bd20ee441c7469101044a032409c85bf07ea268ca3c43bb83c613642b48697217e1d4ca8d84d30aa6000ca0986c10dc61b7435a83bb093601e403b80bf01b6039410681130fde0dcc82095910ee91fbe85e9077220e44047cd8f2d043e16fc1fa8133007e51e21ddc07f0102102c089820d0eea0dcc8819101098e3e6a0f1c4d90ad2504c34b951b03c64b24b6a83bb0eea10141bf86e283c7078c1bf90a70eea00a4b3941e38dc61b7420286b50766126c014807903bd0276a8d836709a62b0c26c8553069e02740e88639162e073c1d38c0703c62374976409d813a1a5c85f951b06ce134c561834f28261a9c59b8b9d18562aec0fb8c07047e0754b0a920508261f9460b87ef0d6a4e94137487597360ad459a480f966e0ad45ce4723838207e204ec09d2a360d9ca098723056a2cda391d51b06ce2e7204ec6032a360d9c2698ac3069e504c393887512a602743b883090e464f8458f88ed17451c8e54788ed1581027643a84d312a6250ca8d83671586504c3a6809c89b72a3c0fb8b1e813b53b43018b37173a30ac55d8c270e46075440781f7013a136c860495390ea504c301951b06ce134c561872712a60dcc3b8874d166e2e746158c270d4e50844e785c692cb0a042f3867c92a70aa435b951b06ce134c959944f2452301a43ac8750552136434b86b729461d84a8d836709a62b0c1a794130e4e2cdc6158c290e7e1a9c34681d51dc6478c2bb879c90eb546c1b387610c06134c561834f28261c9c59b8b9d18562aec449868d03aa21d4771494baa360d9c5ce9413163e18e45d18f391735251e301891e927712bc4bf8550926f1ad427e493391be1eac8fb492b8aee49f2491d0cf22720b4c7d445198a323ea248ec5771749244e15e81e0921b06f40dd890d112a14d42d186e4921b06f40dd8985112a1254a944907892e12542ec87750db20e3a226c599089a1e0247ed5c125dd0bae175810500fa08c4ab682f291f71814a1048f583c20c7cb0248e982e639fa472c6ab2dfd234e7c581771c7123163a59379252650849ec81e9113523061d5924128751e463c787910e02511a432c61b1f59212675795ed22d920ce2aa8b3e8fd7027c08385631c791f4e03f907a8df308cc11c82f48d8f0adc6b1465d8c0607a445946278ae635da2f1c66d0ce65564abf45c58ab2291a2bcc5b50e521c3a29ec11b0a7914a611782f08a4f1d2c31587290edd13b61ff845f2ba5138e1ae8b4089a7546c34b84d289bb0d9c1b58b4089a71d2c317937b06fe4102268c84d0ffa1c9408388eb29ca133a259c6b50d2e1b6a16ec6970dc1097604f883b0fd250bc14a41e38d261fa441d809f2495015e14c965a80ab028c052801f284d000e0f1800300aa0d3c259836504ba295c4c18953056a00cc01893c700ae236a12ec69105ba24dc38f9347119a097450242dd85ba1f4c46993470f061c7449542dd805e00c452540579002015c16e44b383c601541a7802f006613444ed898b0d2212ca268c02f006600d4268802f006600d40188a5713624934120869310a209943f587d1107a063414a859305962882268c68f140e1e02259c24114021e0202ac34f005e00cc018836b06ce134c25984d92d9e4bfc33f8055048209943f587d10df101564c58999135201544cf44b3869e1e240178033006a28144de892b13224934349824110ce28c49028a0b0fd620f426882952636285423984b313c1134e019803509a6262c48e872504ba4932269c4d30e4a0974018802f0f9a1be2269c02f006600d40188923126e49341208851240a0b2c3f587d1107a06342c9829480ab0154a7784d1805e00d451e44b38c724b92254c0e10939121e7298ed309c23b22234c08702b91116a8385a684bb00cc0188a1a81e71a2450b811880ab1a0425440538e425332001c05303c611a4001805514ce1cfc35380f31476097451084a70a16260c21fc57d02364bd42e342dba3c6171a12ec1e308d20154029800314ce03cc51d86a70e7e097416d877484bb03cc51d87290c0618fc320863914fe10fc3b8870713061a9c474802f0066171c46e88d90fd24cb490388b31186224c0f489f9122611140dd848705261a1c12e8261069e4ec412089b0890f0e3c1c8836f069e58044d844458d7a020c153849101620a2c33d846c887f1a9c39f82db86120c8c4a98983056a046c9b585c681e71ca4296874d27fe1dc44a98309130603cc46d93ef087e27e2079c2b5006600c440082db00af1c94510405580a6078c001805500ae1114079843f0666121c2be8a34890f15f44b480a913fd10fe394852d0e9a1db43b8863f0c820c9c243804d087e257a243c74d0a5a12ca079c8e5090e) (q (ReplayFast.packedGroup 6 0x2e6c9bc80030e4e0d9c9d8878d24c22ee45518669176a231447d8bb6838f071c03783bb0966236c9b488dd25264de416384c115862edc1b3874324c201c4647836f28422b543018299047e4104377888d0612065418144c180de0eec25988dd25264de416388fb09820d9c9308bb52d4a01c41b78ad2898301bc46e9379077612cc47d869f038e236c9b48801265a2e6c606874709821794180860306124102260d261069e16d41638727180e5a64083865f11c6073c18482fd25921dc407d8f74838f01bc1dd84b311b621443a681c7181630244058c06838f1d3439a870700de236c9a1936911ba4de41b393b124c2130447d81c7176913066438c7d176e15bc29e8c708967236c9b480031822325c1b38bb909661c1c3a693b118fe502c56b44b3a4c232448f1872706ba0e621ddc06f11b64da446e937900061c9c3a5841707763044648836728421e345dc86030cd241042fd830903d20c0220bc74b0e4e1a64315862087771a1c3a5806f11ba0b1c39383bb181a0d9c350878d00e219a41b78ad3053208fcb3b43bb8e9601bc46d936911ba4a4c9bc91e3058e1c9c0ea839928420d3c301878d208219a418483250bf6079c0f4889b06022e6c551836f21c10c063a183008427181460741c798f6502c56940eb838e1772037c06f0006084c15b83512c0e48fc0758c890d0e0eec9768c8687770b1c393874b0d720f0404e8c8487331a341e0409d8e960272075d607247e000c39380eb2e3a479c97686f10e6a0e642ac84d0873331acbd38c7081d7581c40e880110a231cc1a882b70e4e156408388eb0cbe202c18481cf03aa31fc648874d0d3203aa109c06f058e000c393821307320d9c3c6866f12560004639835d020e21921cccc112e3a302497682c5af4e2b0a109c0031912302c350836717661d0c3ce89c7058e1c9c2f9926b18da0d74083857d1f5231e41a0874d06d101be0378c6327de2eca075c7710bba142c1d382ca813b18ac109406f80de000c356857324fa1e743a18bb880df000c4958c6480071c9c269951b0d2e504c1a7809d01d6000c009839900de0d3c5a88b21169a58049048927264a15cc2b78b4716960b1491b4399813a09041dd800301d613642a9951b069e504c26983990eea105c5969601103e24245b744178c06105a1ccc3bb01d61a2c00985b1013a546c1a794130d2e134c184837f0966144c26090bf0dba1ad41208399164616fe2b98b08873309041cc960115265b4440f4513869e2ca449c96010d4e0b1440f978b16b912ce120834f128a2cb4162960116c212cc40f44c18c06546c1dd80eb013a105e1a792ed2826237446c9379240e0a5cb008b248777000c075809d2a360d3c03742c58fe20dfc3f985d880df0adc60796070c06207c40e877526f2200418487be8007000c07594130c06134c037809d058a0eec20b44b38b62502220bc09d0482000c301806f2826134c5a38b51082e207c99e932d11c2230c5a5852d169a15cc9924417a826546c04e834f065a0ae459043bb8482142c26c85532a360d3c1dd8b591212299420ac81f2e210eee2a9841307762dbc14b94ef09710eee209868d04825a2c43b8835052e4c6c93942c5882a000a10dd001209a066c79b41e38aee2092001c00301d616f4a0982ad03ce546c06f837507065b54a33821b21c1000e269951b0d2e504c26c80eb000641043a686e30b3a49244a140038b7a5b54a3387530aa6000c3608325291e0e041b9837f03ce42fc37193a92bda16744a180bf01b61fbc0f1821b858a086c84c85bf21250b167db85bf1f61086e10d85bf02e23ac210dc1711d75078e02190df20e23e5486290d71e460fd4111813304da1fea037d4130d2e546c35a806f291e4d4a037c6972a361ad4b9184d901d616f4b6a941328ce1d4c26985530006078c85f86dd20820014156838306ea1d340f3806f0436254c86f90bd2192435c74283f5044a010c06490f505fa4efc7f7421ba10a41c41698f8a80df1ad434b81e30dba0ab425984930fe2086c0f1951b0d6a1a5c36e837507060a4c85f97232826519c07582c5013a504c260806f15290b162de83ab2daa3ac47d881712125078e34b87f10a1603ac04e84d90aa6546c1a786030c8a078c23984930b3a0b143458415082e1c8414b83ab14ca21dca7886f70775105e04e841705721306a098b24882f0274a8d834f2826134c20b853316d62dbc5b48241065a4cf42b788e12649105ea0989311129105630180eb181e02721ddd23f0cca0cb2162c0eb013a303c10dc0eb0b620274a8d834f2826249c12080830a662d245a58721094e34fc59041e3a8261a5ca8d86b52e46519c370838306ea4b12081c02700520b12075c0eb0c72144c0e840eb89a60274075941319d213045b640eb813a13642a9951b069e504c269856901d62e2468c9607020e323c40f881d1042027c41d88510fa24c6c405818b19865c4c68240eba826546c1a7809d0d2e1304075881f2c022caa075cb4f0d26027c4a086a70b6609043a987e9265a5e2c451920504c62d7c20a84170526086c35a87f10fe61b74b9185d9112a180c09488b32a961f7c3ee80eb0206204c088831d1c690276a0981e30c72546c1b383bb167a027408384d3158613642a9834f0ad231040d88577264a23643e5946318190eee0f18603013a546c1b384d31586) (ReplayFast.packedGroup 6 0x55c0d8818881d71d3402987270e4601bc075442b8cc22f420c6c661164903ae038805306d62d22038c05306d60634038800316a60d9c59a834f07f901c60c680710e9a014c1b580030e4e03ac537882d075610ac04f91ed2c6a3b1a215c3ab0b0212643fb858109320eac64e84dd16c6027c120847508563afc3cb869d01461e24aac482d831a014c1b58367069e000c5c58b3d0cc22caa3f9c05306d6079ca76832520810636029834f00e215640c682b704820cb60838102831b1d34029836b0e4e063403880eb00a60d9c001832d013e20b2196c10701d61d34029836b06ce0d3c6068875123e180c82087f3065920b60838f39189a208624087ed9c8657b47e1432d93f63032038c74d00a60dac1b38727065a1f7c59d807115f11f7e3a680530e4e1c8a196c74d00a61c9c19687238a5a1dc41c085690b510cb6029836b065a2d342b187230d0e09043a6834f00061c9c0758b7f0b621c841d58c9d29860acc3ef97a723da2e040aa975529991f7e5a68b5d2e4a1a8c44b432d820e1c9c19685530ac61e2c97f8c850cda5a14450432d820e0adc1208053069e055c19688210fa2062c04f806e8e471d34029836b06ce000c3938b8319123ce40388d1a8d170ad45d045fda41249f22f5c3bd10dd12e6025822d01050636a338c470ee1040e0d8815724f20cb2075c74d00a60dac1b3872700e316d434c8ff92986040cb2983b301d5014e393878f0ad249840c6805300e201bc25c800f0ded12e6001818d00a601c4393878f0ad201bc007809f06ba3ce42f58c2e80e3014c391800300e22cd45a9835707fb1a842f78b2080e301c4029818d0e4e1e3c391878d013e15a433f855309722cec59b848107560a5442483fd10720954433943a8bd7120442444b986ae027c0ab963680e31c8c00187270f1e15a40c687df00a62d04478811680a70634393878f0ad21c8c3c6866f24c2000c195861b00a60a4c25c85eb00e200042fe8a9b165e2dc4357809f0e861e7446e93792876073c34545fd8656000442996350bf91f7e5c18f3919c501c6393878d0f1e15a402982930bd612e40c68723053201c454b8f3915d917ae1b7882d071101c6029829909720cac0c68723090201c41b7809f10920d7412a8a952876273c49544b980a60cac393878f0ad21c8c001806f16a60a64548836f00e1014e195818d0e4e1e3c2b487230f1a19fc001805300de2d345908b53125601c446e836f265a223c54880572c1206c43018b51111a10b63a5904080a70634393878f0e461e3433f866f24c2000c029842d0c3612e45b885eb164912e604f832b0aa60eac25c81cf07fa0004345d2eb014638fc29e87df1d5605cc1be8e7c87fb1a8424088a70529014e0c687270f1e15a4391878d0cde19b43349261000610b4939893917060eac04f83fd1072219c14b80530c062e043a585f314de4104b1a8eb106f23a5a1fec09f1272154c443829516ba11cc2f9846709fa58d41fe8e97199a3ac225cc09f287621fc440883d0fda12e43328260885b07541ae809f10a658d474990811d050636393878f0ad21c8c3c6867f0cde4984001818d0c3610b4451806f0d162c1c66f468b831a000c393878f24c21c8c3c6866f0c3619fc2b4842d11461a2c350806f09021b2c44e91e31255228e5a78b7f17162cac2f5c4810d421d0c36592d123cd10b60c687270f1e15a439192610f1a000c149842d105a17ac5c58299153117ae393878d0f1e15a40c68293085a20b433787230c364984001806f0bd61a2a416c66f0cd20dbc97e91b3071a0ba4ada80b1253e17622f5c29924c217ac58195ed06ba12048b6468b86561a2c6758001248910b6149818d0e464984001838907220dbca2c85eb171610b464845eb853217aa216c32b000217f20c6c7270f1e1c8c2a99261000610b45c58c4d0d16324467582412c0e027c083881f103a20843f488010fa2098c475935b031910b6393878f0ad21c8c930878d0d422314469806f24c210b441688a2885b19fc93083510482522c8b68849085a5b648b448d3969e2cf41ab88a2918b1c9c3c785690e4649844628b4f09022dfa462c7270f1e15a42a9926100de12046208cdf020e22ce04f88f89147027c4244853a9620d2c0f287070586214ca3394e89137129cb478d94902712044094865ad32253c089874b18a9214e1ae81d52ede40e4a9b815f28b241ba412c1e729da0c943ba4813893e49f23f9c32503cd1fc61a8866080730adc1a880388bfb0d742fe47ef82fa05dc7c747dfa5be3ed23eec4910916020a3edc66d0cd2011c02684708a331464739908b02fa3e2a28cc51902e6234a3dfc7db23851c8e19187270f1a19ac930878f00061c8c3ee82f30f7e4fcc3ba80ab0466192c0128d2a8fbb1c1c15e80ab20811efe391954d072e052c012874d03c223d4040859f0a751c8e19194db05de0e5c9f446f795f230a2378cbd51e722ee2377ceab1f5a05c4847468b86ba2e2a310c1771ccd17ae5698a99013e0d7475745e580f60204158453da1a6122489a45138a2650c46224513859e302c23d8c0489b3412483086c520d512ce3a684b28983162c2c491be89675bac3b643bba2164524872872320310c4e120835103aa3b8ca108313123d0b3634381d51dc623ec16641c7aa82079c151828880df01bc46c974d00de23740e382b3056a))) (q (ReplayFast.packedGroup 6 0xadc343824105b6154c2b192ff062631ec0ea88a10cbe05bc51142db80721a8458680eb031a041c459872700a601c4075818d05b6041c1b580030ad21e2c97f866b0cda062c63d88a110e20554af887f287331564b8e884f13b10b6e01c86a1161a0634075810700e20b6c97f8553073233fc47c439985b601bc293818d01d6041c01c807100a60dac1a780030e4e198412092ff0aa61a643ef8bb10902027c12ec25d0fda1f3c46e811328ce518c98787d309810b6e0c682b701d6041c01c806f00e2014c1a782db03aa247c32f86030c0a1ff4820923f0e9633f45ef42db807201c4029834f0cc22f72166c50b0c0629920c6c03900a60d3c1b3836b0d42063459085ef16690636029836706d601c40c68b27059a2ce20c6c18d2516014c1b583670626027c58f80eb0ac600e41a786a1167a22ec16d8658862700e43508b0c859b0c4c01c418d8072014c1a7836706d601c407586a1031a158c1668399161a2dda1ccc4810732198459343998a1a5c742b7849e859b2ce420b8b3a831b0ff459a40eb807203ac029836b06ce2cdc1a7818c8427581c904936e8317519c43240eb831600e4075805306ce01c461386a106d60d3c3938b9d101e084c2e3424ba84223ec301842d1585084e46e91e326f20b32075c06f0072062c075874b0426003c63840eb8d021c9c820860301d5062e01c807100a60d9c1a787270316309c61592ff0aa61a6435086870ad2301c614809f09025c7446e883b111e0974332843a831700e4350807100a60d3c393818b049615a497f8b0d19a9092e3f88bce83170904330842b179a2ebc34c971d0aba10f201cc00300722f5401c805306d6000c0c58b2e83af158c532418b8006075c392818b056e00e4037807117c22fcc3a084a725fe149c5fc85690b662fac446889883af00e400186f0831700e4029836700062e9a01cc06f00e2014c1b58367069e000c39393c3007230bc26e8c3b0e86041c39284a703162b0c2d987b90ffa213432f81cf03aa313434c92ff0bba154cb3d418b8e96149c8208947189900e6029836706d6000c9e1806f00e20d3c393803916e22de41209601094e207499e88e103162e3c293941f171616c469f418b894e4f7c99287210ade47ec2b48b828073014c1b3836b00064f0c0378071069e062c01c9601103a4cf440088e10cbe0754683852725da343201cc7490006014c1a7807100de0d9c1b593c30316129c392900d11b200e440384a71116090469f85690b624bfc69640398e921c9425386550e96149c25387272c0200e491f84d10ac632420c5c7272c024cf491f88e1031633c43a58527073233aa0c5c80719b101be038805306d60d3c001830910da154c0c5824b0b2a0ae403785bd16f21d0c1209601094e207c40e933d0fd24da4470856906022e0c5a9850d0ade481447f944d264a075a037c18b0006014c1a7836b00e20c24436824b0b2a3364b00933d11c215a40378ce3111615bc99245bd91d654443fe459597aa2f8459788eb100a2154405856917d5105e286856f10250f06253874927cd092e0c582410496014c4368789061201c41b5834f0782105c47582b71cd21ff220bc2410aa61c9c5938569082e2ca45908b2b2e3a10f6240825d11b9105e39084a70aa615a45948b212e3a143404f88c123c619621e0c18b06271944029424b80e201bc3ef818b00a60dac1a7818d2c0e4cf447091e6813b3df481781711cb901be192805306d601c44368789013a079c3a5818b06e60d3c00187270ad20c4c037409d8e4e02720c5c05310da1e24038836b06ce0d3c0018727031630bc125874b078230ac04ec62b013a21bc91186b923f90f063438c27166e203c39383c123c65c742b48c28849730bc3438c27166e154c1848727107a15a46148c072e3a120404f843d11b9062e029886d0aa601c41b58367000622040c58b3916821f94435856916761204286856f0b29062e2de830900e2014c1b58367069e000c392818b189a2e9c61d93c3082e1d0c25388e304962b0a0c5c1070e4a22042de886d0aa60c24038805306ce0d3c4108b9f186e1d0c15a809f082e238c56188030ffa20142d9883b0fa21ee4443818b094a527460c4821820e22044368053188e0c241b3834f10fe027c2b488210d152206029836706d6220459a488d90aa202a440c07100a60d9c6048053188e0c241b58367069e21d443fc741094e041c39288e30ffa360c3dc45bd90da01c4029836b06ce0d3c001887f166a014c1b583250b7a079c62389fa90ff154c04f8f3911762ce45a086590fcb478cb8e8569167519661d588770fca20d414b82950cb21b14b1e4871820e07547cb486d80a6311c1b983811ac258d465b4853a12a3ecc0af90568397072c1054849ac6a03a241ecac3101e30ac617860511d901be029836b00de2d22416c1151122063c0ca8f048fef05940af8fc68fbf1d0c39f874117bd1a2e15b868a8f97059c0b08f8a8f2f036404145999f223e140c78f7486270c4c5b5800f19bd0c4e537859908561a849be83128b332dc40078cea8627538444e8241266103ae15b831280e303ac038805306ce1e5c04f8693000630bc1a787df185215740d884810aee1664438886d10761f2c91c91d92e26305a3cbc0eb0e4603ac038805306d6487499e88e10fbe2dac0078cdf082e4bb467047238aba) (q (ReplayFast.packedGroup 6 0x234e4b28f2485db0bb484847e58fca226a182d397060a234c7c24943a036470c0d08f569283394c0b88f74818b000c1b640c1818a030249cc17702e6390a427c36d072104ce72381332cd2065c4274133826606640cb81751db904ce722817f2ccd04b6099812d1ee924ce7eb819720d12036406816102be38d2498d0671f92059c76b492b9de642423f8cedb217205c47e647e5914e05c4451465f9136197c3f886c50fc9249e0bd8fae923f06048484913804232ca483ca272dcd23fe0b88e9a91f70b0401548f9abc60e3a47ac087067a05723f2c7e52155238636291a0885b23842168fc902ca3e12457c15f02e6415244bc12b026a400a2f7c8af0bde05940bc8e2e818b033c06247ed885a225c3f648e1885a057c0ba9066885b10b481b45998b3223849c948ed82ce05a475748eb9f0605f473248e18b32057c469c1711ccd23168148fff0d8a406a460c6c5232d22ee17e914491530c8c178485590aa10ec84847eda2ea058c833468b913613640c7868b0fda1b148144847908e426a453ce9b1db61b147664847908e416a2a0c06d00d215022dec5bd071d228e7d08fcd0d8a3f0a438d1c122661b148e84433a2663e84264912a80a7014c21988709123000c2b548719e1206547eb4433832210ca0f5c0d903d520b651385ee8fdb1fb482445278a4e49a23d8c871105a1ec444845ef8bde42d2450c71b226d227631b8082913749bc8414899a0ca063c810489782ea05ec0b28f7a85c30b849bb47b9804a1ee2436c2bb2d8d215642a886d1d520584829485582c605ec42a41cba4d2072c17a488dac920db241ec83d1dcd2226179891305dd0a4633c8290910326ac179487f8e761cf439c8bde9097101c4254875810221d243bc07b00ee14fa43ac07d0a7d21c64168fd28bdf22bc7bf81611c7916f60a883288b2b17bc2ca85bd1caa3dda406ce5902e23de22cdc80d0e4e1a0c2cd878090df2e146a48bff1a86057c6a3486d82f2059472d4865846e14ea42ac1771cc1213e72781711ee1213603c9274908b213c422884d1c62060c7c6484f909e05dc0b9817b1c79213e7d5817502f238da426c1812cd639ea422ce712cd63e223cbc6130c16323a09cc1390f2d20f60b881751c512086120935e838b07140f2481396a211dc5b045d38ba60032407c1990322417a406cf5b2cc234ba402cb17081e2012403c031006a00bc71d46f78dee201a3cbc7971eca04bc7c346f7819e1bda403c6f701a6032c73b47f380821fca402c64f0c8e08ccb3747fd80821ff209cc1330271200e04684cc8ffb01140218ff48fe7010c01f8ef08453012c11480828fe3420c79a81951ffd1fb6841818f1ffd1efe7a7909b032a4042260c4c10f7d1c9e393800c8f2f04d4099812b1fb514ee02387968a3f147c29d47e7845e08d417746f78dee03240688e988def39b4066907c81831bdc78680c11cd91f967ab8195203504e609c812d1ed11ee60f082f48e4f182cb9d46558caa3b9237bc0c901863892378c0af01d10af615e82bf1356272c1d246b1816203a2354c12f1ee91a2e83090ab031e406a062c0c50196387a330c0ed0239197e81481951ec519660cc81951ee519560ca8f6c89a3036c26846518e52488a10cd0bf05520ba210ac6510432088c10a90f8843319448778219222d194610b8225044243ca315c229040d0c5eabc8316887f1d0421f4605a9322e0ca4c826b16e117be2ca81771151174e0f8848108f6319a2e8c74f0a090c0618781f7060116f60b4816d1c6116568168d4c8a773f4481781951e05147e6a98191031e3bd2219c18f03263bf2029c43300a63552219cf011f9e068481a442f8a3e10cc76b842f1d8d10ce21884332351147e8d08ecd086a4702244c7a90896111c7a94037806e12244aa425d83ee15ec1e2825c89bb191c20188892c81134620284a2887b0c8c1c5443ba16a060c73f442da16a05ac7c8442ba40215a4ae14417926635b21fec907092a125c4b685d9055a0e3a189c14d01ca147a16dc1052e350b3e9f292f684bb02b435893210d52203433296f28497039c36c840d093906362e887b68317174c297898c81d752e4a8c4071829e14ea037c6bb2cb1015608b830f03e1014e0c88d5880730a6454a400381d6015425382db031a1c9401c806f00a60dac1b3874100e215a497f80030ac6303412585b10625000e001805306ce0dac037803901d6063416d8055094e01c412e88390e4e15a43c5866b25fe062c3a081070e4a35fc167824b062721dc43a87b8859f041c2b492ff2b520ee4393878b0cd6062c7dd888707561fac60e96352d2d097639385690f1619ac97f818b020e1c9443388510496158c26787eb0a165164af685ae8497092c6064071807203ac0c68725020e01541cc84a705b601bc02983670dee149c56180710d1659e2038c2db00a60d9c037803901d60634392810700aa0e6437b8527158616cc34c85b51816158c3a0836b0fce20e44228887157e306c4be868b048e226c1d396ba80ab014c1b382db00e2063407581070072000c6048f39013e30dc2da869925fe097411e823f157a30242b4897d09320b3c7e180551d99097616d807100a60d9c03780eb031a302479c8c370a4e2b0c39f92ff0d32027c2b1810700720dac1a780030e4e15a461a848104b90b6e0c680eb020e00e40388053069e) (ReplayFast.packedGroup 6 0x9e40018531069e15ac06280fb00ba075c0e88c292b42337c38d95c9179d0746285920d243207420ebc74d020a0c8c3b7862f000615ac6738c77186633bc7b382410d1a16fc90c8cac80bb14c43a68279018a03ecb6a810506461dbc3178603000615ac02e834f03ae07f4ad084f724321c74102871d0d1e2bec3c18cb91a32233c12096d0840b57245d941fd8e3a1d3408283230ede180c16383970a6614c43a984d72906156421991a91f92454446788c7044204d418e932d23c6204440a882f0fc21fe41028ac30ffe4a5c0fe82a1222202fc25c4205a64a22942b9891483af1d3408283230ede180c001850b040a32346248d1f0482242420a81d6840b1d3408283230ede180c001856b094648643a6810506461dbc31786030006166c7b38205198e09042a14205840a136a2cdc74d020a0c8c3b7862f0006326c63486a70e7e15cc92845438d2616fa26dc4db199513de6058afb1881128e60a8c512432081461240fb8e521a5407d882713a90a460108d1084f31d3402e834f0a1609e41488365072e128c27b8ce2899f516476b44a38d220d94001856b0e9a0d3c38e85650f06233442884a3170632240838f390fd6133c68d80a3094a15e4045888c89470d3c251429184f201741a7829084f31d342a1839704f1150e02e8003193e316c00187231a5113de2518b7117aa157c9e99475118d128ea4188c723c615dca1242e1856a238a13cc365000601746948b9719f2041c13c83770aee3ed213cc00319f2041c13c8d2885230a44170920d19c50b8638e87ff022d0a466178c452906231c8f1800110e62e9a13cc1b11f21074660b8c07185615cc45040fb83a21ca41e182e12765017607d82790d820dfc1c18375150601742da85b70d8236fcb588e070e4e162c70a405d8d822a0c20587030e12150c0a2859b00ba0a4213cc5f509ee128c07d86c10006166c90c87890d7a107c13c84fc8beb13dc07d838306d6519c3d484f7000655ac36080fb0b361e242fa88ff9e6209e20f5c04703d51ea63d4890690f317ec589427f84fe0e823d4d5e3085913de9c184f68beb03ec1c183751045166e2f289a50a8515362b5854c89ef13dc07d927b2f4513de07d837507061efc0a281ed2f45128e07d840b0d82528216dc19f1e2103ee16d80fb0d82128c6bc840b125e16d42dd836b03ca2ba207dc0fb05b61c0c2518acb0b6a16dc37e8553069e142c27b8e190bea166c4fd8dbe8beb366c0cb8e1489ef1b046bc840b0ce219dc27b94c089471b0416d8a2d0dfa19ac2db896d0bea103c572893f01061c0c3858003094655c437c836906d9128e36082db145a1bf433585b70f5225b216dc2db0946053caf9876506ee27c4b718787a02221e48ca45dd9f723af40b3905a89e73d3c808819b20b50af615e81f485b703ec27984a3081e1b04af9967f00fa0514327874f0ad6273c16d40b7816e014a16dc4af0f0e1e2416d85dc8b3323fc7d044f389461d944ec84a30e9a1d942cc84f313cf513c02944f3810e13ca2ccc9450e9a128c3b289eb0b32023427942dba9860b6c9bb47a980065e8a279d49502ba0cf4a6144a38f521b04279956b0816128a3d4ca0113ce13ccab586bf0f51280650084f31af655ac69b87e4940b059c26c4a0189e626c4462956b1a6e065c44d49ff86ee44a24fdc3810edd27c62998cf68fc73b1c0b88fbe89e7224407dc0fb0fc656cc70840fb81f613cc4f8840f2b0d27c64f880fb13f655ac35f49fb89e603ecaf9814b085927e693a89458cbe25124f8c4f301f657cc0a5890693cf037469b48f59af6241a43cc1a11e9d197e43c945085a743b41698fca89e703ecab589e71a6e197c27986bf0a95197e47a865f13cd27be0cb88c493cf23d407d956b1a6e229c4388179113523d607d86c1243229ea07dc0fb000656cc8c947a9913613640c989b081f70ddc3a684af072e1ea43b280fb13ce23d448349e780a6513c48347a986ee279c3d445ef835617ba02bc68700ad188e025862293db04aca5942918ce20a42330c12b0cc112c60a38d30883b1c141cb40f3883a12c204dc0f3013524262b189088bf31d3c2fc49eb8296559a4f3c6c1243212624f0c33b071d2306460918891eb1c3ca4a88f493b7020c4d586f893b314ccb7145fd8bfa0cba144c1ff0511275639486410edd274611981cc939f0e7cabe8508939b24a4006420f8be2083a4e4ce1f02fe3b822f0d015204a17847fb48e1a35a238489549c784da3a324dbc40f0ec214fa4d8d1c323a644d24b7cfcb02fe3b623cbc79712dd26a62dc85b70cee19c48ed4999a89e26624d1c6690cde0a224ccc999134605940bc8e62934740d40b78e7c933f03440618f548fef267c3fb903502d63e3a3fbc7f702ea3e024cfd0651f8e057c85949999daa41940b090b2932b11a4422499186820dc24c5d5e3108906ce0d983489133262c44c8193032e3f4a4c5d0331fc606748594933926640dc7f3819d216d260e06d8506926724cc0c78193204d25fe5278977a16a3b5c0b09066886b39fc21a90a292df52b4649496d881e25a6b20864692ab0c8c1c8492781ca168c52a48798332065c77f465fa89e197a3d4c89b114605d44384489891221e43d4491f923e249c7c8491f82ea247a4a9cf5f129f408c0d091ce9297167c0df4947914e228c0bf8870928b3f9c85b81a11e35)))) (q (q (ReplayFast.packedGroup 6 0x5d60bc81751c352a16070965e94e31cdc3a18a70950312bc28085030e9e22f2534ca691f4929fe28085030e9e0f7a53dcec302e23ef253bc6fb0dfe140a53acfc71b1e471a538c73f17f529be817816b1f1513c627a84f08943036c2504a6d94de29b48de83f52335099e13385f108a129be1fb8a6e94bf0d8c52f44a188be1282537c3f107f2468a536c3f307f6467a44ec5330a62020a31ac635113929a684381711d41299e089811128ce047a250c3ff094129965668af308ee2b72531cfa720a2059c751426583aa1a34132458f8abe163a530cc0703f62eba3a2c745180910a62148c3288eb11d4915402d8e6e1c4c016428d86c60a3252fc35d06ae2d1252ed2891261296ead2919094b33e94750817f229d295e35f95dd10ee16b252ac82d06763582527c6b5011529363058a4ba5a2015a51ec7411479017e3a4805e8d471a8c3058aee87470e8caba48e9814223a2524c35d16cd0a361ae8b7c819b1aec1464063819a018a523d26b0d7e23a2522c563110d290e90587f4947b1cdc3a18be2947749acb1a8906946b4244757816120a90b5e16b8d1691d3349447482ec946335ec1824a2d9dae45d40be8fc894573af48c9817f1f71289eac1846e87a31ae41e886352d6518de1018637200d28964b8876c94471cdc3a08c3c94431c743898c30885310a467d474598ce07ec5d646f38de64aa4a2044eba52e336a1f7c08312d6185217fc4a7078a1d1446788cd265a4d0cb6088c307de0bfc30190fb09d5287e5128cd084a70d6c34191e704a6286e46c87a523bd286638e9334942f1c7438d8c2a942b1ae48034a138e0e1dc226fd1712016137c8bb434d8d0a0d32508c9a5071d13b627686e281f71c7407d480d8e961ca4a7347ef901a1fba474c17d11d122b63a482b9115928367d7909102be4152505c14b2d05281e3d28d5e91433abc4509174923f1d8c1c747cb9b7636040b88d56813b02743e58e7302be38e23f7cf871cde059c81546ef8fde1bba2ccc59921051f8648f87e122e91fbe3f78e7d02e638fa502c4d9113605844534a01849a0b040e649fb86da14624f8c66d0ce61b6a4ecc6ff0e0a1dba4b6c96d22350ba6174930c93ab3a747d18167209523064609128939f228c50288a6863b0c7474a42678806099c25c49c78462077a4cac70b15620bda286c50d132914466188511184d2656635851519011eeeb3284ac8983265426087ba932b1304858496da19e095c752463d8c7a18ec041439f880a0e7a497d0691f9605a48bb48a588ce57a423747f9899a008cac74441888241623ddd0b70b0e42aa286c5110a1a31d238ac6591dd1156e2ac87bb0ab6000c497455b8ab21eec4848003001a1cdc04497570ab6259c0ad81592c3600acafc8ce319be0b04bbe87150c262f3c9438905061e2daa3ddc5590ff225b44b388a502b60564b0d81e30056107c160885d0a924ec449787050f764fa493547bb908a03543dd48a5932a03c44b6855903c6107c2a488a5125d26563fc896d02b60564b0d802b058221749d8884501aa24ac0c0817b1fbd25b68e785592b7d22667a6900f032a425a3fcc7f9113224feb4b81e29133156444c95bf22e522662ac87f906a256fc44c95452a2e20564df82f28ff305542ac87f9127e20540f1841f0a921c3425b91d72a8a238c0ae808d125520563fc855911c620548b9908f02f23aaa3fcc7f903c6107c2a484b724d626523fcc55902aa0d4493587f922e645bc2618fac927f24bc006808919ce4284614492f801a02242be8cd29213000c4e6481186c62042471c36306ae312245bc7750ee21ca4a7548a58e0a571c9f48327021d22860bc9090911b1c4cb06483d981607ec5d9482781620dc240ac46901fa03c48eb89cc90230d745c3435190220d7c1a84811970e0d6459d435186a231223fccce7240630a2264c4c91f8913868e4902309c246d23f5cf291fe20654839443b887605dc0bd8ed68fc3247c85a81731f91138e1ab84e28933107c24c47a98e3a1c6c38f8b6c8f1309241b793488eb34fa438391d68e4f10141ff83a48e4749ac42246eb995a2bdc66e8bd9129233d2349c6d90721106660a84191941189e1458370848f1c4ca1641ff848e07fa2fac66f051516fe39b95210eb1166e2aa85150c4d163e2ae8c828b07160c50f45598ab2163a2c8c8950ed9163e85a91c90b12473a2c6c0f12ec5160e2c890b10b1a42aa2acc5590b05161638f939a8b0742dc2c791ca8ab3160c2c290b0857b041425782bc8a8719b433986e089ef3404b5844dba0b23ed40b38eb88117513c05195ed011611b2251cfcb1db205c485b4433a0d23b640b38fca882b20f478b440b8e9e089a155c2ab1f1e39f40b3903486d33b2c7e0816720bd0c7618e89c71c4d0c7618e81671e0609b481e431d9f3609b477242ab85563e040b08e3e855705c40af8e62854b2c3c150c40f08161b8a0ffc1ff0515081639b8719116d0176001805d0e161bf4102874d0dd60da4bd1420586da0c8c02e870b0dfa1d34bd1957105ea33943b741d7808e0134237405d80ba0dd429985310706075c1ba820523da09e6af08822840b0dd41d0882283fb0a94155808283af0a8c153853b00921efa0e8c55f27a503ee38f8b6a80bb000c13c856b26ae01743b2876b0a661d3425794c3281a5b8c19b838f1a6e035c279405d8e9a) (q (ReplayFast.packedGroup 6 0x29dc259400b8cee1c242a4803500d200fc033894b001500fe01a803f00b5002e01a8d2700162ca4026804b009216dc022405b80162ca4026804b00921c0c38485b50b6e1e7c2a08767147228a45178a330c0e370c64c403f801600d4594804d0096012438187090b6e1e7c01f859d008b1d9c62c403f806a1c24381879f00d201b4005853f0b5900d601f8045006a28d412f80850216011401a800b05aa57b402d817085ab19c433582d484bf00fc1c1803f06fe02140858035001605c665783b500190216085803f006a002c33886770baa2f9420184670e061c2427f85b8807f011401f81470109042e022803500161c0c38482751b8a10046bd8508810b21bc022403f807e011401a800b0ce219ac36e80851b7e347470a8e191c1e1624680403f8b6a042c005803e8217002c2db85b50c8e2c8c0858365001619c42db85b50c8e19ac3708cc50cf2011433b87090aa232f4313410b801616dc2da8647008a19c4381866b0dc2294c03e87090e161bf4085839c808b01140b8825f15620e0c391404582e2097c2da85bb2bfe57b41c184390ce219ac36d8044887305c412f803500164a7c5f2425f806a097c00586710cd61b7470a8e190aee340212fc171006a002c3e5932b14a505c60b8825e876b38546df85891c1d0b5636d808484bf00d412f95ed1371097e338866b0dc2021600584f71c2a381c2c58dbe808b38640058c9d074e1c2c2da85b7187e0bdc16a8dd2807f16dc3238b21072100d62c080850b42167412f85d501ce0ed401f84951bda25ac5588045195e04fc01a405b8f821c8a01fc08510560ed201ac5d50016327401a85b700b6365c21c8cbf007e1d9c6e48d0f2d6a37421dac25f010a16840b8425f801602141da882b0cd619c436e849504be01f4437c6770e1252442a8482b8b3a19c433b87091af6365c2a88439197a52442389506876b02142d0800b0ce21c2c33583b5092a1b74590825f0df20e442b486770e120db459c8550876b16741da4085810a20ac59780850b3e26e2415d5711add0ed60058c9d074e29041da96b08f97002c33885b50cd616dc3708646876b002c2da85b719e620aa042c5690b5a02142fb8d6e810b239c2d68553001616d42db886f076a26545588385010a35cc5b78b6d16ea25345b943b58ce2002c2da866b0b6e1b843e586470769239e2d695a71add21be1c083830f9520ae00585b50b6e49b23e5c00b0ce216d433585b70dc2191c6c6476d8b4634f2391cdf11aba096c6e542d59be2361416a8dca876b1c8c574405d8a5a017201fc03f076a36a21a8c32306a11c8e64e83a70cd616ec11893fa808b1f2c6d38db6807f011401f8d648b73078c70a414984660bc2005c6770e12152444887030e121c2c37e8723166a002c39187030b6a16dc37e876d0ee2239c11c8149225a2c9c4d9400b8e461c0c37e85ad0ee2002c2dc866b0dfa344a005c6fd0e061dc43b687091a4e002c27f45b98b5a1c8c37e87030ee21db42db85b92b06551459d47cb827a04ec6d647238cee1c242a48003165e20ac2cf87cb0ce214b42ce89a90cd621bc39183c916722a0c36d89a702e235e2541c5350a6e1dac59e896b15052cf6338870b0b6a19ac2db94a30c961be41b64b398cee16ec2dc815b134120ae59c80030cee168437e87030ee21db43848551167a349c02c800b9056002a59ec6fd0e061dc43b685b70b72353cac18b3b8ece4fa41bd8381051a37aa59cc5ad0e0616d433585b70dfa1db43b888e70baa08e4896938f092e57146e381370ece1bf438187710bb202145014b35aae20e72597d6351add2c9e00c8b26965b0d8c9549212964319c43358b210db92ca6036806b04bd05c66df8d8502be05c46d295e31ab92c9e034810c964719c433586dd071e2c865f686e0963f17b43234b139d7a438412b91289623515c2794b0fab0618cc4af4593a312164c8c74ae58d9e550a543c695294e283c3714a49855e19d4337896b0c7a1b6c20297448b1b19d4337858c941b2a1c21648a191420bf4746907702c240f24e4c0e3056122867ee8e4d02c23f42391cd511a9236bc0be8d708307060c391443b86c6292220ac43b114105d620a8175139122ee88488bb202122be50688af15ca3e42585c07f01020ca23c5d2210f152c2684d8fb902be416a583c6fb0e0a558c3c54a978d0611320bcc17920c62a5c85649198dc6529437040dd81ba2464a2784f2960755ac69b4af98dc21b8c326c6b30c992a462db841f28a528d60718a7c93ab0df41ba859482c7058c51a417993aa397c0bc903093ab05940b78e788ba32a444ea43db87b617423cdc79b0a051d6e39b94f70eb52bde7da8171212d2b7656e91be95271d3454948978d6e07f4a5146a9912e1aa21fcc3f907e246b23f1c7e3214528b601880351f7d1886306926b28ce044c03f8a8082c7058c8c6903682c7058c3104183ad9206065168af7030606047214af79d5e05fc7d74af5abba0bb2577d139200a0bf487e48af915e05a481b42ed85da24e649c8e7f02fa3e42572c1631f092b7636291cc84e71abc1394ad59f723af40be916095a7436c89282571d6d2b2e337925495571ad44f986e095333ad4891825721b12a5e0b08ece952b0fb41f99198952715142814a91952205b40be8f78952338d40b48e5891d723ac0b4816d1c812a1e089969b0221) (ReplayFast.packedGroup 6 0x16669f483230e0e1c143ba840d12260304ab28599129a12722ccc41f242a21745084523aaaa0dcc3f743f591e6151c48141378922122c479813727aa04a62838944818359c401140938aa255542ca400b8efe16b42918495095e24ec2d685230efe1b5c2478495092e154c0aa95dd0a8e2694b3883b30c2e002c32f857f0e89002e38984730d1e479446788cd118e20ec43d91e32d4229ec00387370d822514b7e8677104635ec07b812915a21f8c0ae80c10b32024cb96800b07ea1fc230bc61718ea2eec609871d2b91185e24784730d1e185c356841306c61e9c37486ed104228823d3c68f06c61e0c467883b0f4d185e5e48cab18461c7430b49a58b5a123c53d84970c6e4bc44a2493b8c0a2a02481c8ff12051b5e2478495092e1764add893b00b21dd41ef86d90da316ecb3846378a8e16ec48186d10dae18da27bc57d09ed240e2dd83650da21b5c4b9838a8eff16b4291848f0efe1c22479c3650be51dfe42e877e8ff35514029477f94f6251231bc54715fa291a302cd7b0ff10a168dc828512c916362a8800b074a2174331858d02a5175697885ba8b6b5af4257951311e64852291c5230b5a12bc2da85d50c4218143fc45d58baa1816a8386768bab041425789bf0aa207d4336867308b22a1451885008b6b18dc29184af0b5a154c90a95dd0b6a188449c877f118e478c30285d503e11816257951314e20eb4b7c45d5822e07ec00088728b6b12bc90a95130ce218142ea88c723c616d2479c0f703da4b74481489f8e9a04143b882df15491fe6182855101c2555233bca7b03da251231bc5230b5a0164b5e83ff1af618dc254d507095207b418246378b5a18dc291467191e61f049ea85bb134a524231bc05907fe5af425784912a2648542ec890303d9148e2d6807f0b5a227c24885530e120554aee885d128a141c01380b709464b1431b836f0ce1009e248885d128a141c04687f9091604144798677004e03c45138153258a1d444ed82830a45260e4c18944913f16b4248848b0aa61764ae392152bba122c24885d92b8e485420f87750c0611cc42e8b2f16421a0c05b94c51272281c44f4b2f891612442ec95c7242a055420f885d1642278405b863716530db43774b238aa2179c0294a7b81b649d2384c709126527e653d909e80ff253424e807f024a27e44994b21891612442ec89e12ce21dd41fe93e92aca28462488a1102a61be43ee4a11a92203c433b924706e228424f0c775122649ac0a9898d0b7727841c843c18782189caa285ba962b0d941c6400b801652aa572c00b15c92a160058a848b1b002c2c64afd80165b6a278c00b09e12bde005976295d3002ca0648d38016234a573c00b2d952b6e00594ba92cb002c4b240eb801603aa175c00b05d5178e00585e2897f002c25f49eb801627aa46ac00b11a91076005841c872f002c1cb448580161212558c00b2b992a9600594c29507002cb714a5380165b924ebc00b13ad290600592fa9473002caeb4a2f8016572a4bec00b12f90f9600583e488b7002c22d4a2780165252231c00b08c5288e005952e9427002ca5c49b9801652f24d4c00b297d26560058f248cfb002c33e470f80161c3a32fd069216e128c93a8d7b0cbd262e31395dd0945253603b80db024a25124a5c6a12efa4ae209bcd7b0f820c7c09b49138eea0d949ea95d5072123fe18f8321136523ce18f83210fb9217e01f885f11851dfe3bf8d5f2795239e55c8ae703f62a92459c6a10d4e34e2437c66f0cea1b6a419c4510fc9008e011802908461922415c41b03e1201667d8d1718062e642be811b020e3dca3f6c41f2d011f2e1ad84830dce1bb4bb047c186ca243a3dcd6c70ddd1e7eb1a83c08ecf33f462e442985ae143c214473d98ba22cc650425d99062ef46348adb19362d5c15a825c8dd71bac39e88dd11b64de49a182971a16331c5fb803f1a5d1cf63ef8798824f002c0828d7b2dc6545c093807d0f711c8ea2780df01461b8c489828a8e2b2ee40fd8c108e171a849bf8d5e8d3f1ce434f4709aa8a12ca381c7152ccd1bf61d0800b01b223fa354cbd503f630ba05bcd7b022604449358077003e12dc90a80b68c0b07c49e586048d3f1a7cbbf46798cf23c540cc81971df119e65e390ae8cef0234a5b45d59abe175491846058e6e045c0fd8001280a3042220c6830d42110430286ed2ec22882338c6a10d060eb433897890906231c5cf91e3270919c61d692308cd7107cb5c44418d06110231bc57d00022de468a8cd915fa31fa313c3c105551816350835b144211022eac35b144116ee7ea8e5102c23f922dcc2ff02ae0ae4bb886170e3a32a217fcc3b1586308417f8c2e8b6f48745d545b589f64bb49778bfa8b172f2c5b3830f19a115c627d92e31791150644c944f087114c62bf857d1781146e2bf857d15bd13de2bf8cb4888348c424188c71446146a16dc44109ee0b6c81744f78326066478144418882425a259c3c106090f3e4f983ce88732bdc75c440180161514a0643fd8e02284a1e0d44f07810f3e5488a268783014c092969b024d0bfe17f8b14867315bc19c43b58a2a20ca180c2b506010e7648683fc85ab58fc479425f86121aa201ac5310069071e2b893c4838b1aec31b41718e7a181204dc5670135042e0e281c6810b1bfc1e7405b93161fb2022c72d100900fe2bd83c0806b))) (q (ReplayFast.packedGroup 6 0x3e021e0c19903263b7a186c52b0a5e25aa171c0930b3a094c297852b12d6150c37280af0ef212bc2a89571061a0b8c2dd948f04720d9415d8083277a58ac42442e386e203041c7838d2ce6523c17182df020a07d4a44430d92d6150c257855103da2b2c37286b72eda0c34b1a869501820a4439983c107ea1d3c6598919109a0a2a1fac509144e0f7cac289cb011a0a2a1e0c96b277a1474358836d0166276a1ddcacb05150d360a2804f0a7e307c20789f0866f13f423786b922610cbe4f8855084a702bc049825310ee4efc09493d506de1e7ca3392c4861b09249ea836f054e211c2dd8329254a0bfe115964c85670e2c666839084a7094c04980af0b3a21dc9df855312662514094957114ae49d43f6800902a20acc1a7839104fa0e2a159ca3d2426231c91f84a308820aca129c0af012621d412982ff10ee4efc094c12912650bfe15493d506de16f2129c0930b3a4efc0578553147a094c1b880b084bb065c84d42538a160aa4bb682530dc619fc389860322a9094e154976d0dc61a54301958107220d3c1298c751776304c92c8c8084a7094c5eb8c3119da1c6cae4425395f6313c5fa92591a1107164d487e4815f024c05785350a6e071429693bf128a24cca2795712bc24b1417683730b75092e1258093015e0cac2968001022e4efc1298cd902360f048078fe52ae20cec7b981732011094e2a9871d022e1d0cb9e41c586de0a9c4ee838d123e0e3c3b484008163465484d8197202102be04980af0e9602c41cb8b09258a23e42348769144d02c629693bf0e960dc40e289710d7624cc4a29671050602c4aba8600815f1de412580930b3a14b405785370a6a0a9c17f837101be0304898825328ce27ea129c371087a0c8c1a7825308de2194af089d92429094e1d087df04ba1c741298489182d0bfe1b893bf108e55c4af096710a8244c423789a684bb1f7cb7c40af8ef2024c17f825d0a5a0304898859d06e21fb405742ff871a0e3c191836c84bb0d3c4aa834c815f0dc412e87290496024c3bc80c12ce614b42ce80af06da0e443b586510bb619a433792690516513c1979176815f0974125869101260304b39852d0b3a154c19180af0ca22764336855102aa58d419789b1022e0bfc18693c0865f0cdc4d340af84ba1ca4049852d0b3a19043b08971072e0dc4060879f01d202bc4d58a530965097612580930a6e14d4296859d0ef24efc2a9825d06da0e441c6876b0bb20dc41a6832f0d7a022c358434d8ef2297a197c77906da154c197917684bb0304898895506460d3c1c7837104d21fb408280c1226259cc9df825d0ede1cd419789b1022e1a442dc432f869a1bb450b8157065d0d363488783118e48fc15989ef11350cde50295710fc90ace08b96010001097616386910ea62b8c3258761097202941088233072e1ff437b82f502720acc4df8155065e09741dd89f914d25654a9f432f8e3a1c6c50b8cd51486329a12ec783118e48fc1978ac313ee0002125c24b0c5e024c2ce85350a6e1b92125c0930a6e14d4296859d0aa625ac372854318a6180c3b2876b0ec20e3c1c889eb069e092c2dd836f06ca0cdc9a78c1f0d221ea43c188cf265a1e7c155851b0afa14c42bf88931961092e04985370a6a25ac2ce86e50ed60e443b089eb0c8a14b46298603071e1d9412581cb069e225412e86911596154c1b880c10d6e0a2c39180af13560bd452981cf069a0fd438d8cd50afa0aaa1fac783119e231c9bc923f0b8630ac9e88bd0869b1a4438e8783119e231c9bc923f0b860d342988626869b58045618c1d10be30da12ec8270a39092e3bc836c82a71a5431e86da826f1084785802a824f1a542328629271e18ec4cd4125a7a62d2a048c0910cf902de35481f0812715a4005407f8afe0d32013caf5115d002e2d6800b024a009c03f8137092e12bc093857f195a287c1fa80b70b162d9c08381530aa22c24291809282a702dc2bf8a7b0c6e4bc421d8fdf1de60cec32a41278b5a002c092802700fe049c09b8497095e054c05b824b0aa25554155424babba1bbc1b686ef067610e20a9c49707ea23fc94a95ed04961b4c366838f11a625146bd82ab01ee2bda09bd507095e19dc3028932824f16b42398ca119a2049c209857f18061d0c9f7884311b2029c0569207163a1e243b34127994233440f8857f19f6252c46e883b148901fe2d68027001604948f695dd00fe5e9c8f6848f08e6049c33880b705da0cec96241278832106c5fe84fb0d0a182c364407f8b5a47b4aee8553091e07c48f681551806049c3388c5d00fe24e447e4127994233ec05b84bb173101fe080873c804f16b40058125004e01fc8368127016e189c42e8a7b0cf2201430b8428824f0fd447f82d715c2287c1a787f511b623649a192070b6e58043b388b91865009e2d68491024a002c013857d19ba0b5c09b80b716fa1c2452381070e61009e2d68027016e262a013c5ad024a1c24aee8026824b16b4092874d27e2299c02c83ff0dae5af42da84a8824b16b40058125092e12542478985073a17641fe87752b8e56ec30186390d260f8cb6c858d0a8e049c1b6836f04ba41b43754127824e2c8a092c5ad001616640a99507024a044c83686170c4e57745944617a0da189caee86ef067615020a9c5ad0b32122c24885d90eea571c90a885d24d627840a9898d109d) (q (ReplayFast.packedGroup 6 0x22a212dc3230f8228d41c44121828235ec09082bf05e5014612d8f4300a23c6c0b98b271dd501460288f3b06f63d3a12dc0511e760e0478d825b00a23cec00c955d1dd6057c7a788831e11096e12d80511e76012417283730f7d0b9612d8f1b1c5a05dc7a1425b9c5a014479d8019062e3bac95082e705ca3cac12d8f42862f014479d838102fa3d0a028c051164e3bac0248eff0966012c1aa8661025e3cbc10b831680a3006c03582c709760b1c02844bb83be3caa259c0491dfe01347a984e51ec10146034801900a111c610b82fd1b0d05a6a278162816711c484181691ffe44d40d08f352252513c0598e9b1f4205f41bb912082d327fc89095b7209203bc0b48fa081df03bca5744a9881a12e2252d671066e55d2059c1a1033a3cd482495312b6a02cc414447188e23ffc0cb913488e344d40cc81931e6a412407b92dd011a06ac229c5bb02b911262248efc885706f40dd808287d71b642d743bf8ac21e12085c7b106763cfa02cc52d0e9a01649c086ff1a461dd408586e3092a125c2ec410b821614b402c8775046a1d349c086ff1a460c9c04989b3077d042e296810a80b314b4317864308560164b5e88bd07d603dc22944658e7e56ba1f5c52d07d6190c322862f127a16a44d6877688a725ec049442b8a5a1bd2085c10b12190efe3ba83850b5d0ea64c0854a86ab3cbc17e8efe85c3284c70b42c985aa2512139cd7b00a5098604985a8811300340448056849707ec48841cf877e1844a394119a7320e42085c0491fd103ee23884d108cd02461b3975680af042c57686af2bf231b4048841f00ae1ad411f80fb19ce15acadf83632432334c2be936f048e237446c800d0fd21e941318119052655dc66f40fb98da027c07d8c2914121a5ca0983670cfa2b9c5b585f306860d7475240578122338c02b857d19a64864bd3856b19c21cfc0858aed00065bf4526800c80af338c636810b15da57e4a0c88dd0fd2223c1258ce70006003411f809f0532015c13094cb0c06073c9648cde849756841b1870a812331b40858aed0d5e32942bf80ad08260244671847708a62104539409182162bb465280ad0afe02445b594130ad656fc7ae829d28aa2662048cc6d194a104c0858aed015a15fcafc824b19ce09cc46e809119c216cc87440918d2e32940858aed2bf21acc0488d6b21d109ce3cc93250e6e3384269800c849731b4209810b15da1abc1b095a10c321bcc46788c7001a21048f18457264a0ef416c8ce08217092c5b5827319ce31b430c88c723c6042c65293ef179d042e1258b6b04e6339c6368619118e478cadf856b01f630a412486bd243225f4669938519c60dbc3c48695289e337c085872e84e703ec6148367049603ec6148bcf16d6000c92193b1001a337c380830f10fa4c74671424b81f64f5461440fb865603ec6718bcf139a1a84001829f19cd03ee19589cd01f62dac082824b19c218bc3a593ac84971a9c125827301f62dac082874d0ede1dc4322863900ba0e5c444427381f60c8c5b5424b961a334a07dc0fb19ce0cac48440fbabee0adc16380fb06aa0ea2092c74d154900f6092824b190615a41258c83007a538c5a5403d8496320c5d882c919020c3c01e8c7f10fa31ec13992fe807b092c6418c6b17620b24640830f007a31849f788db10020b84139834f2ead00f61258c83007a000c640403d885600f423293d516951196252846518f51296215824b2486320a232cbb10496320c09282b5299e0c3c63f89250d2e4d62215c24b190604942b48c09024a0b2464087370496320c97f8c7b08562d2cb03881d0d8e1294900442b8496538c64142c98496000c64142738496320c2b48124807b2b3c1398c7f08562d2c1258c830006320439b803d1812490c6358c7b05925bf201ec737007910ae1258c832c060492139c24b190609cca098b4a84e704941258c8304e6302434b8e210c06303c9458c7a84e7092c64181250d2e0d9c215424b9762092c604835b0ffe1c74635424b88ca31fc5d88125138a092c14982a9055e0ab4567823f04aa318424782732ade32044b8898e84e704942328c7f176208fc12a8c6111ba4a4c4c3827284ab4a449f7424b88ca31fc5d8812504aa12a456786af047e092c239848f0da631842bf93ef21e202b4bc888dd03d231f4420945f17dd092e2548acf0d5e119463f82550d2a31ec38d869117621d0c371860304963204ab7939b069e0d7c5a582bb1209092e092846518fe2714486824b0b5512a62328c7f04aa1a5433493d506de1e24085944f162509562328c7f04aa2b3c234c7892eda179c5204255976204942328c7f271e31849f788dd25264de4356857f0d2211a411f97910c0643c49e68c7d03d242eca6c8c8118f652a412a961e88d304949c78c6127de237442080ad0d5a15fc37186dd08e61acc2298c7d0cca51aa232cbb1015231aa220c0930b4d049663c81dd0b1e320c2208125118e478c9e38bb0888331e40ee8c8308820d949068c0888830774641836318f2163c2b591730aee31e20eec00318f215dc0d890b709ce14348e540bd8e865c2a048c1dd012202f2198c6532a220cc221ed26504d510a63598aaf15e21b7220dc9b312d61b8220cc85b09dd10063fc87f687eb286c97743c1820a1d3419193e90ede14cc44a419183223e3c770819f1eed06461e08ee90322) (ReplayFast.packedGroup 6 0xe74371454f89a631dc16c957d078631bc38d854f175d0a4e5a482b706a65d8213bcacb06262942137d32d25261ad439f86a7047e07dc472889304ee09bc1de8603014e0a4c3d086de8ba3150c2a445c3895e4a142a8859d0a8516f639b95228b731acc319820327c516de12189188b6b1c6439b86568b6719d433780db132916660919557096e4852241c2a92eda1b8c32e89a2802f005c24143ad802e0eb2130c01704c110ae00b842a862f005c18b4441802e1102171c01705c50f0600b83c0826f005c09b4153802e054a093c017024d164e00b88968b23005c47f430d802e0c32060c0170181002e00b800a8837005c20d4253802e094a049c017012502be00b80ae8047005c011458f802e20522c6c01714910c4e00b83128af3005c31a455b802e22722a0c01714490fbe00b83ee8a47005c31e42bd802e0af228fc0170b21146e00b855a83fb005c0fe44e7802e276a262c0171101062e00b818a88e3005c3ee439d802e0e72224c01712190ebe00b83ae810b005c0424429802e198a210c0171259104600b88688817005c4f143c9802e225218ec01713b90c1e00b8410854f005c3724263802e17ca125c01713a5090e00b89b2847b005c4d54227802e268210dc0171339077e00b899683af005c4c94083802e4b52036c01712f101ae00b82a680d3005c4b94067802e25c2028c01712d5013600b89668093005c2104047802e258a015c0170c91007600b802a8037005c04140198bb2005e028801903ae005c273801b00d6168402680490a02271400e806d164e0ecc501856314e9006e0ef8017802e019c026801900d202843ed81d7008e577c02480510a02006c00e806d0afa28dc4e28a9114662c9c1d98a030ac6086c33c8133085213142b489f7147d086e2d0970080d3013402480510a0215f42bb8a288033086c034806d0036019c24e804d009201442808019002e011c4e289e9146e112423b8f55015a066c480905f16660dbc0ae421b80d2077e028854080d3013402480510a020f22028c06b00d2019c0df85a30b3e014400b80a1003a01b41d9842e821f25bc8e740518092011c4a2806900ce013402381bf0b4611bc24489ba8037014400d85650ace270a028c4e7008e01440358049021e16844a7410f89ce043c02c806b009a011c0ef859f273a12248e7857d13d1043e087806b06ee006c023804906c65b7a0efc04d09ce011c9ce804d00921404023848913d20f242a0410f821e139c0268047273a0f248ca410f89ce01ac00d804d008e01240368501273a56242d1848913ca15948c9406b808e01244a2404b8ea20f9200dc067002e077c00d800306ce0244a09931d01421bec37f804b0ad201ac03483290032043c033804d00da06fc3c980890eba16541c884c10686151c511404b86ce000c034806700d60ca42b481bf0715006e02381df0f12245c11e8a8b0e6e1abc026804b0036086c5f784710816089c3018a6b147e1c1c346936f11ba4de4a10895706ca241210dc067002e028402580470092086a11ec067002e028402381df0f120134025804905b2086e29189df013e388c72481a11d21077e0ef80030435077e0ef821b847a245c00b89b506ae090c00c815d02ae0c1c40f87e913be019c00b80a10096011c04f82631c3a09b472b41df847a504c03580690652006400b815d021e019c025801b008e012405081df04360d5c12588ef12360dc4491851f07060c72125d41300ce005c050821b06ae01ac034832900320574087804b008e01241b88aef0a360e0c18e824a8a37012c02488a10fdd086e03580690652006400b815d021e011c024895b135e248418783050ba20ddc10d423d80d2019c11e81bf008e006400b815d0092014a11ec0470552012c35b828b0cf619bc00c801702ba08f42bc85690f1508f6154804700961adc145866f271e08f4001851b13f915e64c489b503f62a2a2a0c04d009214c68e58819236d127e24f879483ab07543f54471809a012c3148bee825f04bc2384523922e29e40fb89888a37013416c8a790b6601644ef8a3f281223743fa43bb8d6e0eea21ed77d0e6e10f2273c06900ce011c02481bf12891396518893289a31d1c47244bb895e1d342bc448381fa23ec0ae44299e2606640cb8ef688271cdca8684fa848b426c82d8193232903ee12280fa875b04144d5870e86b315dc992427186b2134413895a916e60eb45c68b55077220fa1acc27116860d5c1d68359173209c44a8856901820ee45c68b7316aa0eac00681b10aee427c8b2837722f90eb65aa827116860d645cc92ff0ad200344788b3086b312ec1388b43259a0d6421883ad03e21a0c350848286b32d942bf8b5506b207c493e88d90f4a5a9c5b9435996ca0d645aa84130d1e1ab42bf827116864b3427290bf153a090c2148b910b6647a4992442984861ab43a785f908521eb433344e589760d645aa8b65259a25442728b91160a1acc319841b085614bc17185a889cb1ab42bf8271168616ccbcc932486b32d945bd8b5504e22d0c3fa88d9240e13941ac96be89cb09c45a187f511ba1ab4bc544d18afa15fc5bd921916c912ee0068271241a2d0a218c41f0a3a1ad4558938e80c710c403144b38b26426a200c0d714f90d5602e889e862f1a5c4eb42e7933210020c8c0531af60642170c2e109f24efa172c3650576))))) (q (q (q (ReplayFast.packedGroup 6 0x22648c5955b2282063c0b38221042e449c882827b2bc1063e1fb83ed230e200c8c14167808207dc87a41619fba05dc80280f1201e066477a808d02ba0d9493540dd8bee02760448003013a56cc2b59056813b059c06e809d1af6426c0c781611c99059e06e8089000607cc6bd8141037e035cad981670ad646420f9c4f301ae29f40f984da83ef046c98a40dd81ba513c16d4167833e3b940b38e2683e706747b68167289e39320eac15b003906567298e2d032a39fa0e8c4b70039073e2d0809282f716ac72395dd0fed05161f88062824b3f2c0be8ed88233157499340bf8c0e182c626407f8ea609d2032c07f1572486403f8ab9017e2b2403296f5157d019603f8ab900ca1a9c16240658aa606c40328577298e2aea03fcabb00ca01fc55f859b156d01fe03f80bf159215a405f8ac92e42041454792ff15822aec79c8ab680ff02fc56481450ad201fc08c80bf159205ec46e812482f701945628ac30c161cdc3a9932d111e4bfc56086470d02474435185c1157505160328ac500fe2b0c3058119157e15cc21e8aba80ff0464032807f157e35b446e883b157e4c6c55b407f8e9e049446e8119158a02fc5648569254e2adc339807e824b04642de80648233046455c80bf2dea2b2208cc065158a2afc08c860b15761c5c28a841282330b1455c40bf957602fc562806504a22ada05fc0bf157e12bc03287370e262adc18888c723c6548c55c851d242e4854a9882e2817f02fc46c87a503e62aea05fc0651ada2ae4bd38359158501965638003159202fc55d8125158a01642248abd04a62adc25385610232123c19980650bb60b345604119957604945628059157a129c0018ac91cea2a8421f83710a160462092c0031592477c46391e325de2a8208cc05908920e7403240bf958e2afc5508abb00062b242bb887311b21e940f940bdac86155c71540bb82b6089a03ac853263229ba038c57724c5019612985ae802b0194566807118ea00549ea8a60802b2ebc0388c750e6e00543508293180e2d24187887d09f631bc46c924300e901c60018c7700ca2b3400a86a100e24f5405d8c0680e32d240018c770e3e01c400a40bb853e2eba032c015017a31dc0328b490e3e01c65d78361257d019603880bf18ea005405e8c770d0602ec3018269023201946034119820a1d2c191877305760b941f281c3142a17fc27883a2817f005405e8c770e262ebc1b192be817b02ec00a86a1000631d439b861318de02f49218293180d02f605d8015000631d430994f918dd02ee00a8baf14964bda03ac7a5007631da038cc71002a1a8411f8299175e07dc8f892f6802b2ebc038800318ea31cca098b490d2e005463881fb056a0c3c603924308d231bc47b8acc80e30054638807518ea1ce405e8acd00e25bf446d9369175e07ec0fb8301180e44245a49655276901c603a8c7518ee0054638811918be073c05e8acd2ade236c43d88dd265a210494986ab18e601c44de89c1015a04942bf803d23ba1c4c39c8581028a02cc37186030b7e1d5c947813d05f202fc06980bb1ead05161be830d05c616ba092c0ad0d5615f41e288c308aa115c30184730cca4f5c371411980ea31d405e8acd2ade2374038801518e231cc247826f175d02f65d7807518ea31dc00a8c710d4e07ec60393d50b6a2d2203acc7300e231dc00a8c7100b2112463580af00ea301c5d786a70b8e237499680bd159a0dbc1ce8482817b31cc02c8c6b002a31c444989490c06317c24785da80eb2ebc00a8c7100e231cc02c8c6b0afa4c9446c920727a231da038c07518ee02f40a2836f159a31cc5d7801518e20b3c30181f700ae4f1c46c87a511ba4a4c35392112f2208fc5a48c5f020a0d9415d832304de04943ba8119091a01c20a2c057175e4f1c46c87a524222d241b2832304b60e2a05ecc0700ae483463b407580ae00546388c7718ea15dc99288d90f4a352a00acc7302f600545828b4900ea015c0a28acd0b7210acbd38c5f0afe02f4121852f04c102f615494d918de02f463a86b305ba1a345d78c7706be22320a2c0bd18ea1cdc0a28c6f03a2180c0ea97a718bd07562bf879911ba4de4a1041d1817a31d439b942303a1051605e8c750e6e0ebc31481d080eb02f463a8737002a2d240a28acd00ea31bc314970703a317e462f4145828a15dc05e8c750e3219fc34b8c7706be58345d74145817a31d42348a6080eb15dc2c08b49283223749bc80750aee506446c87a503a231da03ac01516921a5c1e986032841005605e8c75028a31dc6358b49002a015c2868205175d005605e8c75169201d462f848f29fe31bc1af9211119a200400a8bae80eb01d43fa414598d602f434b857d05b201cc0dd8145091e317c3568b0d180e02442ce8092828b1a5c03981bb16921acc16e94ff0b5a5db48408a2f18de05140ea407380e61acc1f78079083501ce359849500e50b666358c7500ae09d613a833882f731cc0bd941318ed05ee05e8c7514c205ec3a7810505762a920bdcc6b017a31d45d781fb180e0d9434881fb180e15f439d8713111a500c2a9804d02aa05ecad840bd8a9e301c2698c7705b242ec3178baf2afa0f0c63786890e3607a431182e516920d7c2ec80bd159a0aa427687888bb32ebc22480af0bb22b3411f85db091e43c462f45db88921b8c2d782af055a019a2ecc36f0552) (q (ReplayFast.packedGroup 6 0xd944aa4019896a0e92002c00500c20abc15680190092224205dca551089011e02380ba823f5a5c1d440d18666049a062c59d039d026e1c48061071500be1b0809a800b018400282af005e4efc1548128805f018415782ad00320124002851b0eea0dd436786d90daa160c242802f1ac10126033809307d61dd200cc2af0032190c024886f13e20c9c1bc837f018a54f41a283490e021c1c38680fd0a3e3bbc0ea40c586460dfc0954049864e0dfc00282ad000601841218421006715ac28d4005855a0abc00183c10e9a156c024837f06f20064193851f0e0200141ff877b004e297c9788346800b1d3415782ad0ab60124193851f0e020aa400c8b05000a190c1bc837f1fda0f04412805909ae000c030886f068a12cc3a9835122b2422c8ad90cf21fa457c09d80d10066087c02196c280930ab4157855b0e9a3fb41e082a900c21dd4add86cf0daa012408f838b0eea5e0c1fe8825018a0cfc57e81cd008d0316062838a823f000c030804907160abc1e0836d063a012615782ad0ab61dd41e495bb05525e0c32183fd0e9a3fb41e088251162047c1b8830715ca07340248f328257000c0a941258aee049208ec35706c62eaa04bc5270f6d018604b80e314fa0182050d5b702c101861c1837d00c2037c08e40978256028422489c906fa028400181bb012e044c1c180e3070a08dc3ba816702ee054a050c097070604f41be8383014206ec04b811301c605de0d981808143028404b8383027b20dc0a940a1831a0df41c181770b3e168409e81e5042e0b0c4bd812b01c612b40dd8097022654d405080dc842f04ac1c1837d2a7a18ac07184ad0e1e0d1c1a295b70cea19ec4378a770bf611b42f283e2831b0df41c180e3025612b4a9e813d0b3e16840dd809702260e1437d8707068a429c33786750cf61e342368027087615fc0c641e58b3e0e0c1be82170e0e0d1c0f295b70a01085e1be838302ee167c27f81e5a8ae0e0c2cf809703de079401341778e1a15141a3413d81c608dc0dd895f02ee167c2d0809702260e141be91451f72463c8bf9185231204f42638395053646520edd145231e1d548cb41b3ab4e06ca0b0c347058625ea0a9ca5f004d047675e817d1f7104360cf8f4e812f04ac0dd8383070a0df409080972bc25244af180dd81ba05840be8eb91c4e06847264097820a06ec1c180e3070a04342248051055a125408e852302a6049c2c6959913e2516413f809703b600aa086c37d070a0e0c09581bb01c6048427980b5003e04343f382b0825f1c34383879b121504ae0978383042e0df4b16812b28b20d5c1b192291829087631f8774842f04bc15181bb07060e14930811c825f04bc2b481bb0706044c0f9d459030104be09580e3054606ec097895f08220e0c52f93b125fa56dc383870d0a0a0796146818f8afa14c2097c2a30706038c1c2837d0256297ca9e93b125fa429cadb87010e0e1c3416196c90a8204bc281828d0afa06368a9929505a609c2097c0e302ce092a095c383004d0476444810d004a57fc128410986ae0d8c62d40fb88c225942d9845a81df1d3402e877081db103c25c40c98522079497f836c818742dc0648ed8804f009c03080c321210186149944f004e3abc065912106fa4582013c293004e160410e917122ee161c8b6806107ce0fb411295d280c308748b8802722ee161c8b680db0b12424407784df0b02402c12d8faf025600c402080612dda10146f0811d2ba655f41c987a308862c648b54061843a45c401391770b0e45b42f38589212203bc26f8581201604bc221845f08c245ac280806107960f1c48a85df072645a407d8a0f042e1a5413d905480c3087407784df22e2402c12d8faf01da04ac0188041106220bc3de886102121494030913b062a1e8a097c0ef201656d4137411d880a08440c6814d0035009e10e80ef09be03bc0138061056624aa030c2b3053d009e013821d22e203bc805825b1f5e03b40958031008244ec09790ff00c20be498a84c30c1245848ba809322ee5b7c0ce80d70506141c82a4061a27608748b880ef2016096c7d7812b031a45a4b76852110c2218c3e187bd0cc20c2ca5a4027843a45c4077900b04b63ebc076812b00c20fdc1f983fb07da07cc8b6916922f245ac01383132276063c08e87c90f8a205c3de83b7274227b428b8318831f03bc80582fd031e43fa159c37b22c1087610e819301de096c2cf96df289e0602149c0ef2dbd064e077829303250a7e12d944f05d90a4e0778d3701ae5b7a13dd5b52a6211844b2916084b703bc805825b042e415213ac5a1229909be0ce905484b717dc10ec0ef0327402c848819722ed030e06480c31d5d03be077909122ee5bbc0c9905525e20aca077c0ef22ee096c7a1819f0439096e7d7944f11da0872112c45f22d50876adb9054831b44ec10e818d21a9085e0ce91768187030ca278f42831b44ec10b822521fe06348bc4251857e0bc20fbc5cd015507ce1f683f322d60e6c8b441c9863e581417841af8e961d3c29f418f87361174a4b95850be2072422c867c82ef08dc04141678b3e34da0b0cfb51eda068477240dda2ba40140d08f3c805f35ec06e802f013b02740b0819703323934a278ef482c32264a278eb8813b425c7ee8e730342513c788402f81ba35ec04e875302c255c484d802f035e06b40bb819722ba) (ReplayFast.packedGroup 6 0x52e5278ed8827f04fc5da868f0ace091a09fcbb50d1e15fc2be8bc517ba5e9c90c8bd117e2154c0e940e791b21e946a240e186ba50a2024c01d00da012422084c1011101b600282a105760074565834b0dc6150c082957105e60544ac084f1183e1be400d93d5053a2122019c233003500769ea801d05760b5497c803305e601b44c1834b296219ec015406d80c20dec13b9282806700cc03e949104c500ce019814704864532019d3d5006646e400e82c88067041498e801d0296124c247848d00da006c0a3803280db0aec03640db86420c7c00d406da656072200ec13f003a01b407280e101b6039c15d834b03da0654013406d857600741a5806d063e07240a4c5f7121d01b609f82bb003a0d2c0f6814b00360ffc280401d827e0aec082867b049e0934036814901ce08d42c6801b03c21c9c17882f7003a0de407893dc82930aec33a866f027e06fc13f829301ca0dec00d814914a10a4e15d813f052607241214293837e041498e83430cf6153213fc40d0db908c604992a6837f04fc0df8243229a0e320dfc13f00f20e1c0df85910135070e07882d104620bca09fc3210136070c12485b306860c843e0813f028e014a0e1c2bb27aa09fc0e1832105e109fe15d827f0696052c19087c1028e1a4c2dd9043097e140213fc2bb06964bc409f890e84f7023426685008067123c019414b8576052c8eb82bb02960bcc0a882f70462102a0a5c14b04f6102c15d9395039109ee9ca8048846b08d4294416982d2014a13acd7b085908aeb0d83dc840f58d4251414d829a003a0c1c3e501820eb20c0c061016505be22584471e8d05ae0b7816b1c85037633485f4801f037400741139146229c0be80268143543c023400fa8b2044c06b8381001e0dec0138a5f014213ca089c183001e0e041bd811281bb0e041bd95a7030254c4b6495b701b9044e52f80a10f7613ca007c38100c2000c5858329254a08ac11c8113004e081c00789cf04c6138a007d26104ea12743c8878f001e1becaaf4207aeae09d4153400f94be01840d584e30c8e273c4758275001e1e5a0c1c381004d06061bd80610302092413d8329040e060c143427b80f20bfa0c0c29100c20dec4e3818127da4a940018a5f12d90606b64802714be15a40c0420bab6a0234b6e9216840f01841bd83290006035c10582072c9a09240a9420b8652000c0c18152840f0ca400192fd02a5060e030837b2a7a081c105824925fa0334ada80d707a2006a091c1f100024a52047c13d20d901d62fb95bc80b7009c751817d1f4d01560f8811700aa493c5c782cf15350146b3386591dba065c3814005800a023c156805b029610740288421081e27c42a4405b80b6023c030890680b70abc02d83752bc6023c030800500ea052c18d405b81be0014030808f00b655c442a4005811e001403085a90305023e03082a9055e023c6bd8128811f023c03082a92bc65784091837505d9048e0308822811f018404780531af6018404782db06ea22ba047c12305520abc05a83a10042007c04783170ad5048e03082a9055e024c186827b06ea09fc091805301aa02d4505859482470abc6bd81231bd2275213fc27b06ea0184049830d04a60aa4af195e12ae21bbc28e883720d909ee0308093061a094c2ce8005055209ecaf195e12ae214742b4906d087109ee16d8847069a0e82137c005071d099606c822884b7006c18f87c083675164a7192890366060210fc21f2e0109462178014844b0dec941421f8986567210bcbcb2b5e2ad20fed673076610142d2413d8ace159400a40238006167c057859d0a6a14dc02c8023042e41b40fe8937083e219406c95e1043604f2011c0590b3e167429a86e32b0218bc10b80af00b241b400883e10da2008a10bc5370b3a085c2cf853500b21e7c37782ab0a8a10e419d836d01820dd4153876107920dc437883ac842f0e5ca48841d0ec20cba069c0d301963b320f2c2530b5506560ca8259016507561de84d083330ae43a18330831b16bc0c1c559011105d6a71800f035605d400781ab120e003c0d5897f29c649aa0bad635141904ce1b3800f036206aca718003011216a40d59467014a17bc0c181752aae16ac09985e7011a5aa20bac1ab254e486479881751c8d060e0d585ab1c8e036c0bac19902e90296b1a80a5250a21da064c2412c0e1ebc132400fa9c6003c1b3804d2c6a060a007c1d50006538c064856325fe063428581e5001e2db4615938719d5003e62b8b71001e30ba0f2cc3104e2003c676418d83aa158c2ae8057031a538c9449459106e06ce1bb8a2a831b07542b192ff2b52157402b818d0b5d032600181d525fe1a5c04881b32b520ee421a94e303aa5d5c04892ff00061a5c0d997210dfe158c2ae8057086256a41dc81e500c20ddc0dd8073042e0a3c65b8ad914f6032404f8a991d66389c9888eb8842f1a5c0ea85630aba5c8402b92ff000602440d986ff086256a41dc85a503cb10d403095690ba107560ea90b503ca0264a718a5c83cb538c85a96c903aa02640c090b506ee464a0eac4cf2169073e03d807901ca038c57c41b3abda037c05297230dc601ec03c864c831b57b4507843482ef53acb6c86e282cf2a548d283e92361054e1b6815282c32d9c2328b92827b27642a8413b818a1522095d105224e09b47a6412788e618bc3714049800a))) (q (ReplayFast.packedGroup 6 0x251437e808d24ea0a743f284510d7606bc57e818302a5031e01d96bd095e48549428551018a19b406380930a56212c07c868b0dfa014a07cc6c101f2279c18240f9a8ce0e5c082874f12d1031e25785510cda1b04942921500765af42cf88cb14ee140426e80c500c226c4462819d09b102e61318377063900ee25780bf0aa219cc336803b15ce28c201dc0b90d82031c2a98569095e02fc90a8551084a03146bd897b028255fc03080f9139e180c01d80fd0e5611dcbc480a90e221c4c5418caa81fb35ec36080c70ad2031405f84af242a02e42a884252afe25ec07c8061139e180c01d874301fa32b48f385dd11ba0dec9bc8a63052e331c25d8a1f0f82162a01dc03b179603f62bf847706d100ee3958477177e5a9c0da88c70076478c25d8570817312bc05f92150aa210946bd80b901fa2eb205cc6c1018e00542a98569095e02fc90a8551084a35ec05c8c6901fb15fc958957f0865031e90c92852b6e526c22281ec817f56dca4d826081235a5c2d3953109f901a607882f480cb267c85480c71e31013602680690006032441e85770362206c46f87ab002a18242e28596809b01a40268003019224a408180910d521a5c05f88db26d221ec07e81fb166e526410286030a22235c1e9806506022b0a07ec0c9017e23649038b9d2c0e2c9205fc577103502460648069125218242aa857723de15dc064886b23c6206a034c04d01921cdc001832b06ce490c044826302aa01a404880bf090215dc08c921f261d02fe0648003009a0cac921808906ce098c0aa806901221a8400a85c51239024608b80bf16a603f400a406986ce0134001826324d64bac9218697000a02442a38069254a05344744069813616ec03481cf26564a7c35a849b15f102fe08b80010aba06c49e3841711b6237c43d87ab0fae05c42cb81a30eaa142c28a9439022a32a467584af07b64ad40c2404d80060324a09836b017e0cac9ea80890202045c000881b11be1eac3eb804d0aba06c409385970d5e1454579412780060224a09836b27aa041419580010192206c46f87d7009a15743d588dd265a0aec0d893b9298e165c2858cd904c607d40aa81850346045428081d515e50136195800100060224064873715ae1abc0d88127009a0554ad7921b18ca48640ee41278192154ca6380148203032405f8003011204141b582bb0d42040c00a84fb0c12171438b88db18ae1d6c20988510612180c305890f02020e6416581dd074e07d458b8c8e8207000c04480c90aee040a05fc0c900060224a0981050e6e049c2e286090266052c0ca80bf076a10f4bbe8fd90c16236c6068ac30d322164bd38150817f0324a0980030112049c099814b174e02fca6a8c3a817f032439b94130006171430481952f4e02fc44541958a26127c35086ad1841054606481dd076a30ea05fc0c928260dac39b932511b621ec1359261017d052e0018577011104ce00180890aee03240fd80032826049c30485c50112045c0648105058e1a841da843d2efa3f64a63895d12c2187c30e88db002606e40db86990f661d7a093c0b7002a02242bb808902071204bbe88df0f56046207ec6090409032607e81ef01fa0324001813f182503f6001810304e20d7400680c9024e30c460980fd0182041c79c81b128c6313c3e787cd0d321cb4b29883b10a20a4498d880b184647b461e412786ce009a081c003001a03241b5941329f2538c0f88553020621b401381270aee3b62093c2590166018403841039862304c627809f09021c841d58295107220d4433885123c653342658ac3187a5e9c5d493ef18450326081800306ae05d406494f904e215a40ab960724ee0032064c10302ea154c04f83570482000c0938271056e15a4006832d06ae0324676412786ae049a081c241000600541ab8103192604cc09382708267041c2354103800653e497f82710aa615a415b810702060032093c36b004d0326064827081fb30c42aa8c1281c3080c143407f81fa070a02cc287043212a4174401380762fcc0098be700b22fdc03f8bdd0aee504c59586210bae2f4202cc36301c22f9c5e89483118e478c03f8bdd0aee4c944ba805880ff01fc5fb81330abe15bc3a0812727762fd2093c07f17ee04cc093920d1745049e03f8bf706c600ec5f9813300fe2fdc002855f0ade1d040138365165614e438f86a727562fc4093934480ff000c5fa81330b02135c03f413397ce038601d801317e500ee09980e1165600ec5d182b70d420d4c10981570bfa2f742bb857f17ce5bd45e2413381c200ec5d186a117ee13543e540e18d4203845fb84d50f962e8c099871d17a103860018bf52c062f9c2bb814a807700ec5f38b2b0aee03845fb800317ea052e5da83b517a103862bb81b10d421a0c38f83610abe547417d844d0e7e2f7423d805880772cac07088d90f4a052c01d8bf682972ed409fc56902e9038607081ef17ed0386595803b270a233c4688bdd10761f442578bd1176a04f404f888701c252745e24133827e231c8f193d5155a04cc0a58be727fe55bc5fa414ba7aa310c556413397ba04ccb8e8be6827f0c445da413397ba580c5fb84d5270a23643d28a1917a101665f897a71789004e0998bf500b22f742be8bb50026052c5fb4133827e2fdc2b4975702662ed20a5cbdd06c6027c0a58bc50fea23643d283bf17a1) (q (ReplayFast.packedGroup 6 0x24c336867300c21b840148109004d00a601d9285018a12bc2a886730cda011404980610dc20ddc01496bd013900a625792850aa2011404983770bc6004e6bd85dc801701140f78013250a0c7413183770015004e022826100260564022897b0201004e0ac81ef008a002ca5780bf037a06ec28080130f82096c1b283cd08520892009c045017e1404b5e81ef001606ec0de80612b4e0314195803b029a0154201814300da2b2c014804707aa004c013843b0afe14f2009c0bf008a07bc00581bb0a0200ec19580c500c25af40a68055080606f425c806d159600a402383d52b6a1e2453b957d028635a430184af0a061cd40d58155067600bc45d81ef002615fc10b8bbf036a2eb2017c7f3025622ec5518a8d042e2a9c017801280db01140f7800b037a06ec05f850100760cac06280612d7a053402a81432b4e000429e80638676465202ac6e3024500a60149471095e140c28096bd037606f453f842b00aa018c15384b902860732031cb1f024501561d781d90246099c0e64045807612bc296852b008a0cac0f780550e9e0e5c1f280c3017e05640ad850913960b04552873300c601b406294ff00f1018e030842b029a18b410081d904750156022803b00aa098c061836528cd015604c84f90df60114195852f0a5614b401d84af2ae2056403192a72432092c3368673109601b42d180612b6a569c0de842b04b605342a181ff2a72000402a8a5880db16acaee80950002391a031d571008a00ec062859f00c60d94039807880c7167c02280c52ae20264383803b00c601b40394099808a14ac296803b095e0e5c1f280c302b602645748aa5002e0d04b0d809b0b3e4a9410d838c81870cac25792850aa20c7413180c50b3e19b433983750a862b9c00082aa813314b402281ef0e6612bc1cb852f0076026490b80d10b3e01e61958078813312bc05f8509008a0f941cb832b0a5600ec1ef961b018a167c03980798002081a039c52f0a560c34153948f0b75018e19580010f710116060852f0a5614b42578079008a0c342e180bf0a1201cc1ef920101a21474399808d00c501ce022830d0b8602fc03c852f0a5614b403994d90cda1a5c39992a72c6a289c55280c50b3e0574153808d0c6603a40974045818259cc296803b022e02dc0f881fb0e2a000402297a718424fbc46c87a52d4e04fc62d4045958601149924079818259cc296803b0e6a1d3c03c8099022e02dc0f881fb0e2a2b0c00086a70f3a011656181f111ba23649bc87a525465a9c02240998a5e14ac1868099254e03142cf82a71e8a0e449d78592813319b433985432646106c3b682390d2501e627a874f0e6a0304b39852f0a5614b401d834f0132030c1b88375018e00442e186b70b6e01e493a80d9018a4a9c33d8d9126450366153822d0775031e08b80b703e207ec38a8ac300021a9c3ce88dd11b24de43d292a3077e0116626804518b5030e296803b013a0c341c785a30b3e150c953409d822e07c40fd800123290266623838106e613e4962838106e6026404e4095892a125c95386730cf619b4b0d9219095e04042978243018602543838615051e1422061c6730cf6025499184a913a102560c58229045e21e438381cc808707c432781da808301acaf0403b81f214ac36080950cda4a9c06280c700765af402080d90186010a06cc66d0cd25e9c4f9959b08ce191c04680f309ea1724031c0171549010e36080950cda4a9c07c859f00765af406380412c6a55c4297852b0cd215a4176804300c617242e580d9275e11442dd81530182139a06cc4af035e0af4574836c80c71ccc3238ed103ea06bc30083d9002d010e04689448083031cb1a80c7012a19b407c9571254e167c297852b018a19a401d858109ae03f4061844313e6566c020853b04ca201c80d8e5320263fec7f3821107f2010c09680628187031c04a866d01f24a9c2cf803b24f62512020c66913e6566c66680d90a76099410d8211027222ec02086611f71010602087c704ba470c0619595235503f606380950cda03e4ab892a70b3e03143f240f9812a19b495380c50ad2031c01d96bd095e160426b88cb0a0251c4049957d2b4e17dc07c8061118a010453688070166238445188c501a62b7409884c7002a0be41118d7c81f317dcad381ab2afa0ef4334866f02aa1b04201864f04ce443437c8233016607340a9815902b604dcada80dd01f20a6453289f481f3046407c810704e2204c38b869f110a1e9407e8161153d03e672182571f310256063803b2d7a1b0425780f92b4e02544658a770a06140408080c50bee55f4b258b1f020617dc6be8cf302321b140c041199f86468426391be820700543cb91cd1f9a131c8d64095812a031c07c803b0b3e4864ada8952812b031c07c95a700761b042a992192c3607f4080892704a200ec2a99219020203e436089270a5e14ac06385f72b6a4a9c04a86730cf6586cad396bd0ac6018400b81bd0856251c076823305160734023874506e215fc52d4101ac36486425788cb0a020a3c2d240fd827a48c207cc0c704c255c407c80c52bba241a07cc03b01f2513c4a240f981f2031c2d585470ad20984ab8803b2d7a251404684af2f4e0bb407e846307aa13d419f83ad02a503f636087ed114a578441940f9818e16ac2a3856904c214bc295803b2d7a55c436084af05da) (ReplayFast.packedGroup 6 0x1762968230806b0dd4030805d02c600d413988ae80bb0dd4030805d01be0bb202ec061199a35ec4a2403584fa0352017c09b021e0e3a007c1230e9a51fc01a805d0a66026c007802e82b3545c21b4157809a05c4076893f239d03d69f6809a803f17dca57801f01ea4854b984135ab5a060a08fc85d126a4852077c701071e0ff407780be821f00541ba8061048a21740584015802a0dd403080b0802b12bc1ba8061002a15448f684251b120b6a00ac0150112018400281ed29361f4c2604015895e0dfc1ba806104de1d3402e80ef09fe1dd43948403046e192cbd385cf002903ae05f806700ba2c0a072c66f0cd20a2205fd46500cf06f4072806704221d4c087859f012a00a42d1806101b6053c0599151023e21c405f89b70eca08cc88880eb21d60704811829903f1047e06d859f22a207347e481350062168c8e091cf0a6a160445a91b5045656a408f820b066d039601481cd021e167c2d1858100c2036c0a7853f0012103c20388710166473c8e091511f9246d4516822101c9043e04a81bd0b3e168c01481cd2b52070c1058337094a1afc0fe813d085e1224074409580520252072c135116902562cf81cd01ca043c2cf80610b46073407280952c360cac0ac8157008d056637189470001055e0de814f081e12e4215814184662802072c0e506ee06f435f944f03a503962cf814081b703942cf81bd0702053406d852b028307340f940e587020dec0c9814f282a02cc69882591d79038e07280e2827f00140dd8b0f0dc504b6191814c81c7038c06b8aaa824f026c0a6838c82470c8c1b2809a822310ac130410781da4862060c35b033100ce3ba8825043a00ca00ac0df018203b408286fb00c20dfc26088b700ae06044bb926b002903060308260816b1b8c0fb86e0814b0304ac187ec80f316c403c40998b0206ac0268596808b026414c8045047e1a9414c868706c6049c97b825511ba0504949888f2d4a411c365812d014e11ccb48409982460fd4559408b86ea02ca022c027016601841ba8279048900ee08282e0801b003409f84f7008a044461e84eb15fd003609f800d03e21a0c01d80a50e3a336a01dc363027d003609f8363027e00343128c3c801b04fc01d81ab016a003412980990b520b9ca68817a807700ec08880b5001a00f409f8107011630f2083c36f0f120c7453d95b503c9022e09f856702ae062201dc0b5001a04fc57f808b196a07443ea8c3d013e00ec12982e6813f51549d383771e81022e05a800d027e1ad424780051556079401e85430dc6022c06b81bb08ce050c04f853d06ee3ae205ac1db027d02462bb946e808b04fc02280912d2e02a605c8252812301140769696808b04fc66d8565083e0564048800d016a485c25a80a903ae1ad4527867d007a011434a809f1d82342205ac13f19b6159404880ec815304fc0888aff03e2590c46391e3188502460aa8cdb083e044409f8091020e00f439a81872e0a1e62048c15b19b604442a280a9091e1ad449b809110ee02d2054c13f03e202a45f14107827e0f942a48271007a0d8430c810704a623440d58a1c830f04fc3828577083e485400685490aa6031466d82530e3a54c428e846d03e21ae44fb8d0e822304fc0ee824903ea07bc2bb897d063a003433f815502b2336c9ea856504e204441b09347020e23443e881870356094c7d941db8abe2cb40ed41f586de07720f7c6bd007a022c98341dd987a04fc23c8cda83b74f1c5f141d98b4a138424a83e283ab049c0968123129205020e9cb1105b5034604f80d083a32bfc0568cb483433d440d09012839b07340de9248839b29f420e859f0399073e834902703363d820e6c1472922152a0e4c3230135070e04a9459085906fe8348fd703423c2204ac095126106e612c8ed8836f03e415c8102811f07441d640038006023a0a9c00302a50476001811c836b000c41541b3800641b20d7c003116506560018474831b000c16b418b800610ea0c2c0030519060600195be82ff000c4714179800620420bac003189505c600197a282df000c98f416b80062eaa0b0c003153d05460018b008297000c61241418006334209fc0031a2d04de0018d288267000c5cb413180063122097c0031a0504b60018d3a824f000c601412380062c72085c003198104260018d148207000c6004101800634ca07ec003199d03ee0018b1a81f3000c62d40f3800634e2076c0030ad503a60018c6881b3000c64f40d180062ef2064c0030d35031e0018cf88187000c39940bf829e03b2052c77d118e478c9c292ef17c502760858f4a81330d94024409582d63e140bf8e66809b56cc001c0030099024e07d828480f70b7c1fe4079894e1c844564073966605bc7a4844f230101b61bb802680d7157c3c04055996a30640fd8bc0802b087cb8084c92349000e2b481b30ad205d4064800329c6005451d9285160e00f42878055105a0e5c0bc4055814a57b40c64045aafa0ecc1cf807b114900ae0468452804b009400f8a27005500ee14e8f1106763c3a017c06b071900a602284af0052002c05f802f0a025af4060803b04c2040403081bd03760ddc062809d0dc6100c25c8a7f15965934a988936805f0114017802904c2569c2fb8ad4805f20dc0058029008a098405f85f706f651c417981528053002c022803b095e4a142a88569018a)))) (q (q (ReplayFast.packedGroup 6 0x17403187650ec214dc012815315b616ac2a289a9068202c2012c41f00c61d943b080252ae200f402e80750b5615141f2972f2ce20cda03ac063018a077c90b870d0df1018e01e82608087124423884b9028100f6021803d018a122c2488085242d00f601e81530052004c02196710522107c03180d7011a2294047874b2b064892031c03d02a600a400985f7008602f4b3884fd0cea07241e783810ee900f601e80438a5a02fa01ec0f300ea004c20f81bd00c206ec0a687752b8e485c06288a512be190402188d5019e00f40b08063004d033e14c80b280eb01d400940bd86ee1d62054c5350a6e005419287630ed211c42d585450e1e0d041c681eb0f7d029e5cf80bd1739028e06d809a813f09d44f3897e803702a4053801a803f060c0a94013814604040a98013013e028c0098377003e033c0ce819f1dfe009ca27816d1ca5004e00f80cf033a042ca2780132021042e00f810d019d040605c80a2819f028c0678d7b232a0ddc49740cfa32a028c1bb8027039e007c0b6944f1db1007e82d80a302ae0dec1bb80b902a600a42c79545003e06fa065c36f0089028e0ba8156813f0dec1bb812080db179c0804035805e00d42dd4065ab8e03b490b81e280a71ed4b6485ba806309842cc88770251008606580cf1cfd002e0a9802100160624013833b06ee4ac2005d52d0afe15f40058ade804306240368153006a062404f86af0b76014c01085770afa00c40bb8bc302161d0c348858480632d6c0148b5c8043064415595ed00ca00fc0c9803120fe09b483c84270042028a018c031036206b40af880f208a413c1368221207e183c107905c813f15fc0568f41013e3ba419d81939e32057c7834189831605842bf931282c30d741b18160830f1034aed413f86ee06ec0de8029027e044c4af960f2b0618b433580430502118a04ec8c1007d024e04e80928303128c0cb894082f70314483401dae5e179c00e417582ea014c0bbc26100524efa0bad44f09c905c6350868327364afc3a08b9e82df0ef440c901f0a61000623f8000807b1b0401e413f827e0002071c0e3000102d605a800082cb07640004163a83a000200cc01900010126024800080b301640004023804600020adc177000105462188000827b0f04000413b8b220002002c005000104de543800082672b4400041179596000208ac6c10941044652780008213567c00041078a460002081c789000104062a1800081fb0a9400040fb8d8217a207cc6c10ba503ce22480008023004400040e7a646000206fc95900010366bb68000819b536400040c98d82592a063c51d000103061218000816f1b0432740af8c720002054c6330001029e3188000813b1b4c00040958d6e0002048c695000101e6360864680df123c000405f892a0002021c6c1019100fe3718000807b00f401481072a5900f6000857d02a22bac38e803d0afa2aa42b39788803b12dc09d401986ca0072007c42300310006021803f016e0cac000800f008607c4389811701ce21ca021c117007e01bc08b803f012201e466c811b001e010c5b8871f00be02a401f832b0002003cb4b930319520dbc3fa8af311b2237c05687a50fae47cc0d381650351017e007803f012201e466c804316e20d840aa885d24d6017c05780bb289e04f404e405f807e06ac04a81bd037605343ec87750af2017a048c079022e029c08d8091023e15f48134091822e00fc0078c2f012232a2053c079007e3362048d3ef11b2481c9e84079822e00a401f806f80ae4f1c46c87a523c2003a02fc6a719e1010eade83650646098c2fb8014807f003c08b85650182045c00785650e3a00043a1973d001d005606f8390801f00fc02f8577007e12bc03780fd0d5a045c014874324ba04dc46e88db10824da400785510cf619cc24c80d9032a417c7938575230e029c0cd80fb006a0dbc14581b72721003e03780fd0d5a045c92e88d9240e0554007833501f1003e03c80fb02aa01bc07e86ad022e497446f87d7007e00a409b81b1034a068c0538115049200a49ea836f02de457484b8015265603ac1c0929f019a003c021407982aa00fc0148137022e1d0c037847d01f901be03780fb007e5e9c0d792190aa647b40aa81170052497409b88df03621f5c0d280a70cd611cc048406f807e47b40aa97a701e61cfc3cc88df0fae237499681af2432154c08b802909a204dc1de81b1034a029c237847328dd017e0148136807f040c08487490afa00fc07d879911b2481c02f80f9036e215a02fc06f021200fc07d86af00be01e406384a7087e142c19187c104c20d942fb826280df04242be87490f32236c9a18137038e031a01fc1090afa01bc07c972b268600fa037d3d500bf01e40848133018e0ad42be811b0e92129c39293f700be03cc07d817500de07a4990880926d25c3446d865b24b901be3a5874900de180408083bd1156106203cc10903e215f43a4879911b6046c9a193eb018d017e15a857d02361d243cc88db26d24d0c02f940b09de04042f580f2807f4da408b80c70212071c09b84a702361d2419582b900f24f240da8303020207a4184811101fa15ec01f4111822e042408d87490afa13a4277850b077a203408f80f30bc2190431f8110807f4da49e481e92686046c3a484a7007e01e427780f302020ef425540df806a026a06ac7c106e1) (q (ReplayFast.packedGroup 6 0x2da008c015001e004c00d800906ee56dc3c3820b0aa603ac1a78089035611cc13d8115031e15dc54b818c801f005400d800901124a7c0099671001e005c07d95b7003a004200bc00902a6023406b8401002e4fb4179401d8f0e19ac1b840118aa656d40088942801f006c00480132b6e0054013808904161e1c1b8801d0cd60134007401d803645340a381f2801f470423d800e803703b400d84150036027c47a8907128a02c40788cba8037027ca27801b104612f44a2401b813e1f84ad186be802b004c00a801b06ee0cec0a98355069e1a8400e8071025e2c34098401d8d421a0c3e581710dce1c748f388d90f4a01ac02b401b800e054c1918015021e006c0778355071e0bd40ac81ab01d6019404b93e911761cd435092511742029c0b5401b802a006c19d80068037054c00a8355002a043caa285f701e2556c0158944802b007400a801d00360c8c30687b502d1007600d8147250200743a689b8803b006c03084b1025a02fc03280b30372009a00dc01b0012054c013817f023a15dc43988df0f561d642858098803703b43f040198026054c01d80f703da15b42608af700fa554c06e97a7039500462bb80f9090211ec01680e8801f0d8c1ab814a801b0dbc0034009800200242fb80b88013001c1bb836f06f6035401380b92b4e04940bc400780260004003800900c256dc995812d0022048c1fe95a7001e079c25d800c801f003c0268ad2801f2a4c0328eb921ba095c893400d80ca4652004c009002617543df801300122c54029944f2589002ea2780ed01750026000801300164f54af0800880170004009800b0002043c00995e10492578c30d8518800f0004009800d00c2043c003809a801b0034007401181d6028a006c01300020034adb80d70f0d003e0008013001a03d40098001001a569cadb8365067e1e1ca98964d2a822c4a006cb15005e0e3484d92a52ab61afc94e400b8f7e4bc40174009821e54d445f87bf1af61462003d2f10161000e19d967102a6005c1b982f48003002400880132b6a06f40dd8007000a17dc001802900021684aee8019018204ec148800b00b20ddc179807f0e1a092a005c371003900060018029020a002400880132b6a019c0de81bb000e001407985a5007e045c2a2801b0096527c148875119661c3c000899100e60154473857d0255000e01480070022004c0798153001256d4081814d0bee019c0028d4f001e00fc07385a100be586c2a483dd0e0a04240019295001a075454481648007000c0059192801f00440098007037a054c00495b5020606ec002810729da006c0ad949f001e011cbc18a00800f00440048029000e004c0dd81bd017e17dc00f95bd029a1dd4ae38033030e15e42d2949f0a8e008c21584b90c8228040504023a93e004c6a795b5010210241d28047140208341b78786803f054c14893e906461c1c3ba82f50df202ac10e842a803b464c0018a5a800f00a400880090026515cada8787000e004c19d8029004e004c19d8009002205540d5836f06f6007451e81612b5e062a00ec1490021001e01480110012054c163801328ae59c4ada829100c206ec0de80bf0bee001c059878706ee0dec01382f3098a0bbc38682bf010e092c02d80c504be08840698113028608cc0418489100e059c02a87b3090e05bc08d817d1edd0046014801d00220024009927514f611042d5802310ed00760088013001229ec220801d291a55c40f281b30ddd00760048011002629ec220927500ee023493d948d003a0a44b38972f02a6023c07889b70fc90076009833d0012004453d844124ea49eca46801d0a8a55c40e28876803b004c004801114f61104a4680bb2ae2004a008c94510ba004a004c011005200940048013006201842fb80b3003a0ddc05f837b004e03540a980cb003e0d7401c401fae3e061200ec01d001200a40088025006206f40098d4f0bee0184a9895a7083e110c27e89f3114a1a7435c957d003e032403c88c0803f28b405f80610166001c2c08711020a049c0a68045069e451443f825f0442007c4648119034205147dc84c71da5007e343803927360c3c0688ebc803b00a400880250062004c2fb95a7018a28aa008c029083e047c008866b248e2514062848b2c36485c1f0870d0e0a007403080e108550076245836f08560ddc1758152802300a40048013004a0234a278011199a0dbc0a982912ce25cbc00e808f01e21fb43a8813f0bda1f92008c025001200a408f80b10026023435e80bf00c206ec00880c50a8a1fb401e801f0ea217b4460403d80c20824361809c8023004c046841f2c36082c2d288d5044e03942384009818e00440378013004a0544014866f01220024220953101c600f4030803f0762006cb26836f014900f6037800903761102004c02500520044037803d0012053c2d5403d818e004c012802910ee141c0378011011a15140a8809110ea030c01e827d0b3e013c058403d807e03f42f683d7002e1c3a012c03d004a004a01ec063007a008c0b140258086009403195710a6a14dc20f803d00ba56f4b1a817b2ce21f9402083368087009403195710a6a14dc20f803d00ba054ca1b804300ea008c054833b0f7e58d402087e480eb00f42d58043804a018c06281df242e0c944ec402580c614d429b802502a601d406280432c36011a03ac41f007a) (ReplayFast.packedGroup 3 0xc0788d7b2e5e2512001c0132c6a0bb400589450016001c00683730272003c1b8809504d204cc009967105220234140828300da000c33e80b5026e024c2668807042a1ff40458181004242743fd400d8162002e00992f100160004017400b802607b403b885d25e2001c0a98001001e0dc4099813d012a006404440078016003c0098007067601240008035000a014c00692f10002003c495805102f215dc0b081730dde3c6408880ad0315002e0078013000e0cec0248001199a014c005400f8002005400d929f265601840048153001e0ddc00995b72ce20a443c3808d0416035cada808f0a8e004404e88a50bda))) (q (ReplayFast.packedGroup 2 0xe041bb800d02a6004c14896712656057411e81e100d1002e00780050122002c1bb80eb019a004cadb800d001e054c14896710f0e023ca98875104f60362006c08d0f0d002e00995b7001e0244005808d147202541b887868017004cb388001002656dc0a9815d002e03fc078813506f61e1a001c013000e) (q (ReplayFast.packedGroup 1 0x4cad3800d001e0a44002800100164cac0f08036801b0044000800c802303ac1c0800f00260a440a9807b0eea02bc05585f705e9003600580132b6e) (ReplayFast.packedGroup 0 0x1000e0024000c00302a600340008013001e0c8c06f809a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39631 : (runProg 6 (evenMask 217) (s39631,get4 s39631 0) p39631).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5957 := (m.poolC false [5, 9] [48] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h22 h31 h63 h64 h78 h86 h91 h96 h102 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s39631 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3566,(R Z7239 u31 31),(R u1 Z4 1)⟩,⟨Z947,(R Z4554 u106 106),Z947,Z947⟩,⟨(R u68 Z1853 68),(R Z5504 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2665,Z6654,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z173 68),Z3783,Z7432,(R u68 Z173 68)⟩,⟨Z1169,Z4714,Z1169,Z1169⟩,⟨Z2044,(R Z5677 u102 102),Z2044,Z2044⟩,⟨(R u53 Z2754 53),Z6793,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z440,Z4220,(R Z7597 u31 31),Z440⟩,⟨(R Z1363 u31 31),Z5283,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2237 u111 111),Z5799,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z2934 121),Z6917,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u14 Z671 14),(R Z4359 u91 91),(R Z7776 u31 31),(R u14 Z671 14)⟩,⟨(R u96 Z1644 96),Z5398,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2454,(R Z6158 u111 111),Z2454,Z2454⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7065 u111 111),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,(R Z7287 u111 111),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R Z4581 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1913 117),Z5538,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2689,Z6717,Z2689,Z2689⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3828,Z7466,(R (R Z275 u78 78) u86 86)⟩,⟨(R Z1207 u32 32),(R Z5208 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2081,(R Z5705 u102 102),Z2081,Z2081⟩,⟨(R u63 (R u53 Z2808 53) 63),(R Z6836 u111 111),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4260,(R (R Z7651 u64 64) u128 128),(R (R Z540 u79 79) u91 91)⟩,⟨(R u96 Z1432 96),(R (R Z5315 u91 91) u102 102),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2264,Z5843,Z2264,Z2264⟩,⟨(R u57 Z2954 57),Z6949,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u15 Z723 15),Z4398,(R (R Z7807 u64 64) u128 128),(R u15 Z723 15)⟩,⟨(R u65 Z1698 65),(R Z5424 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2495,Z6253,Z2495,Z2495⟩,⟨Z3319,(R (R Z7117 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3684,(R (R Z7331 u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 (R u22 Z1032 22) 53),Z4651,(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z1950,Z5566,Z1950,Z1950⟩,⟨Z2707,Z6746,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z335 4),Z3863,Z7496,(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),Z5229,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2147,Z5736,Z2147,Z2147⟩,⟨Z2859,Z6859,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z577 68),Z4292,(R (R Z7702 u31 31) u111 111),(R u68 Z577 68)⟩,⟨Z1485,Z5336,Z1485,Z1485⟩,⟨Z2293,Z5957,Z2293,Z2293⟩,⟨(R u63 (R u57 Z3011 57) 63),(R Z6998 u111 111),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4475 u102 102) u106 106),(R (R Z7839 u64 64) u128 128),(R u1 Z814 1)⟩,⟨Z1773,(R Z5455 u91 91),Z1773,Z1773⟩,⟨Z2581,Z6350,Z2581,Z2581⟩,⟨Z3420,(R Z7160 u111 111),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3725,(R (R Z7387 u64 64) u128 128),(R u4 Z157 4)⟩,⟨(R u22 Z1099 22),Z4681,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2013,(R Z5654 u102 102),Z2013,Z2013⟩,⟨(R u53 Z2731 53),Z6775,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3886,(R (R (R Z7538 u31 31) u64 64) u128 128),(R u68 Z373 68)⟩,⟨Z1319,Z5261,Z1319,Z1319⟩,⟨Z2198,(R Z5769 u106 106),Z2198,Z2198⟩,⟨(R Z2909 u128 128),Z6886,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4323 u91 91) u102 102),(R (R (R Z7740 u31 31) u64 64) u128 128),(R u14 Z654 14)⟩,⟨(R u14 Z1519 14),Z5368,(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2365,Z6046,Z2365,Z2365⟩,⟨Z3086,(R (R (R Z7035 u64 64) u111 111) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R Z913 u86 86),(R Z4513 u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1815,(R Z5477 u91 91),Z1815,Z1815⟩,⟨Z2623,Z6494,Z2623,Z2623⟩,⟨Z3498,Z7197,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3574,(R Z7254 u111 111),(R u1 Z11 1)⟩,⟨Z966,(R Z4564 u106 106),Z966,Z966⟩,⟨(R u68 Z1860 68),(R Z5523 u102 102),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2669,Z6674,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z207 65),Z3789,(R (R Z7443 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1177,Z4723,Z1177,Z1177⟩,⟨Z2056,(R Z5689 u102 102),Z2056,Z2056⟩,⟨(R u53 Z2758 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z464,Z4234,(R (R (R Z7604 u31 31) u64 64) u128 128),Z464⟩,⟨Z1394,Z5296,Z1394,Z1394⟩,⟨(R Z2241 u111 111),Z5804,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z2942 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z676 14),(R Z4364 u91 91),(R (R (R Z7786 u31 31) u64 64) u128 128),(R u14 Z676 14)⟩,⟨(R (R u96 Z1654 96) u128 128),Z5403,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2461,Z6178,Z2461,Z2461⟩,⟨Z3204,Z7072,Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R (R Z7292 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z4596,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1928,(R Z5544 u106 106),Z1928,Z1928⟩,⟨Z2693,Z6727,Z2693,Z2693⟩⟩,⟨⟨(R u15 Z289 15),Z3833,(R Z7476 u111 111),(R u15 Z289 15)⟩,⟨(R u96 Z1217 96),(R Z5213 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u57 Z2091 57),(R Z5713 u106 106),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u53 Z2818 53),Z6844,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z546,Z4270,(R (R (R Z7659 u31 31) u64 64) u128 128),Z546⟩,⟨(R Z1444 u91 91),(R Z5320 u91 91),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2268,Z5848,Z2268,Z2268⟩,⟨(R u121 Z2974 121),(R Z6956 u111 111),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z4405,(R (R Z7814 u64 64) u128 128),(R (R u15 Z731 15) u31 31)⟩,⟨Z1718,(R Z5428 u91 91),Z1718,Z1718⟩,⟨(R (R Z2503 u111 111) u128 128),Z6298,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3335,(R Z7128 u31 31),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3692,(R (R Z7342 u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),Z4658,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1984,Z5570,Z1984,Z1984⟩,⟨Z2714,Z6751,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z345 4),Z3874,(R Z7513 u31 31),(R u4 Z345 4)⟩,⟨Z1290,Z5233,Z1290,Z1290⟩,⟨Z2154,Z5743,Z2154,Z2154⟩,⟨(R Z2881 u64 64),(R (R Z6868 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),Z4298,(R Z7720 u111 111),(R u68 Z586 68)⟩,⟨(R Z1497 u125 125),(R (R Z5353 u102 102) u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R (R (R u109 Z2342 109) u111 111) u125 125),Z5970,(R (R (R u109 Z2342 109) u111 111) u125 125),(R (R (R u109 Z2342 109) u111 111) u125 125)⟩,⟨(R u57 Z3015 57),(R Z7003 u31 31),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4489 u102 102),(R (R Z7845 u64 64) u128 128),(R u65 Z849 65)⟩,⟨Z1789,(R Z5461 u91 91),Z1789,Z1789⟩,⟨Z2597,Z6394,Z2597,Z2597⟩,⟨Z3428,(R (R Z7169 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3756,(R (R (R Z7396 u64 64) u111 111) u128 128),(R u68 Z161 68)⟩,⟨Z1129,Z4686,Z1129,Z1129⟩,⟨(R Z2025 u111 111),(R Z5661 u102 102),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2737 117),Z6779,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z384,Z3966,(R (R Z7560 u64 64) u128 128),Z384⟩,⟨Z1329,Z5266,Z1329,Z1329⟩,⟨Z2212,(R Z5774 u106 106),Z2212,Z2212⟩,⟨(R u57 Z2916 57),(R Z6898 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4333 u91 91),(R (R Z7747 u64 64) u128 128),(R u14 Z658 14)⟩,⟨Z1533,(R Z5373 u106 106),Z1533,Z1533⟩,⟨(R u109 Z2377 109),Z6082,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3094,Z7042,Z3094,Z3094⟩⟩,⟨⟨Z917,Z4520,Z917,Z917⟩,⟨(R u4 Z1822 4),(R Z5489 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,(R (R Z6530 u64 64) u128 128),Z2645,Z2645⟩,⟨Z3531,Z7202,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3581,(R (R (R Z7264 u31 31) u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z970,(R Z4569 u106 106),Z970,Z970⟩,⟨Z1871,(R Z5528 u102 102),Z1871,Z1871⟩,⟨Z2674,(R (R Z6698 u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z214 65),Z3801,(R (R Z7452 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1181,(R Z5196 u102 102),Z1181,Z1181⟩,⟨Z2065,(R Z5694 u102 102),Z2065,Z2065⟩,⟨(R u53 (R u22 Z2762 22) 53),(R Z6815 u111 111),(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4244,(R (R Z7629 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1403,Z5301,Z1403,Z1403⟩,⟨Z2248,Z5809,Z2248,Z2248⟩,⟨Z2946,(R Z6937 u31 31),Z2946,Z2946⟩⟩,⟨⟨(R u15 Z707 15),(R Z4381 u106 106),(R (R Z7791 u31 31) u111 111),(R u15 Z707 15)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5409,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2469,Z6214,Z2469,Z2469⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R Z7081 u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3644,Z7302,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),Z4602,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,(R Z5548 u106 106),Z1937,Z1937⟩,⟨Z2698,Z6733,Z2698,Z2698⟩⟩,⟨⟨Z317,Z3840,(R (R Z7482 u64 64) u128 128),Z317⟩,⟨(R Z1231 u86 86),(R Z5218 u91 91),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R u121 Z2123 121),Z5720,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2822 53),(R Z6848 u31 31),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4276 u106 106),(R (R Z7681 u64 64) u128 128),(R u4 Z555 4)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5324 u91 91),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2276,Z5857,Z2276,Z2276⟩,⟨(R u121 Z2981 121),Z6975,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),Z4413,(R (R Z7826 u64 64) u128 128),(R u15 (R u14 Z762 14) 15)⟩,⟨Z1736,(R (R Z5445 u91 91) u102 102),Z1736,Z1736⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6314 u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3351,(R Z7137 u31 31),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3710,(R (R Z7352 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u22 Z1077 22),Z4662,(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z1998,Z5575,Z1998,Z1998⟩,⟨Z2718,(R Z6761 u111 111),Z2718,Z2718⟩⟩,⟨⟨(R u4 Z352 4),Z3878,Z7523,(R u4 Z352 4)⟩,⟨Z1300,(R Z5251 u102 102),Z1300,Z1300⟩,⟨Z2160,Z5750,Z2160,Z2160⟩,⟨Z2895,(R Z6875 u111 111),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z592 68),Z4304,(R (R Z7729 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R u22 Z1505 22),(R Z5358 u102 102),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R (R (R u109 Z2347 109) u111 111) u125 125),Z5990,(R (R (R u109 Z2347 109) u111 111) u125 125),(R (R (R u109 Z2347 109) u111 111) u125 125)⟩,⟨(R (R Z3050 u91 91) u127 127),(R (R Z7015 u64 64) u128 128),(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨(R u22 Z871 22),(R Z4497 u102 102),(R (R Z7851 u64 64) u128 128),(R u22 Z871 22)⟩,⟨Z1797,(R (R Z5467 u91 91) u106 106),Z1797,Z1797⟩,⟨Z2602,Z6430,Z2602,Z2602⟩,⟨Z3456,(R Z7179 u31 31),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3761,(R Z7402 u31 31),(R u68 Z165 68)⟩,⟨Z1152,Z4697,Z1152,Z1152⟩,⟨(R Z2029 u111 111),(R (R Z5667 u102 102) u106 106),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u117 Z2742 117),Z6783,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z418 65),Z4198,(R Z7569 u31 31),(R u65 Z418 65)⟩,⟨Z1336,(R Z5272 u106 106),Z1336,Z1336⟩,⟨Z2217,(R Z5779 u106 106),Z2217,Z2217⟩,⟨(R u57 Z2921 57),Z6904,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4346 u91 91),(R (R Z7762 u64 64) u128 128),(R u14 Z663 14)⟩,⟨(R (R (R Z1605 u79 79) u91 91) u127 127),(R Z5378 u106 106),(R (R (R Z1605 u79 79) u91 91) u127 127),(R (R (R Z1605 u79 79) u91 91) u127 127)⟩,⟨(R u15 Z2408 15),Z6110,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R Z3101 u128 128),Z7049,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z928,Z4537,Z928,Z928⟩,⟨(R u4 Z1831 4),(R Z5494 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2649,(R (R Z6566 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3538,(R Z7212 u111 111),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R Z7280 u111 111),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R Z4577 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1883 53),Z5533,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2680,(R (R Z6710 u64 64) u128 128),Z2680,Z2680⟩⟩,⟨⟨Z228,Z3809,(R Z7459 u31 31),Z228⟩,⟨(R u22 Z1186 22),Z5202,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R Z2077 u102 102),(R Z5699 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u117 Z2784 117),Z6823,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4254 u91 91),(R (R Z7642 u64 64) u128 128),(R u15 Z506 15)⟩,⟨Z1418,Z5307,Z1418,Z1418⟩,⟨Z2258,Z5838,Z2258,Z2258⟩,⟨(R u57 Z2950 57),(R Z6943 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z714 15),Z4393,(R (R Z7802 u64 64) u128 128),(R u15 Z714 15)⟩,⟨(R u1 Z1674 1),Z5415,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2478 u64 64),Z6226,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z7094 u64 64) u128 128),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3674,Z7310,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z4612,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1946,Z5554,Z1946,Z1946⟩,⟨Z2703,(R Z6739 u31 31),Z2703,Z2703⟩⟩,⟨⟨Z330,Z3859,(R (R Z7488 u64 64) u128 128),Z330⟩,⟨(R u57 Z1248 57),Z5224,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2137,Z5732,Z2137,Z2137⟩,⟨(R u117 Z2844 117),(R (R Z6853 u31 31) u111 111),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z563 4),Z4288,(R Z7688 u31 31),(R u4 Z563 4)⟩,⟨Z1475,Z5331,Z1475,Z1475⟩,⟨(R Z2289 u106 106),Z5864,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z3001 57),Z6985,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z773 14),(R Z4470 u102 102),(R (R Z7832 u64 64) u128 128),(R u14 Z773 14)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5450 u91 91) u102 102),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6334,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3357,(R (R (R Z7144 u31 31) u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3716,(R (R Z7367 u31 31) u111 111),(R u4 Z151 4)⟩,⟨(R u22 Z1090 22),Z4666,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2004,Z5581,Z2004,Z2004⟩,⟨(R u53 Z2725 53),Z6768,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3882,(R Z7534 u31 31),(R u68 Z366 68)⟩,⟨Z1311,(R Z5255 u102 102),Z1311,Z1311⟩,⟨Z2190,(R Z5757 u106 106),Z2190,Z2190⟩,⟨Z2904,(R (R (R Z6882 u64 64) u111 111) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u109 Z644 109),(R Z4314 u91 91),(R Z7735 u31 31),(R u109 Z644 109)⟩,⟨(R u22 Z1509 22),(R Z5363 u106 106),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u14 Z2361 14),Z6022,(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R Z3074 u64 64),(R Z7028 u111 111),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z894,(R Z4504 u102 102),Z894,Z894⟩,⟨Z1805,(R (R Z5471 u91 91) u106 106),Z1805,Z1805⟩,⟨Z2609,Z6466,Z2609,Z2609⟩,⟨Z3467,Z7188,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3776,(R Z7420 u111 111),(R u68 Z169 68)⟩,⟨Z1158,Z4704,Z1158,Z1158⟩,⟨Z2035,(R Z5673 u102 102),Z2035,Z2035⟩,⟨(R u117 Z2748 117),Z6788,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4214 u106 106),Z7586,(R u65 Z427 65)⟩,⟨Z1340,Z5278,Z1340,Z1340⟩,⟨Z2225,(R Z5784 u106 106),Z2225,Z2225⟩,⟨(R (R u57 Z2929 57) u61 61),Z6912,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4355 u91 91),(R (R Z7768 u64 64) u128 128),(R u14 Z667 14)⟩,⟨(R u96 Z1637 96),Z5386,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u63 Z2418 63),Z6126,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3158,Z7057,Z3158,Z3158⟩⟩,⟨⟨Z938,Z4545,Z938,Z938⟩,⟨(R u4 Z1837 4),(R Z5499 u91 91),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2660,Z6634,Z2660,Z2660⟩,⟨Z3548,Z7225,Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3568,(R (R Z7247 u64 64) u128 128),(R u1 Z7 1)⟩,⟨Z950,(R Z4556 u106 106),Z950,Z950⟩,⟨(R u68 Z1854 68),(R Z5506 u91 91),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2666,(R Z6662 u111 111),Z2666,Z2666⟩⟩,⟨⟨(R u68 Z174 68),Z3784,(R (R Z7433 u64 64) u128 128),(R u68 Z174 68)⟩,⟨Z1172,Z4716,Z1172,Z1172⟩,⟨Z2046,(R Z5678 u102 102),Z2046,Z2046⟩,⟨(R u53 Z2755 53),Z6796,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u14 Z447 14),Z4226,(R Z7600 u31 31),(R u14 Z447 14)⟩,⟨(R Z1364 u31 31),Z5292,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2238 u111 111),Z5800,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z2936 121),(R Z6923 u31 31),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4361 u91 91),(R (R Z7779 u31 31) u111 111),(R u14 Z672 14)⟩,⟨(R u96 Z1646 96),Z5399,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2455,(R (R Z6165 u64 64) u128 128),Z2455,Z2455⟩,⟨(R Z3183 u61 61),Z7066,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,(R (R Z7289 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R Z4582 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5539,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2690,Z6718,Z2690,Z2690⟩⟩,⟨⟨(R (R (R Z279 u78 78) u86 86) u102 102),Z3829,(R (R Z7467 u64 64) u128 128),(R (R (R Z279 u78 78) u86 86) u102 102)⟩,⟨(R u96 Z1213 96),(R (R Z5210 u91 91) u102 102),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2082 u102 102),(R Z5708 u106 106),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u53 Z2809 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4265 u102 102),(R Z7655 u31 31),(R Z543 u91 91)⟩,⟨(R u96 Z1433 96),(R Z5316 u91 91),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2265,Z5844,Z2265,Z2265⟩,⟨(R u57 Z2955 57),(R Z6950 u31 31),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z4399,Z7810,(R (R u15 Z728 15) u31 31)⟩,⟨(R u65 Z1700 65),(R Z5425 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2498,Z6270,Z2498,Z2498⟩,⟨Z3325,Z7118,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3686,(R Z7334 u31 31),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),Z4653,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1977,Z5567,Z1977,Z1977⟩,⟨Z2709,(R (R Z6747 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R u4 Z339 4),Z3866,(R (R Z7500 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),Z5230,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2149,Z5738,Z2149,Z2149⟩,⟨Z2869,(R Z6860 u111 111),Z2869,Z2869⟩⟩,⟨⟨(R u68 Z580 68),Z4294,(R Z7703 u31 31),(R u68 Z580 68)⟩,⟨Z1487,Z5337,Z1487,Z1487⟩,⟨(R Z2294 u106 106),Z5958,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u63 (R u57 Z3012 57) 63),(R (R Z7000 u64 64) u128 128),(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4476 u102 102) u106 106),(R (R (R Z7841 u64 64) u111 111) u128 128),(R u65 Z840 65)⟩,⟨Z1779,(R Z5457 u91 91),Z1779,Z1779⟩,⟨Z2582,Z6358,Z2582,Z2582⟩,⟨Z3422,(R (R Z7162 u64 64) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3726,Z7388,(R u4 Z158 4)⟩,⟨(R u22 Z1100 22),Z4682,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2016,(R Z5656 u102 102),Z2016,Z2016⟩,⟨(R u53 Z2732 53),(R Z6776 u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z377 68),(R Z3915 u91 91),(R (R Z7545 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1325,Z5262,Z1325,Z1325⟩,⟨Z2200,(R Z5770 u106 106),Z2200,Z2200⟩,⟨(R Z2910 u128 128),Z6887,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u14 Z655 14),(R Z4326 u91 91),Z7744,(R u14 Z655 14)⟩,⟨(R u22 (R u14 Z1520 14) 22),Z5369,(R u22 (R u14 Z1520 14) 22),(R u22 (R u14 Z1520 14) 22)⟩,⟨(R u14 Z2366 14),Z6054,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3088,(R (R Z7036 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z914,(R Z4514 u106 106),Z914,Z914⟩,⟨Z1816,(R Z5478 u91 91),Z1816,Z1816⟩,⟨Z2634,(R Z6498 u31 31),Z2634,Z2634⟩,⟨Z3503,Z7198,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3575,(R (R Z7256 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R Z967 u91 91),(R Z4565 u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1862 68),(R Z5525 u102 102),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2671,(R Z6678 u111 111),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z208 65),Z3792,(R Z7444 u31 31),(R u65 Z208 65)⟩,⟨Z1178,Z4724,Z1178,Z1178⟩,⟨Z2061,(R Z5690 u102 102),Z2061,Z2061⟩,⟨(R u53 Z2759 53),Z6808,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z487 u78 78),Z4235,(R Z7620 u111 111),(R Z487 u78 78)⟩,⟨Z1396,Z5298,Z1396,Z1396⟩,⟨Z2242,Z5805,Z2242,Z2242⟩,⟨(R u121 Z2943 121),Z6932,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u14 Z677 14),(R Z4373 u102 102),(R (R Z7788 u31 31) u111 111),(R u14 Z677 14)⟩,⟨(R (R u96 Z1655 96) u128 128),Z5404,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2463,Z6186,Z2463,Z2463⟩,⟨(R (R Z3205 u125 125) u128 128),(R Z7073 u31 31),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,Z7296,(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),Z4597,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1929,(R Z5545 u106 106),Z1929,Z1929⟩,⟨Z2694,(R Z6728 u111 111),Z2694,Z2694⟩⟩,⟨⟨(R u15 Z295 15),Z3835,(R (R Z7478 u64 64) u128 128),(R u15 Z295 15)⟩,⟨Z1218,(R Z5215 u91 91),Z1218,Z1218⟩,⟨(R u57 Z2093 57),(R Z5714 u106 106),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u53 Z2819 53),(R Z6845 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4273 u106 106),(R (R Z7666 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1447,(R Z5321 u91 91),Z1447,Z1447⟩,⟨Z2273,Z5850,Z2273,Z2273⟩,⟨(R u121 Z2976 121),(R (R Z6958 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z758,Z4406,(R (R (R Z7816 u64 64) u111 111) u128 128),Z758⟩,⟨Z1729,(R Z5429 u91 91),Z1729,Z1729⟩,⟨(R (R Z2504 u111 111) u128 128),Z6302,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3337,Z7133,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3696,Z7343,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),Z4659,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1986,Z5572,Z1986,Z1986⟩,⟨Z2715,Z6754,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z346 4),Z3875,Z7514,(R u4 Z346 4)⟩,⟨Z1294,(R Z5247 u102 102),Z1294,Z1294⟩,⟨Z2157,Z5745,Z2157,Z2157⟩,⟨(R Z2883 u64 64),(R Z6871 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4301,(R (R Z7722 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R Z1498 u125 125),(R Z5354 u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),Z5974,(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R u121 Z3027 121),(R Z7005 u31 31),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4490 u102 102),(R (R (R Z7847 u64 64) u111 111) u128 128),(R u65 Z851 65)⟩,⟨Z1790,(R Z5462 u91 91),Z1790,Z1790⟩,⟨Z2598,(R (R Z6398 u64 64) u128 128),Z2598,Z2598⟩,⟨Z3452,(R (R (R Z7171 u64 64) u111 111) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3758,(R (R Z7397 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1130,Z4688,Z1130,Z1130⟩,⟨Z2026,(R (R Z5663 u102 102) u106 106),Z2026,Z2026⟩,⟨(R u117 Z2738 117),Z6780,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z387,Z4190,(R (R Z7563 u64 64) u128 128),Z387⟩,⟨Z1330,(R Z5268 u106 106),Z1330,Z1330⟩,⟨Z2213,(R Z5775 u106 106),Z2213,Z2213⟩,⟨(R u57 Z2917 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4334 u91 91),(R (R Z7753 u64 64) u128 128),(R u14 Z659 14)⟩,⟨(R u96 Z1539 96),(R Z5375 u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),(R Z6089 u111 111),(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨Z3098,Z7043,Z3098,Z3098⟩⟩,⟨⟨Z922,Z4529,Z922,Z922⟩,⟨(R u4 Z1825 4),(R Z5490 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2646,(R Z6534 u31 31),Z2646,Z2646⟩,⟨Z3533,Z7203,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3582,(R (R Z7271 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R Z4570 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u53 Z1874 53),(R Z5529 u102 102),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2677,(R Z6702 u111 111),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z218 65),Z3803,(R Z7453 u31 31),(R u65 Z218 65)⟩,⟨Z1182,Z5197,Z1182,Z1182⟩,⟨Z2066,(R Z5695 u102 102),Z2066,Z2066⟩,⟨(R u53 (R u22 Z2763 22) 53),Z6819,(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4245,(R (R (R Z7631 u64 64) u111 111) u128 128),(R (R Z492 u78 78) u106 106)⟩,⟨Z1404,Z5303,Z1404,Z1404⟩,⟨Z2252,Z5811,Z2252,Z2252⟩,⟨(R u57 Z2947 57),Z6938,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u15 Z709 15),(R Z4382 u106 106),(R (R (R Z7793 u31 31) u64 64) u128 128),(R u15 Z709 15)⟩,⟨Z1659,Z5410,Z1659,Z1659⟩,⟨Z2472,Z6218,Z2472,Z2472⟩,⟨(R Z3209 u125 125),Z7085,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3647,Z7303,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),Z4604,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1939,(R Z5549 u106 106),Z1939,Z1939⟩,⟨Z2699,Z6736,Z2699,Z2699⟩⟩,⟨⟨Z323,Z3841,(R Z7483 u111 111),Z323⟩,⟨Z1235,(R Z5219 u91 91),Z1235,Z1235⟩,⟨(R u121 Z2125 121),Z5721,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2833 117),(R Z6849 u31 31),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z557 4),Z4277,(R (R Z7684 u64 64) u128 128),(R u4 Z557 4)⟩,⟨(R Z1472 u61 61),(R Z5325 u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2278,Z5858,Z2278,Z2278⟩,⟨(R Z2998 u106 106),Z6980,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R u15 Z765 15),Z4414,(R Z7827 u111 111),(R u15 Z765 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5447 u91 91) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6318,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3352,(R Z7141 u31 31),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3712,Z7358,(R u4 Z148 4)⟩,⟨(R u22 Z1082 22),Z4663,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2001,Z5577,Z2001,Z2001⟩,⟨(R u53 Z2721 53),(R (R Z6763 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3879,(R Z7528 u111 111),(R u4 Z353 4)⟩,⟨Z1302,(R Z5252 u102 102),Z1302,Z1302⟩,⟨Z2161,(R Z5754 u106 106),Z2161,Z2161⟩,⟨Z2897,(R (R Z6877 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨Z595,Z4305,(R (R (R Z7731 u64 64) u111 111) u128 128),Z595⟩,⟨(R u14 Z1506 14),(R Z5359 u102 102),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2348,Z6002,Z2348,Z2348⟩,⟨Z3052,(R (R Z7021 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z873,(R Z4498 u102 102),(R (R (R Z7852 u64 64) u111 111) u128 128),Z873⟩,⟨Z1799,(R (R Z5468 u91 91) u106 106),Z1799,Z1799⟩,⟨Z2606,Z6442,Z2606,Z2606⟩,⟨Z3458,Z7184,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3762,(R Z7408 u111 111),(R u68 Z166 68)⟩,⟨(R Z1153 u31 31),Z4699,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2030,(R (R Z5668 u102 102) u106 106),Z2030,Z2030⟩,⟨(R u117 Z2744 117),(R Z6784 u31 31),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4206 u102 102),Z7576,(R u65 Z421 65)⟩,⟨Z1337,(R Z5273 u106 106),Z1337,Z1337⟩,⟨Z2219,(R Z5780 u106 106),Z2219,Z2219⟩,⟨(R u57 Z2922 57),Z6907,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4350 u91 91),(R Z7763 u111 111),(R u14 Z664 14)⟩,⟨(R u96 Z1633 96),(R Z5379 u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u63 Z2409 63),Z6114,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3102,(R Z7050 u111 111),Z3102,Z3102⟩⟩,⟨⟨Z930,Z4538,Z930,Z930⟩,⟨(R u4 Z1833 4),(R Z5495 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2657,(R Z6581 u31 31),Z2657,Z2657⟩,⟨Z3539,Z7215,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3591,(R (R Z7282 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z982 4),(R Z4578 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1887 53),Z5535,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2681,Z6713,Z2681,Z2681⟩⟩,⟨⟨(R u14 Z237 14),Z3823,(R (R (R Z7460 u31 31) u64 64) u128 128),(R u14 Z237 14)⟩,⟨Z1189,Z5204,Z1189,Z1189⟩,⟨(R Z2078 u102 102),(R Z5700 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6828 u64 64) u128 128),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4256 u91 91),(R Z7643 u31 31),(R u15 Z512 15)⟩,⟨(R Z1419 u32 32),Z5308,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2259,Z5839,Z2259,Z2259⟩,⟨(R u57 Z2951 57),(R (R Z6945 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z716 15),Z4394,Z7803,(R u15 Z716 15)⟩,⟨(R u65 Z1689 65),(R (R Z5419 u91 91) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2480 u64 64),(R (R Z6230 u64 64) u128 128),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7098 u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3675,Z7322,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1018,Z4613,Z1018,Z1018⟩,⟨Z1947,Z5555,Z1947,Z1947⟩,⟨Z2704,Z6740,Z2704,Z2704⟩⟩,⟨⟨(R Z332 u79 79),Z3860,Z7491,(R Z332 u79 79)⟩,⟨(R u121 Z1268 121),(R Z5225 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2138,Z5733,Z2138,Z2138⟩,⟨(R u117 Z2845 117),(R Z6854 u31 31),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4289,(R (R Z7696 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1476,Z5333,Z1476,Z1476⟩,⟨(R Z2290 u106 106),Z5866,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z3002 57),(R (R Z6991 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4472 u102 102),(R Z7834 u111 111),(R u96 Z803 96)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5451 u91 91) u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6338 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3359,Z7148,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3718,(R (R (R Z7369 u31 31) u64 64) u128 128),(R u4 Z152 4)⟩,⟨(R u22 Z1093 22),Z4673,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2007,Z5582,Z2007,Z2007⟩,⟨(R u53 Z2726 53),Z6769,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3883,(R Z7535 u31 31),(R u68 Z367 68)⟩,⟨Z1312,(R Z5256 u102 102),Z1312,Z1312⟩,⟨Z2193,(R Z5758 u106 106),Z2193,Z2193⟩,⟨(R Z2906 u128 128),(R (R Z6883 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4316 u91 91),(R Z7736 u31 31),(R u109 Z645 109)⟩,⟨(R u14 Z1510 14),Z5364,(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2362,(R (R Z6025 u64 64) u128 128),Z2362,Z2362⟩,⟨(R Z3075 u64 64),(R (R Z7030 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z899,(R Z4505 u102 102),Z899,Z899⟩,⟨Z1808,(R Z5474 u91 91),Z1808,Z1808⟩,⟨Z2610,Z6470,Z2610,Z2610⟩,⟨Z3488,Z7191,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3778,(R (R Z7422 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1161,Z4710,Z1161,Z1161⟩,⟨Z2038,(R Z5674 u102 102),Z2038,Z2038⟩,⟨(R u117 Z2751 117),Z6789,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4217,(R (R Z7587 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1343,Z5279,Z1343,Z1343⟩,⟨Z2230,(R Z5786 u106 106),Z2230,Z2230⟩,⟨(R u121 Z2930 121),Z6913,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u14 Z668 14),(R Z4356 u91 91),(R Z7771 u31 31),(R u14 Z668 14)⟩,⟨(R u96 Z1638 96),Z5387,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u15 Z2419 15),Z6130,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7058,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z940,Z4546,Z940,Z940⟩,⟨(R u4 Z1838 4),(R Z5500 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2661,(R Z6642 u111 111),Z2661,Z2661⟩,⟨Z3550,(R (R Z7226 u64 64) u128 128),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3569,(R Z7248 u31 31),(R u1 Z8 1)⟩,⟨Z956,(R Z4561 u106 106),Z956,Z956⟩,⟨(R u68 Z1857 68),(R Z5521 u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2667,Z6666,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z202 65),Z3786,(R Z7435 u31 31),(R u65 Z202 65)⟩,⟨Z1175,Z4721,Z1175,Z1175⟩,⟨Z2052,(R Z5687 u102 102),Z2052,Z2052⟩,⟨(R u53 Z2756 53),(R Z6797 u31 31),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u14 Z453 14),Z4230,(R (R Z7602 u31 31) u111 111),(R u14 Z453 14)⟩,⟨Z1365,Z5294,Z1365,Z1365⟩,⟨Z2239,Z5802,Z2239,Z2239⟩,⟨(R u121 Z2937 121),Z6928,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u14 Z674 14),(R Z4362 u91 91),(R (R (R Z7781 u31 31) u64 64) u128 128),(R u14 Z674 14)⟩,⟨(R u96 Z1649 96),Z5400,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2458,(R (R Z6166 u64 64) u128 128),Z2458,Z2458⟩,⟨(R Z3184 u64 64),(R (R Z7067 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3613,(R Z7290 u111 111),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R Z4583 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5540,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2691,Z6719,Z2691,Z2691⟩⟩,⟨⟨(R (R (R Z280 u78 78) u86 86) u102 102),Z3830,Z7472,(R (R (R Z280 u78 78) u86 86) u102 102)⟩,⟨Z1215,(R Z5211 u91 91),Z1215,Z1215⟩,⟨Z2083,(R Z5710 u106 106),Z2083,Z2083⟩,⟨(R u53 Z2810 53),(R Z6839 u31 31),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4266 u102 102),(R Z7656 u31 31),(R (R Z544 u79 79) u91 91)⟩,⟨(R u96 Z1438 96),(R (R Z5317 u91 91) u106 106),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2266,Z5845,Z2266,Z2266⟩,⟨(R u57 Z2956 57),Z6951,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z4402,(R (R Z7811 u64 64) u128 128),(R (R u15 Z729 15) u31 31)⟩,⟨Z1706,(R Z5426 u91 91),Z1706,Z1706⟩,⟨(R (R Z2501 u111 111) u128 128),(R (R Z6290 u64 64) u128 128),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3331,(R Z7125 u111 111),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3689,(R Z7340 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1039 53),Z4654,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1978,Z5568,Z1978,Z1978⟩,⟨Z2710,Z6749,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z340 4),Z3868,(R Z7503 u31 31),(R u4 Z340 4)⟩,⟨(R Z1282 u91 91),Z5231,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2150,Z5739,Z2150,Z2150⟩,⟨Z2878,Z6861,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z581 68),Z4296,(R (R (R Z7704 u31 31) u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R Z1495 u125 125),Z5338,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 Z2328 109),Z5962,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u57 Z3013 57),(R Z7001 u31 31),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4480 u102 102),(R (R Z7842 u64 64) u128 128),(R u65 Z843 65)⟩,⟨Z1782,(R Z5458 u91 91),Z1782,Z1782⟩,⟨Z2583,Z6362,Z2583,Z2583⟩,⟨Z3424,(R (R Z7166 u64 64) u128 128),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3729,(R Z7392 u111 111),(R u68 Z159 68)⟩,⟨(R u22 Z1101 22),Z4683,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2022,(R Z5659 u102 102),Z2022,Z2022⟩,⟨(R u53 Z2735 53),Z6777,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3930,(R Z7554 u111 111),(R u68 Z378 68)⟩,⟨Z1326,Z5264,Z1326,Z1326⟩,⟨Z2207,(R Z5771 u106 106),Z2207,Z2207⟩,⟨(R Z2911 u128 128),(R Z6892 u31 31),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z4329 u91 91) u106 106),(R Z7745 u111 111),(R u14 Z656 14)⟩,⟨(R u96 Z1527 96),Z5370,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u14 Z2367 14),Z6074,(R u14 Z2367 14),(R u14 Z2367 14)⟩,⟨Z3092,Z7038,Z3092,Z3092⟩⟩,⟨⟨(R Z915 u86 86),(R Z4516 u106 106),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1817,(R Z5479 u91 91),Z1817,Z1817⟩,⟨Z2635,Z6501,Z2635,Z2635⟩,⟨Z3527,(R Z7199 u111 111),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3577,(R Z7261 u31 31),(R u1 Z18 1)⟩,⟨(R Z968 u91 91),(R Z4566 u106 106),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1863 68),(R Z5526 u102 102),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2672,Z6682,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z212 65),Z3797,Z7449,(R u65 Z212 65)⟩,⟨Z1179,(R Z5193 u91 91),Z1179,Z1179⟩,⟨Z2062,(R Z5691 u102 102),Z2062,Z2062⟩,⟨(R u53 (R u22 Z2760 22) 53),(R Z6809 u31 31),(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4238,(R (R Z7622 u64 64) u128 128),(R (R Z488 u78 78) u106 106)⟩,⟨Z1397,Z5299,Z1397,Z1397⟩,⟨Z2243,Z5807,Z2243,Z2243⟩,⟨(R u121 Z2944 121),Z6934,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z678 14),(R Z4374 u102 102),(R Z7789 u31 31),(R u14 Z678 14)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5405,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2465,Z6206,Z2465,Z2465⟩,⟨(R (R Z3206 u125 125) u128 128),Z7078,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3639,Z7297,Z35⟩,⟨(R u68 Z1006 68),Z4599,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1931,(R Z5546 u106 106),Z1931,Z1931⟩,⟨Z2696,(R (R Z6730 u64 64) u128 128),Z2696,Z2696⟩⟩,⟨⟨(R u15 Z301 15),Z3837,Z7479,(R u15 Z301 15)⟩,⟨(R u96 Z1226 96),(R Z5216 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u57 Z2097 57),(R Z5715 u106 106),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u63 (R u53 Z2820 53) 63),Z6846,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4274 u106 106),(R (R Z7672 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z5322 u91 91),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2274,Z5853,Z2274,Z2274⟩,⟨(R u121 Z2977 121),(R Z6962 u31 31),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),Z4410,(R (R Z7817 u64 64) u128 128),(R u15 (R u14 Z759 14) 15)⟩,⟨Z1734,(R (R Z5443 u91 91) u102 102),Z1734,Z1734⟩,⟨(R (R Z2505 u111 111) u128 128),Z6306,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3339,(R Z7134 u111 111),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3707,(R Z7344 u31 31),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),Z4660,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1990,Z5573,Z1990,Z1990⟩,⟨Z2716,(R Z6755 u31 31),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z347 4),Z3876,(R (R Z7521 u64 64) u128 128),(R u4 Z347 4)⟩,⟨Z1296,(R (R Z5248 u102 102) u106 106),Z1296,Z1296⟩,⟨Z2158,Z5747,Z2158,Z2158⟩,⟨Z2891,(R (R Z6873 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z589 68),Z4302,(R (R Z7726 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R Z1499 u125 125),(R Z5356 u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R u109 Z2345 109) u111 111) u125 125),Z5978,(R (R (R u109 Z2345 109) u111 111) u125 125),(R (R (R u109 Z2345 109) u111 111) u125 125)⟩,⟨(R u121 Z3028 121),(R (R Z7006 u31 31) u111 111),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z859,(R Z4493 u102 102),(R (R Z7848 u64 64) u128 128),Z859⟩,⟨Z1793,(R (R Z5464 u91 91) u106 106),Z1793,Z1793⟩,⟨Z2599,Z6418,Z2599,Z2599⟩,⟨Z3454,(R (R Z7172 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3759,Z7398,(R u68 Z163 68)⟩,⟨Z1135,Z4693,Z1135,Z1135⟩,⟨(R Z2027 u111 111),(R (R Z5665 u102 102) u106 106),(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2740 117),Z6781,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4194 u91 91),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u1 Z389 1)⟩,⟨Z1334,(R Z5270 u106 106),Z1334,Z1334⟩,⟨Z2214,(R Z5776 u106 106),Z2214,Z2214⟩,⟨(R u57 Z2918 57),Z6902,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4342 u91 91),(R (R Z7758 u64 64) u128 128),(R u14 Z660 14)⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5376 u106 106),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2406,(R (R Z6098 u64 64) u128 128),Z2406,Z2406⟩,⟨(R Z3099 u128 128),(R Z7044 u31 31),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z924,Z4530,Z924,Z924⟩,⟨(R u4 Z1827 4),(R Z5491 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2647,Z6549,Z2647,Z2647⟩,⟨Z3534,Z7205,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3585,(R Z7275 u111 111),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R Z4573 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u53 Z1877 53),(R Z5530 u102 102),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2678,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z219 65),Z3806,(R Z7457 u31 31),(R u65 Z219 65)⟩,⟨(R u22 Z1183 22),(R Z5198 u106 106),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2073,(R Z5696 u102 102),Z2073,Z2073⟩,⟨(R u117 Z2780 117),(R Z6820 u31 31),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z493,Z4246,(R (R Z7632 u64 64) u128 128),Z493⟩,⟨Z1409,Z5304,Z1409,Z1409⟩,⟨Z2254,Z5812,Z2254,Z2254⟩,⟨(R u57 Z2948 57),Z6941,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4385,(R (R (R (R Z7795 u31 31) u64 64) u111 111) u128 128),(R u15 Z710 15)⟩,⟨(R u1 Z1663 1),Z5412,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2475 u64 64),(R Z6221 u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7086 u31 31),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3671,(R Z7304 u111 111),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),Z4605,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1942,Z5552,Z1942,Z1942⟩,⟨Z2700,Z6737,Z2700,Z2700⟩⟩,⟨⟨(R Z328 u79 79),Z3854,(R (R Z7485 u64 64) u128 128),(R Z328 u79 79)⟩,⟨(R u57 Z1239 57),(R Z5220 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5722,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u117 Z2835 117),(R Z6851 u31 31),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z560 4),Z4278,(R (R (R Z7686 u64 64) u111 111) u128 128),(R u4 Z560 4)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5328 u102 102),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨Z2285,Z5860,Z2285,Z2285⟩,⟨Z2999,(R (R Z6981 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u15 Z767 15),Z4416,(R (R Z7829 u64 64) u128 128),(R u15 Z767 15)⟩,⟨(R Z1761 u102 102),(R (R Z5448 u91 91) u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6322,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3353,(R (R Z7142 u31 31) u111 111),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3713,(R (R Z7361 u64 64) u128 128),(R u4 Z149 4)⟩,⟨(R u22 Z1087 22),Z4664,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2002,Z5578,Z2002,Z2002⟩,⟨(R u53 Z2722 53),Z6764,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3880,(R (R Z7530 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1305,(R Z5253 u102 102),Z1305,Z1305⟩,⟨Z2162,(R Z5755 u106 106),Z2162,Z2162⟩,⟨Z2898,(R Z6878 u111 111),Z2898,Z2898⟩⟩,⟨⟨Z599,Z4306,(R (R Z7732 u64 64) u128 128),Z599⟩,⟨Z1507,(R Z5360 u102 102),Z1507,Z1507⟩,⟨Z2359,Z6006,Z2359,Z2359⟩,⟨Z3072,(R Z7024 u111 111),Z3072,Z3072⟩⟩,⟨⟨(R u22 Z882 22),(R Z4501 u102 102),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1802,(R (R Z5469 u91 91) u106 106),Z1802,Z1802⟩,⟨Z2607,(R (R Z6446 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3462,(R Z7185 u111 111),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3763,(R (R Z7410 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R Z1154 u31 31),Z4701,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2032,(R (R Z5669 u102 102) u106 106),Z2032,Z2032⟩,⟨(R u117 Z2745 117),Z6785,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4209,(R (R Z7577 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1338,(R Z5274 u106 106),Z1338,Z1338⟩,⟨Z2223,(R Z5781 u106 106),Z2223,Z2223⟩,⟨(R u57 Z2927 57),(R Z6908 u31 31),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4353 u91 91),(R (R Z7765 u64 64) u128 128),(R u14 Z665 14)⟩,⟨(R u96 Z1634 96),(R Z5380 u106 106),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u15 Z2410 15),Z6121,(R u15 Z2410 15),(R u15 Z2410 15)⟩,⟨(R Z3103 u128 128),(R (R Z7052 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z932,Z4540,Z932,Z932⟩,⟨(R u4 Z1834 4),(R Z5496 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2658,Z6602,Z2658,Z2658⟩,⟨Z3540,Z7220,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3593,(R Z7284 u111 111),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),(R Z4579 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1909 117),Z5536,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2683,Z6715,Z2683,Z2683⟩⟩,⟨⟨(R u14 Z243 14),Z3826,Z7461,(R u14 Z243 14)⟩,⟨Z1192,Z5205,Z1192,Z1192⟩,⟨(R Z2079 u102 102),(R Z5702 u102 102),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z2806,Z6829,Z2806,Z2806⟩⟩,⟨⟨Z517,Z4257,Z7644,Z517⟩,⟨(R Z1420 u32 32),Z5310,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2261,Z5840,Z2261,Z2261⟩,⟨(R u57 Z2952 57),Z6946,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u15 Z718 15),Z4395,Z7804,(R u15 Z718 15)⟩,⟨(R u65 Z1692 65),(R (R Z5421 u91 91) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2491,Z6234,Z2491,Z2491⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),Z7108,(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3677,(R Z7323 u31 31),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,Z4614,Z1023,Z1023⟩,⟨Z1948,Z5556,Z1948,Z1948⟩,⟨Z2705,Z6744,Z2705,Z2705⟩⟩,⟨⟨(R Z333 u79 79),Z3861,(R Z7492 u31 31),(R Z333 u79 79)⟩,⟨(R u121 Z1270 121),Z5226,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2140,Z5734,Z2140,Z2140⟩,⟨(R u117 Z2848 117),(R (R (R Z6855 u31 31) u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4290,(R Z7697 u31 31),(R u4 Z566 4)⟩,⟨Z1479,Z5334,Z1479,Z1479⟩,⟨(R Z2291 u106 106),Z5869,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u57 Z3003 57),(R Z6992 u31 31),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u96 Z804 96),(R (R Z4473 u102 102) u106 106),Z7835,(R u96 Z804 96)⟩,⟨Z1765,(R (R Z5452 u91 91) u102 102),Z1765,Z1765⟩,⟨Z2560,Z6342,Z2560,Z2560⟩,⟨Z3413,(R Z7149 u111 111),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3719,(R Z7380 u111 111),(R u4 Z154 4)⟩,⟨(R u22 Z1097 22),Z4674,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2009,Z5584,Z2009,Z2009⟩,⟨(R u53 Z2728 53),(R Z6770 u31 31),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3884,(R (R Z7536 u31 31) u111 111),(R u68 Z371 68)⟩,⟨Z1313,(R Z5258 u106 106),Z1313,Z1313⟩,⟨Z2194,(R Z5759 u106 106),Z2194,Z2194⟩,⟨(R Z2907 u128 128),Z6884,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4321 u91 91) u102 102),(R (R Z7738 u31 31) u111 111),(R (R Z646 u78 78) u79 79)⟩,⟨(R u22 (R u14 Z1517 14) 22),Z5366,(R u22 (R u14 Z1517 14) 22),(R u22 (R u14 Z1517 14) 22)⟩,⟨(R u14 Z2363 14),(R (R Z6026 u64 64) u128 128),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨Z3076,(R Z7031 u111 111),Z3076,Z3076⟩⟩,⟨⟨Z905,(R Z4506 u102 102),Z905,Z905⟩,⟨Z1813,(R Z5475 u91 91),Z1813,Z1813⟩,⟨Z2611,Z6474,Z2611,Z2611⟩,⟨Z3489,(R Z7193 u31 31),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3780,Z7428,(R u68 Z171 68)⟩,⟨Z1163,Z4712,Z1163,Z1163⟩,⟨Z2039,(R Z5675 u102 102),Z2039,Z2039⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6790 u111 111),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u65 Z430 65),Z4218,(R Z7588 u31 31),(R u65 Z430 65)⟩,⟨Z1349,Z5281,Z1349,Z1349⟩,⟨Z2235,Z5796,Z2235,Z2235⟩,⟨(R u121 Z2932 121),(R Z6914 u111 111),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4357 u91 91),(R (R Z7773 u31 31) u111 111),(R u14 Z669 14)⟩,⟨(R u96 Z1640 96),Z5388,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6146,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7059 u31 31),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z942,Z4548,Z942,Z942⟩,⟨(R u68 Z1848 68),(R Z5501 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2662,Z6646,Z2662,Z2662⟩,⟨Z3563,Z7236,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3570,Z7253,(R u1 Z9 1)⟩,⟨(R Z964 u91 91),(R Z4562 u106 106),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1859 68),(R (R Z5522 u102 102) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2668,(R (R Z6670 u64 64) u128 128),Z2668,Z2668⟩⟩,⟨⟨(R u65 Z206 65),Z3787,(R Z7441 u111 111),(R u65 Z206 65)⟩,⟨Z1176,Z4722,Z1176,Z1176⟩,⟨Z2055,(R Z5688 u102 102),Z2055,Z2055⟩,⟨(R u53 (R u22 Z2757 22) 53),Z6802,(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩⟩,⟨⟨(R u14 Z459 14),Z4233,(R Z7603 u31 31),(R u14 Z459 14)⟩,⟨(R Z1367 u31 31),Z5295,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R Z2240 u111 111),Z5803,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z2938 121),(R Z6929 u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u14 Z675 14),(R Z4363 u91 91),(R (R Z7784 u31 31) u111 111),(R u14 Z675 14)⟩,⟨(R u96 Z1653 96),Z5401,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2459,Z6174,Z2459,Z2459⟩,⟨Z3203,Z7071,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R (R (R Z7291 u64 64) u111 111) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R Z4584 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1926,(R Z5542 u106 106),Z1926,Z1926⟩,⟨Z2692,(R Z6722 u31 31),Z2692,Z2692⟩⟩,⟨⟨Z281,Z3831,(R (R Z7473 u64 64) u128 128),Z281⟩,⟨(R u96 Z1216 96),(R (R Z5212 u91 91) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u57 Z2086 57),(R Z5711 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u63 (R u53 Z2817 53) 63),Z6840,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R Z4268 u102 102),(R (R Z7657 u31 31) u111 111),(R (R Z545 u79 79) u91 91)⟩,⟨(R u96 Z1439 96),(R Z5318 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2267,Z5847,Z2267,Z2267⟩,⟨(R u121 Z2973 121),Z6952,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z4404,(R Z7812 u111 111),(R (R u15 Z730 15) u31 31)⟩,⟨Z1712,(R Z5427 u91 91),Z1712,Z1712⟩,⟨(R Z2502 u111 111),Z6294,(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3333,(R (R Z7127 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,Z7341,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),Z4657,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1982,Z5569,Z1982,Z1982⟩,⟨Z2713,Z6750,Z2713,Z2713⟩⟩,⟨⟨(R u4 Z341 4),Z3873,(R (R Z7511 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1288,Z5232,Z1288,Z1288⟩,⟨Z2151,Z5741,Z2151,Z2151⟩,⟨(R Z2880 u64 64),(R (R Z6862 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z583 68),Z4297,(R (R Z7711 u64 64) u128 128),(R u68 Z583 68)⟩,⟨(R Z1496 u125 125),(R Z5352 u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u109 Z2330 109),Z5966,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u57 Z3014 57),(R Z7002 u31 31),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4488 u102 102),(R Z7843 u111 111),(R u65 Z845 65)⟩,⟨Z1787,(R Z5460 u91 91),Z1787,Z1787⟩,⟨Z2585,Z6374,Z2585,Z2585⟩,⟨Z3427,(R Z7167 u111 111),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3732,(R (R Z7394 u64 64) u128 128),(R u68 Z160 68)⟩,⟨(R u22 Z1102 22),Z4685,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R Z2024 u111 111),(R Z5660 u102 102),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6778 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3935 u106 106),(R (R Z7556 u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1328,Z5265,Z1328,Z1328⟩,⟨Z2210,(R Z5772 u106 106),Z2210,Z2210⟩,⟨(R u57 Z2914 57),Z6897,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4330 u91 91) u106 106),Z7746,(R u14 Z657 14)⟩,⟨(R u96 Z1530 96),Z5371,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u14 Z2368 14),Z6078,(R u14 Z2368 14),(R u14 Z2368 14)⟩,⟨Z3093,Z7039,Z3093,Z3093⟩⟩,⟨⟨(R Z916 u86 86),Z4517,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1818,(R Z5488 u91 91),Z1818,Z1818⟩,⟨Z2639,Z6514,Z2639,Z2639⟩,⟨Z3530,(R (R Z7201 u64 64) u128 128),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3579,(R (R Z7262 u31 31) u111 111),(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R Z4567 u106 106),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1864 68),(R Z5527 u102 102),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2673,(R (R Z6686 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u65 Z213 65),Z3799,(R Z7450 u111 111),(R u65 Z213 65)⟩,⟨Z1180,Z5194,Z1180,Z1180⟩,⟨Z2064,(R Z5693 u102 102),Z2064,Z2064⟩,⟨(R u53 Z2761 53),Z6810,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z490 u106 106),Z4242,(R (R Z7626 u64 64) u128 128),(R Z490 u106 106)⟩,⟨Z1398,Z5300,Z1398,Z1398⟩,⟨Z2245,Z5808,Z2245,Z2245⟩,⟨(R (R u121 Z2945 121) u125 125),Z6936,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u15 Z706 15),Z4378,(R (R (R Z7790 u31 31) u64 64) u128 128),(R u15 Z706 15)⟩,⟨(R (R u96 Z1657 96) u128 128),Z5408,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2467,Z6210,Z2467,Z2467⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z7079 u111 111),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3642,(R Z7298 u31 31),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z4600,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1935,(R Z5547 u106 106),Z1935,Z1935⟩,⟨Z2697,Z6732,Z2697,Z2697⟩⟩,⟨⟨Z310,Z3839,(R Z7480 u111 111),Z310⟩,⟨(R u96 Z1228 96),(R Z5217 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5718,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u63 (R u53 Z2821 53) 63),(R (R Z6847 u64 64) u128 128),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4275 u106 106),(R (R Z7677 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z5323 u91 91),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2275,Z5855,Z2275,Z2275⟩,⟨(R u121 Z2979 121),(R (R Z6970 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),Z4412,(R (R Z7822 u64 64) u128 128),(R u15 (R u14 Z760 14) 15)⟩,⟨Z1735,(R (R (R Z5444 u91 91) u102 102) u106 106),Z1735,Z1735⟩,⟨(R Z2506 u128 128),Z6310,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3341,(R (R Z7136 u64 64) u128 128),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3708,(R Z7350 u111 111),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),Z4661,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1995,Z5574,Z1995,Z1995⟩,⟨Z2717,Z6760,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z351 4),Z3877,(R Z7522 u31 31),(R u4 Z351 4)⟩,⟨Z1299,(R Z5249 u102 102),Z1299,Z1299⟩,⟨Z2159,Z5748,Z2159,Z2159⟩,⟨Z2892,Z6874,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z590 68),Z4303,(R Z7727 u111 111),(R u68 Z590 68)⟩,⟨Z1500,(R Z5357 u102 102),Z1500,Z1500⟩,⟨(R (R u109 Z2346 109) u125 125),Z5989,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R u121 Z3039 121),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z864,(R Z4494 u102 102),(R (R (R Z7850 u64 64) u111 111) u128 128),Z864⟩,⟨Z1796,(R (R Z5466 u91 91) u106 106),Z1796,Z1796⟩,⟨Z2600,Z6422,Z2600,Z2600⟩,⟨Z3455,Z7173,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3760,Z7401,(R u68 Z164 68)⟩,⟨(R Z1151 u31 31),Z4694,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R Z2028 u111 111),(R (R Z5666 u102 102) u106 106),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2741 117),Z6782,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4196 u91 91),Z7567,(R u65 Z415 65)⟩,⟨Z1335,(R Z5271 u106 106),Z1335,Z1335⟩,⟨Z2215,(R Z5777 u106 106),Z2215,Z2215⟩,⟨(R u57 Z2920 57),Z6903,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4345 u91 91),(R Z7760 u111 111),(R u14 Z661 14)⟩,⟨(R u96 Z1581 96),(R Z5377 u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u63 Z2407 63),Z6106,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨(R Z3100 u128 128),Z7046,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z926,Z4533,Z926,Z926⟩,⟨(R u4 Z1828 4),(R Z5492 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2648,(R (R Z6565 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3536,(R Z7206 u31 31),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3586,(R (R Z7277 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R Z4574 u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u53 Z1881 53),(R Z5532 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2679,(R (R Z6709 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨Z225,Z3808,(R (R Z7458 u31 31) u111 111),Z225⟩,⟨(R u22 Z1185 22),Z5201,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2076,(R Z5698 u102 102),Z2076,Z2076⟩,⟨(R u117 Z2781 117),Z6821,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u15 Z500 15),Z4248,Z7641,(R u15 Z500 15)⟩,⟨(R Z1415 u32 32),Z5305,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2256,Z5814,Z2256,Z2256⟩,⟨(R u57 Z2949 57),Z6942,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u15 Z712 15),Z4386,(R (R (R Z7796 u31 31) u64 64) u128 128),(R u15 Z712 15)⟩,⟨(R u1 Z1666 1),Z5413,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2477 u64 64),(R Z6222 u111 111),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),Z7091,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3672,(R (R Z7306 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),Z4608,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1945,Z5553,Z1945,Z1945⟩,⟨Z2701,Z6738,Z2701,Z2701⟩⟩,⟨⟨(R Z329 u79 79),Z3858,(R (R (R Z7487 u64 64) u111 111) u128 128),(R Z329 u79 79)⟩,⟨(R u57 Z1242 57),(R Z5223 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5723,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u117 Z2836 117),(R Z6852 u31 31),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z561 4),Z4285,(R (R Z7687 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1474,(R Z5330 u106 106),Z1474,Z1474⟩,⟨Z2287,Z5863,Z2287,Z2287⟩,⟨(R u63 (R u57 Z3000 57) 63),(R Z6983 u31 31),(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨(R u14 Z771 14),(R Z4469 u102 102),(R (R (R Z7831 u64 64) u111 111) u128 128),(R u14 Z771 14)⟩,⟨(R Z1762 u106 106),(R (R Z5449 u91 91) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6330,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3355,(R Z7143 u31 31),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3715,(R Z7366 u31 31),(R u4 Z150 4)⟩,⟨(R u22 Z1088 22),Z4665,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2003,Z5579,Z2003,Z2003⟩,⟨(R u53 Z2724 53),Z6766,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3881,(R Z7531 u31 31),(R u68 Z365 68)⟩,⟨Z1310,(R Z5254 u102 102),Z1310,Z1310⟩,⟨Z2189,(R Z5756 u106 106),Z2189,Z2189⟩,⟨Z2901,(R (R Z6880 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4308,(R Z7733 u31 31),(R u15 (R u14 Z602 14) 15)⟩,⟨(R u22 (R u14 Z1508 14) 22),(R Z5361 u102 102),(R u22 (R u14 Z1508 14) 22),(R u22 (R u14 Z1508 14) 22)⟩,⟨Z2360,(R Z6018 u111 111),Z2360,Z2360⟩,⟨(R Z3073 u64 64),(R (R Z7026 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z888,(R Z4502 u102 102),Z888,Z888⟩,⟨Z1803,(R (R Z5470 u91 91) u106 106),Z1803,Z1803⟩,⟨Z2608,Z6462,Z2608,Z2608⟩,⟨Z3465,(R (R Z7187 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3775,(R Z7414 u31 31),(R u68 Z168 68)⟩,⟨(R Z1155 u31 31),Z4702,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2033,(R (R Z5670 u102 102) u106 106),Z2033,Z2033⟩,⟨(R u117 Z2747 117),Z6787,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4211,(R Z7579 u31 31),(R u65 Z424 65)⟩,⟨Z1339,(R Z5275 u106 106),Z1339,Z1339⟩,⟨Z2224,(R Z5783 u106 106),Z2224,Z2224⟩,⟨(R u57 Z2928 57),Z6909,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4354 u91 91),(R (R (R Z7767 u64 64) u111 111) u128 128),(R u14 Z666 14)⟩,⟨(R u96 Z1635 96),Z5383,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6122,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3104 u128 128),Z7053,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z935,Z4543,Z935,Z935⟩,⟨(R u4 Z1836 4),(R Z5497 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2659,(R (R Z6626 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3543,(R Z7224 u111 111),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3594,(R (R Z7286 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R Z4580 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5537,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2684,Z6716,Z2684,Z2684⟩⟩,⟨⟨(R u22 (R u14 Z248 14) 22),Z3827,(R Z7465 u111 111),(R u22 (R u14 Z248 14) 22)⟩,⟨(R u22 Z1198 22),Z5206,(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨(R Z2080 u102 102),(R Z5703 u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u53 Z2807 53),(R Z6830 u31 31),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z523,Z4258,(R Z7649 u111 111),Z523⟩,⟨(R u96 Z1431 96),(R Z5313 u91 91),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2263,Z5841,Z2263,Z2263⟩,⟨(R u57 Z2953 57),Z6948,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u15 Z720 15),Z4397,Z7806,(R u15 Z720 15)⟩,⟨(R u65 Z1694 65),(R Z5422 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2493,Z6246,Z2493,Z2493⟩,⟨Z3317,(R Z7109 u31 31),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3680,(R Z7329 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 (R u22 Z1027 22) 53),Z4616,(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨Z1949,Z5557,Z1949,Z1949⟩,⟨Z2706,(R Z6745 u111 111),Z2706,Z2706⟩⟩,⟨⟨Z334,Z3862,Z7494,Z334⟩,⟨(R u121 Z1271 121),Z5228,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2145,Z5735,Z2145,Z2145⟩,⟨(R Z2857 u127 127),Z6857,(R Z2857 u127 127),(R Z2857 u127 127)⟩⟩,⟨⟨(R u68 Z574 68),Z4291,(R Z7700 u31 31),(R u68 Z574 68)⟩,⟨Z1481,Z5335,Z1481,Z1481⟩,⟨(R Z2292 u106 106),Z5954,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u63 (R u57 Z3010 57) 63),Z6997,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R Z4474 u102 102) u106 106),(R (R Z7836 u64 64) u128 128),(R (R Z806 u78 78) u79 79)⟩,⟨Z1771,(R (R Z5454 u91 91) u106 106),Z1771,Z1771⟩,⟨Z2576,(R (R Z6346 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3417,(R (R Z7151 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3721,(R Z7385 u111 111),(R u4 Z156 4)⟩,⟨(R u22 Z1098 22),Z4678,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2010,(R (R Z5653 u102 102) u106 106),Z2010,Z2010⟩,⟨(R u53 Z2729 53),Z6774,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3885,(R Z7537 u31 31),(R u68 Z372 68)⟩,⟨Z1315,Z5259,Z1315,Z1315⟩,⟨Z2196,(R Z5768 u106 106),Z2196,Z2196⟩,⟨Z2908,Z6885,Z2908,Z2908⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4322 u91 91) u102 102),(R Z7739 u31 31),(R u14 Z653 14)⟩,⟨(R u22 Z1518 22),Z5367,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u14 Z2364 14),Z6042,(R u14 Z2364 14),(R u14 Z2364 14)⟩,⟨(R Z3078 u64 64),(R (R Z7033 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z911 u86 86),(R Z4508 u102 102),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1814,(R Z5476 u91 91),Z1814,Z1814⟩,⟨Z2613,(R (R Z6490 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3495,Z7194,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3782,(R Z7431 u111 111),(R u68 Z172 68)⟩,⟨Z1165,Z4713,Z1165,Z1165⟩,⟨Z2042,(R Z5676 u102 102),Z2042,Z2042⟩,⟨Z2753,(R (R Z6792 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z431 65),Z4219,(R (R Z7596 u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1355,Z5282,Z1355,Z1355⟩,⟨(R Z2236 u111 111),Z5798,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z2933 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4358 u91 91),(R (R (R Z7775 u31 31) u64 64) u128 128),(R u14 Z670 14)⟩,⟨(R u96 Z1643 96),Z5397,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6153,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7064,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z944,(R Z4553 u106 106),Z944,Z944⟩,⟨(R u68 Z1851 68),(R Z5503 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2663,(R (R Z6650 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3564,(R (R Z7237 u64 64) u128 128),Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39631 ok39631)
