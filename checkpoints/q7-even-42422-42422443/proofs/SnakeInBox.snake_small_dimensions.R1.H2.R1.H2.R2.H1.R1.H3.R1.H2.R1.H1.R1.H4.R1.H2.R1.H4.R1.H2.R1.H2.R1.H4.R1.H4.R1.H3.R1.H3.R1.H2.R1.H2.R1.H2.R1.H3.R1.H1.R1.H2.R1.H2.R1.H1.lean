import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s40651 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3506497) (lf 107762474844186) (lf 286731)) (node (lf 100617059360931) (lf 963883575726948357) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027399365) (lf 9371972910223507357750) (lf 14027399365) (lf 14027399365)) (node (lf 128108608413863) (lf 6051171644292049518604) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624254603) (lf 3457393) (lf 8117360116132747804708) (lf 13624254603)) (node (lf 11142328842871013425166) (lf 1144052852877934716) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 131406606508239) (lf 9372081008709192351820) (lf 131406606508239) (lf 131406606508239)) (node (lf 15906676941) (lf 7969669057857863204878) (lf 15906676941) (lf 15906676941))) (node (node (lf 7748434236364146507923) (lf 131950321729580) (lf 999920075367219248) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 1135030259721961516) (lf 105015777091763) (lf 105015777091763)) (node (lf 12544308438262711205956) (lf 1022408384407977998) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 8389566517) (lf 127552879132686) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832607393) (lf 837769595309211702) (lf 114362363281476) (lf 14832607393)) (node (lf 4094107681) (lf 1135009369000722484) (lf 4094107681) (lf 4094107681)) (node (lf 15101321423) (lf 1022418281623388198) (lf 15101321423) (lf 15101321423)) (node (lf 3195149) (lf 7969714098252183502870) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3457359) (lf 7674638256163890004000) (lf 1597587)) (node (lf 7046766629) (lf 1026938371845161046) (lf 7046766629) (lf 7046766629)) (node (lf 1663171) (lf 8486430117691059191866) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 87970325725196) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5301739535) (lf 3473789) (lf 8117450188125295378468) (lf 5301739535)) (node (lf 8781442908838841073806) (lf 117653515960364) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62127843434573) (lf 8486511197877514797142) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175194319) (lf 7674566188674247294990) (lf 16175194319) (lf 16175194319))) (node (node (lf 963853893275631750) (lf 918829990421299246) (lf 114361557975096) (lf 963853893275631750)) (node (lf 3825655849) (lf 1144009971319865390) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631447) (lf 1022418280415428628) (lf 122609976631447) (lf 122609976631447)) (node (lf 15638143161) (lf 87970862596116) (lf 15638143161) (lf 15638143161))) (node (node (lf 157232310468622) (lf 1135007170716205110) (lf 999917878491414608) (lf 157232310468622)) (node (lf 1613893) (lf 1135024762163740724) (lf 1613893) (lf 1613893)) (node (lf 12986944727638820388896) (lf 1022435874480783408) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3162395) (lf 101165136543766) (lf 3162395) (lf 3162395)))) (node (node (node (lf 581639) (lf 3227993) (lf 972881983854805024) (lf 581639)) (node (lf 3020251171) (lf 1135030260460388448) (lf 3020251171) (lf 3020251171)) (node (lf 114912724082885) (lf 9298185936127558189114) (lf 114912724082885) (lf 114912724082885)) (node (lf 909411) (lf 855787292689137676) (lf 909411) (lf 909411))) (node (node (lf 3288473615) (lf 138547391594503) (lf 8117414160427787976742) (lf 3288473615)) (node (lf 131953275027624) (lf 1144014369366392876) (lf 131953275027624) (lf 131953275027624)) (node (lf 132506252353743) (lf 8855473106447699329120) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074449) (lf 999895883829346318) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12416393367) (lf 1135002772669693998) (lf 8117504244514963456060) (lf 12416393367)) (node (lf 103916399648923) (lf 9298077843139431333934) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384921) (lf 1044959918186889238) (lf 14564384921) (lf 14564384921)) (node (lf 139104597410012) (lf 7969840197942238478356) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 12013838499) (lf 1035930177937129530) (lf 12013838499) (lf 12013838499)) (node (lf 56630151012419) (lf 7527109351664846848054) (lf 56630151012419) (lf 56630151012419)) (node (lf 1013431976714764448) (lf 1022435875286089788) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3522861) (lf 8560181045397803286550) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384581) (lf 3359079) (lf 999913477223612448) (lf 1384581)) (node (lf 33538124849165) (lf 1080990363332509798) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132620) (lf 8486466156383682871372) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1071986468854513834) (lf 5534689832924518449166) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 14027071633) (lf 112159246352428) (lf 855787295105056816) (lf 14027071633)) (node (lf 33538930286613) (lf 1135019264605519916) (lf 33538930286613) (lf 33538930286613)) (node (lf 712787) (lf 1022407284762116108) (lf 712787) (lf 712787)) (node (lf 974947) (lf 8117450176030667472910) (lf 974947) (lf 974947))) (node (node (lf 1532059) (lf 123154362794036) (lf 990906279982235728) (lf 1532059)) (node (lf 4094074925) (lf 9298239972726016966702) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 1022435873407041568) (lf 1810525) (lf 1810525)) (node (lf 3162371) (lf 6936669408524805292054) (lf 3162371) (lf 3162371))) (node (node (lf 125355399856260) (lf 1026932874152804428) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486466157489704943750) (lf 8412643139197063512118) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307766132901) (lf 15235334214) (lf 130307766132901) (lf 130307766132901)) (node (lf 3424567) (lf 7674566195271317061658) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 114359544709146) (lf 1138821)) (node (lf 6715398561535624495238) (lf 1026933973664432206) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638077641) (lf 9372026953419035902006) (lf 15638077641) (lf 15638077641)) (node (lf 1044962122311188646) (lf 6051198665889813790732) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 11476885643) (lf 3391859) (lf 8560118002699601379364) (lf 11476885643)) (node (lf 97318524510351) (lf 918829986595848236) (lf 97318524510351) (lf 97318524510351)) (node (lf 122609439694991) (lf 8855446074954330406990) (lf 122609439694991) (lf 122609439694991)) (node (lf 7584211047) (lf 6493947546356924235790) (lf 7584211047) (lf 7584211047))) (node (node (lf 10268876947) (lf 138547525812268) (lf 855787295641927736) (lf 10268876947)) (node (lf 105015777091735) (lf 1135032458745249836) (lf 105015777091735) (lf 105015777091735)) (node (lf 12544308438262711091220) (lf 124807321600014) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 2072821) (lf 7674521155976508391444) (lf 2072821) (lf 2072821))) (node (node (lf 14832607373) (lf 1008906381015384118) (lf 120959433146436) (lf 14832607373)) (node (lf 175925887434800) (lf 1008918473160097844) (lf 175925887434800) (lf 175925887434800)) (node (lf 140202833862863) (lf 936839988602601510) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162383) (lf 87970996813846) (lf 3162383) (lf 3162383)))) (node (node (node (lf 106501) (lf 3260753) (lf 96767761055776) (lf 106501)) (node (lf 11342766245) (lf 1135024762163740677) (lf 11342766245) (lf 11342766245)) (node (lf 51132458688581) (lf 8265105217603160948794) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789388489) (lf 7231862344203410636812) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5301985295) (lf 3383707) (lf 114360215797796) (lf 5301985295)) (node (lf 1450033) (lf 131948911951916) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 8486529212276024311894) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911023) (lf 87970459942926) (lf 16040911023) (lf 16040911023))) (node (node (lf 1677910037) (lf 963865986829303854) (lf 127555697705016) (lf 1677910037)) (node (lf 12416639145) (lf 7600896323561772761134) (lf 12416639145) (lf 12416639145)) (node (lf 999917878962176150) (lf 1022431474555158548) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 134155989614776) (lf 7231862348601457147924) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 6509830169) (lf 918836587491065914) (lf 120960238452816) (lf 6509830169)) (node (lf 97926681079912863791333380) (lf 1080987063388209204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025212121) (lf 11811971120) (lf 123710025212121) (lf 123710025212121)) (node (lf 3227941) (lf 103364159832086) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1630343) (lf 3408225) (lf 7305793446681575456800) (lf 1630343)) (node (lf 3959775267) (lf 1035953267547095140) (lf 3959775267) (lf 3959775267)) (node (lf 112713566560397) (lf 9371981919621785370682) (lf 112713566560397) (lf 112713566560397)) (node (lf 614443) (lf 12751831052) (lf 614443) (lf 614443))) (node (node (lf 5435957261) (lf 95666571690028) (lf 936853187238428710) (lf 5435957261)) (node (lf 131953274978448) (lf 1008908577555300396) (lf 131953274978448) (lf 131953274978448)) (node (lf 132505178579145) (lf 9372026976508780085344) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856689) (lf 855787292823355406) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14563877013) (lf 100064618266676) (lf 118759872987196) (lf 14563877013)) (node (lf 855787295844221098) (lf 9298086850338686091310) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14967087315) (lf 1022431474957811738) (lf 14967087315) (lf 14967087315)) (node (lf 1139544861982818492) (lf 7674728321559367811092) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 8338730055520019054755) (lf 1135009369000722437) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 8486340043499488362550) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 827491) (lf 15235252284) (lf 827491) (lf 827491)) (node (lf 3457327) (lf 114359276273686) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1646737) (lf 3506535) (lf 8560280130087163756576) (lf 1646737)) (node (lf 90673421184014633310388236) (lf 1135033558995271782) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535523106831) (lf 8412724216084984234060) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194637) (lf 855765302590472206) (lf 7584194637) (lf 7584194637))) (node (node (lf 1543675923) (lf 117653515894789) (lf 103365904662576) (lf 1543675923)) (node (lf 64324987297813) (lf 1026933971449659436) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134467) (lf 1022424876948422668) (lf 14430134467) (lf 14430134467)) (node (lf 679987) (lf 8117459183229922230286) (lf 679987) (lf 679987))) (node (node (lf 14832378011) (lf 125353386082356) (lf 14497071192) (lf 14832378011)) (node (lf 16980091067) (lf 963870381587218484) (lf 16980091067) (lf 16980091067)) (node (lf 8389369933) (lf 15235022880) (lf 8389369933) (lf 8389369933)) (node (lf 3416479) (lf 7969687076654419230742) (lf 3416479) (lf 3416479))) (node (node (lf 56628540153895) (lf 1035940073541779532) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973286983) (lf 8265105215404137693238) (lf 5973286983) (lf 5973286983)) (node (lf 134705543946405) (lf 15235416144) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309881) (lf 87971265249306) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1138823) (lf 3342663) (lf 14899429402) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1080977169192976462) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5302231115) (lf 8265060181606887161914) (lf 5302231115) (lf 5302231115)) (node (lf 57731273498697) (lf 81373255860236) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9887652990688889487364) (lf 3252619) (lf 8117414159328276348964) (lf 9887652990688889487364)) (node (lf 131404458762415) (lf 1026916379263352876) (lf 131404458762415) (lf 131404458762415)) (node (lf 8781650092566125297862) (lf 9371972923417646891086) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523735143) (lf 7674539167076483022862) (lf 8523735143) (lf 8523735143))) (node (node (lf 5838675991) (lf 139647037456428) (lf 936853188446388280) (lf 5838675991)) (node (lf 100617327796375) (lf 1135039055815114796) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104419557713788950) (lf 1022431474152505358) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523800663) (lf 84672327663636) (lf 8523800663) (lf 8523800663))) (node (node (lf 990895282853200012) (lf 1035927978779656246) (lf 114362497499206) (lf 990895282853200012)) (node (lf 1597507) (lf 1135019264605519924) (lf 1597507) (lf 1597507)) (node (lf 140202699579599) (lf 846773493613166640) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195157) (lf 7305658333195195957270) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1155205) (lf 3424597) (lf 855787294031314976) (lf 1155205)) (node (lf 11879653541) (lf 1144031962022789206) (lf 11879653541) (lf 11879653541)) (node (lf 44535388872717) (lf 9371909862027747311674) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175145161) (lf 6936768482219049484300) (lf 16175145161) (lf 16175145161))) (node (node (lf 783705509597364358) (lf 3506559) (lf 120957285662756) (lf 783705509597364358)) (node (lf 7583703087) (lf 918834384642424876) (lf 7583703087) (lf 7583703087)) (node (lf 101553901350691461298454544) (lf 8855473100950141190230) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 9372026984762097385646) (lf 855775198195269646) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 2214797333) (lf 1035923578652311557) (lf 990896384243367996) (lf 2214797333)) (node (lf 11585104750433446281258) (lf 8486340039101441851438) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1777753) (lf 15234924564) (lf 1777753) (lf 1777753)) (node (lf 1007675) (lf 90169885884436) (lf 1007675) (lf 1007675))) (node (node (lf 15100813465) (lf 963872580610506757) (lf 120960775323736) (lf 15100813465)) (node (lf 918844288368394372) (lf 1135032458745249844) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 123710025179297) (lf 124807321944120) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211559) (lf 990896381693231126) (lf 3211559) (lf 3211559)))) (node (node (node (lf 79791760605869320014184452) (lf 3514795) (lf 107762877497376) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 1080989263955099748) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 7896134317226884448332) (lf 121510062301325) (lf 121510062301325)) (node (lf 1941707) (lf 108861046964236) (lf 1941707) (lf 1941707))) (node (node (lf 9731956877) (lf 100059182366725) (lf 108862791794726) (lf 9731956877)) (node (lf 3959873587) (lf 1135009369000722476) (lf 3959873587) (lf 3959873587)) (node (lf 132506252353681) (lf 9372081021903331885156) (lf 132506252353681) (lf 132506252353681)) (node (lf 1085498367919587504) (lf 882809990099271694) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1269787) (lf 112159112134708) (lf 14899707964) (lf 1269787)) (node (lf 855786745484361882) (lf 9298122879135705120814) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14967005339) (lf 1022408385615937568) (lf 14967005339) (lf 14967005339)) (node (lf 210015244730486) (lf 108861583835156) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 88253503491431971867082756) (lf 1144016568860000314) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118211393151171) (lf 7896125297933001785398) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859779) (lf 15235530942) (lf 1859779) (lf 1859779)) (node (lf 3309873) (lf 120956346138646) (lf 3309873) (lf 3309873)))) (node (node (node (lf 7379454317793767374980) (lf 3391851) (lf 6789149506826970382372) (lf 7379454317793767374980)) (node (lf 1433647) (lf 1135039055815114757) (lf 1433647) (lf 1433647)) (node (lf 12322920481182758551566) (lf 9371954907919625748556) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7315693613) (lf 5903633721598635327502) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403094675) (lf 123154362794028) (lf 122058542809136) (lf 10403094675)) (node (lf 93091568025196665124454420) (lf 1026938369496236076) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6241804357) (lf 1022438071088152588) (lf 6241804357) (lf 6241804357)) (node (lf 2007219) (lf 999913476015652878) (lf 2007219) (lf 2007219))) (node (node (lf 12684845197) (lf 131950321729588) (lf 15570813032) (lf 12684845197)) (node (lf 140200551866543) (lf 1144014369366392884) (lf 140200551866543) (lf 140200551866543)) (node (lf 16980353229) (lf 1022420480512458788) (lf 16980353229) (lf 16980353229)) (node (lf 3383707) (lf 6051252714582900473878) (lf 3383707) (lf 3383707))) (node (node (lf 88858040197222780681601030) (lf 1135019264605519877) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028805) (lf 8412724203990356328502) (lf 7047028805) (lf 7047028805)) (node (lf 9003056068993060733092) (lf 15235481688) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3473723) (lf 999895884634652698) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1204363) (lf 3490125) (lf 7231862355198526914592) (lf 1204363)) (node (lf 3825541159) (lf 1135020364855738446) (lf 3825541159) (lf 3825541159)) (node (lf 13758980235) (lf 9298077849736501100602) (lf 13758980235) (lf 13758980235)) (node (lf 132506789404901) (lf 6493974566855176880140) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13758505101) (lf 3375485) (lf 12752027684) (lf 13758505101)) (node (lf 105015105872015) (lf 100059182432300) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125265038) (lf 9298239990318203011150) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735087) (lf 6493974567954688507918) (lf 8523735087) (lf 8523735087))) (node (node (lf 84023517546404981246148614) (lf 819750798753185838) (lf 107764488110136) (lf 84023517546404981246148614)) (node (lf 828762948696850582) (lf 963865983540690990) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 122610110881991) (lf 15234875406) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 7305631310497920057364) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214813711) (lf 1080963973643681799) (lf 999920076843614278) (lf 2214813711)) (node (lf 14161584323) (lf 1080977167783411764) (lf 14161584323) (lf 14161584323)) (node (lf 53332555800609) (lf 882802292242808880) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162391) (lf 8117360108436166410262) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1105927) (lf 3408215) (lf 999902482107170848) (lf 1105927)) (node (lf 15637815465) (lf 1035951068658057312) (lf 15637815465) (lf 15637815465)) (node (lf 59928551661581) (lf 9298167921729048674362) (lf 59928551661581) (lf 59928551661581)) (node (lf 893027) (lf 96766418878476) (lf 893027) (lf 893027))) (node (node (lf 927837190347636870) (lf 9060122629) (lf 855785095410679846) (lf 927837190347636870)) (node (lf 91882494582086001678942224) (lf 1026920777309929516) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178595533) (lf 8486529217773582450784) (lf 132505178595533) (lf 132505178595533)) (node (lf 13577312605488510992464) (lf 855780695753490446) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972959257) (lf 1080959577006932014) (lf 8117450201319434911804) (lf 5972959257)) (node (lf 11585104749883086422042) (lf 7600977388355065577518) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12691792317210438467608) (lf 1022425977131155478) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14020088513050675216444) (lf 96766955749396) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 2617548835) (lf 1026922976333217797) (lf 127558113624156) (lf 2617548835)) (node (lf 1026932878649892996) (lf 1144040757645852724) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709890896033) (lf 15235219512) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391789) (lf 8117450180428713984022) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1384583) (lf 3424613) (lf 999907979665391648) (lf 1384583)) (node (lf 33538124898317) (lf 1144039658134208517) (lf 33538124898317) (lf 33538124898317)) (node (lf 130305886822541) (lf 9298086866831360507980) (lf 130305886822541) (lf 130305886822541)) (node (lf 1958059) (lf 999920072951300108) (lf 1958059) (lf 1958059))) (node (node (lf 10805715085) (lf 102263507337260) (lf 14899527718) (lf 10805715085)) (node (lf 12550824099) (lf 1008918473160097836) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906966672) (lf 9372081028500401651824) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1085497268139327664) (lf 990896381156360206) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12550627475) (lf 113258757996596) (lf 13154893892) (lf 12550627475)) (node (lf 8389107771) (lf 9371954891426951331886) (lf 8389107771) (lf 8389107771)) (node (lf 122060556353690) (lf 124807321747488) (lf 122060556353690) (lf 122060556353690)) (node (lf 17114710238) (lf 999920073488171028) (lf 17114710238) (lf 17114710238))) (node (node (lf 88255274414894044227608580) (lf 963882476215304199) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7896134315035445444742) (lf 8855355989767643299894) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280644) (lf 1022431477910601798) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3473717) (lf 6493974574551758274586) (lf 3473717) (lf 3473717)))) (node (node (node (lf 5033271307) (lf 3285391) (lf 6936768495413189017636) (lf 5033271307)) (node (lf 25841409253391) (lf 1144046255673950320) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609573945547) (lf 9298194953222417596492) (lf 122609573945547) (lf 122609573945547)) (node (lf 16175177957) (lf 855766402102116366) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013723795) (lf 125353386082348) (lf 108863462883376) (lf 12013723795)) (node (lf 11437512781245968695334) (lf 1144031961552699436) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 6241853461) (lf 1022399588314824718) (lf 6241853461) (lf 6241853461)) (node (lf 134155586912434) (lf 999920073085517838) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 12684894357) (lf 138547525812276) (lf 8560181070686570725444) (lf 12684894357)) (node (lf 139650796044470) (lf 1008908577555300404) (lf 139650796044470) (lf 139650796044470)) (node (lf 15101305037) (lf 1022431475628900388) (lf 15101305037) (lf 15101305037)) (node (lf 3260681) (lf 855771900197208086) (lf 3260681) (lf 3260681))) (node (node (lf 88859811120685952352403462) (lf 1144026463994478597) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 9371954895824997842998) (lf 13490512069) (lf 13490512069)) (node (lf 57731273252903) (lf 1859806) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375425) (lf 103364428267546) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 548875) (lf 3522881) (lf 999907979262738458) (lf 548875)) (node (lf 127005338427555) (lf 963883579015348302) (lf 127005338427555) (lf 127005338427555)) (node (lf 14564270277) (lf 8855473083357955145782) (lf 14564270277) (lf 14564270277)) (node (lf 1071984270166999238) (lf 7231763265011608305676) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 10403045515) (lf 3482023) (lf 96768029491236) (lf 10403045515)) (node (lf 11142328842320922066958) (lf 95661001654316) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 122609573945487) (lf 8855401038958056620110) (lf 122609573945487) (lf 122609573945487)) (node (lf 16980484301) (lf 8117243010447808053262) (lf 16980484301) (lf 16980484301))) (node (node (lf 3556941843) (lf 131950455947308) (lf 120958090969136) (lf 3556941843)) (node (lf 101717107957927) (lf 1144037459110920236) (lf 101717107957927) (lf 101717107957927)) (node (lf 12544200349672228290580) (lf 1022413881966198798) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 958565) (lf 5682272796012252938260) (lf 958565) (lf 958565))) (node (node (lf 12684796045) (lf 918834388467810358) (lf 999917877686108228) (lf 12684796045)) (node (lf 4094042145) (lf 1144016568389681204) (lf 4094042145) (lf 4094042145)) (node (lf 17114603743) (lf 1022420480646676518) (lf 17114603743) (lf 17114603743)) (node (lf 3244301) (lf 8117288050842128351254) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597603) (lf 3490127) (lf 7969786161343779700768) (lf 1597603)) (node (lf 3825606697) (lf 1035945571099918422) (lf 3825606697) (lf 3825606697)) (node (lf 1663115) (lf 8855364999165921312826) (lf 1663115) (lf 1663115)) (node (lf 15638257865) (lf 6125057699778824273932) (lf 15638257865) (lf 15638257865))) (node (node (lf 3154239499) (lf 3506557) (lf 8560172045895129923620) (lf 3154239499)) (node (lf 8781505959783715651726) (lf 123151745187884) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412361) (lf 8855446079352376918102) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175194287) (lf 7969714093854136991758) (lf 16175194287) (lf 16175194287))) (node (node (lf 7896026202252887867526) (lf 918829986595848199) (lf 118759604551736) (lf 7896026202252887867526)) (node (lf 3825639465) (lf 8412535048407959912494) (lf 3825639465) (lf 3825639465)) (node (lf 118211661586583) (lf 1022420479438716948) (lf 118211661586583) (lf 118211661586583)) (node (lf 16376463576) (lf 6125057704176870785044) (lf 16376463576) (lf 16376463576))) (node (node (lf 157232310435854) (lf 1144014369836744758) (lf 118761215164496) (lf 157232310435854)) (node (lf 6778560579) (lf 1144031961552699444) (lf 6778560579) (lf 6778560579)) (node (lf 1585320401323098144) (lf 1022438073504071728) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3359007) (lf 855787293360226326) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1171591) (lf 3277145) (lf 990896382364319776) (lf 1171591)) (node (lf 3959791659) (lf 1144037459580928096) (lf 3959791659) (lf 3959791659)) (node (lf 121510062301387) (lf 9371972912422530613306) (lf 121510062301387) (lf 121510062301387)) (node (lf 909355) (lf 8117414146134136815628) (lf 909355) (lf 909355))) (node (node (lf 5435957263) (lf 139647037456389) (lf 103365233573926) (lf 5435957263)) (node (lf 1080961229026295952) (lf 918836583665713196) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085573265) (lf 9298194964217533874272) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192074417) (lf 96766553096206) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14563877015) (lf 1144009971790233646) (lf 114361826410556) (lf 14563877015)) (node (lf 105015911276715) (lf 9371864819434403758126) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272265) (lf 15234940950) (lf 15101272265) (lf 15101272265)) (node (lf 139104597409980) (lf 8117414150532183326740) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 11476983971) (lf 1080966172666970117) (lf 11476983971) (lf 11476983971)) (node (lf 56630687883331) (lf 7600896327959819272246) (lf 56630687883331) (lf 56630687883331)) (node (lf 1013431976714698912) (lf 122058407960636) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3359023) (lf 108861718052886) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1646725) (lf 3408231) (lf 114359947362336) (lf 1646725)) (node (lf 59926403915789) (lf 1080990363466727526) (lf 59926403915789) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 8855401037858544992332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 5682263785514463297550) (lf 1941613) (lf 1941613))) (node (node (lf 14027202705) (lf 113254932512773) (lf 7231970450385677025328) (lf 14027202705)) (node (lf 31339638464533) (lf 1144026463994478636) (lf 31339638464533) (lf 31339638464533)) (node (lf 680003) (lf 1022413881831981068) (lf 680003) (lf 680003)) (node (lf 974931) (lf 999906878945787918) (lf 974931) (lf 974931))) (node (node (lf 10805797013) (lf 125351036878853) (lf 13960200272) (lf 10805797013)) (node (lf 8389107765) (lf 9372026949020989390894) (lf 8389107765) (lf 8389107765)) (node (lf 6510321741) (lf 1022438072430329888) (lf 6510321741) (lf 6510321741)) (node (lf 3195139) (lf 855768601662275606) (lf 3195139) (lf 3195139))) (node (node (lf 125355601207428) (lf 1026932871938015239) (lf 125355601207428) (lf 125355601207428)) (node (lf 1646665) (lf 8486430115492035936310) (lf 1646665) (lf 1646665)) (node (lf 134705812644005) (lf 1022435876628267088) (lf 134705812644005) (lf 134705812644005)) (node (lf 3473719) (lf 7969714100451206758426) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 118757591285786) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1026933973798649934) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15638143177) (lf 9372080996614564446262) (lf 15638143177) (lf 15638143177)) (node (lf 1071983720075411622) (lf 7231790286609372577804) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 13624369291) (lf 3424627) (lf 101166076067876) (lf 13624369291)) (node (lf 105015240155303) (lf 927837185984806956) (lf 105015240155303) (lf 105015240155303)) (node (lf 122609439662223) (lf 9298167932724164952142) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523751535) (lf 6936669404126758780942) (lf 8523751535) (lf 8523751535))) (node (node (lf 83572884127876) (lf 139646432804869) (lf 7674692312553558081592) (lf 83572884127876)) (node (lf 101717107859607) (lf 1144039658134208556) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1022425976594284558) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 7969669061156398088212) (lf 2007269) (lf 2007269))) (node (node (lf 846764701211852940) (lf 1008906381149601846) (lf 14899773508) (lf 846764701211852940)) (node (lf 175925887434784) (lf 1026932871938015284) (lf 175925887434784) (lf 175925887434784)) (node (lf 14967038159) (lf 1022435873809694758) (lf 14967038159) (lf 14967038159)) (node (lf 3211535) (lf 855774099220496406) (lf 3211535) (lf 3211535)))) (node (node (node (lf 172037) (lf 3342673) (lf 7674674284960909033504) (lf 172037)) (node (lf 11879653543) (lf 1135024762768031830) (lf 11879653543) (lf 11879653543)) (node (lf 42336231399437) (lf 8486466146488078221370) (lf 42336231399437) (lf 42336231399437)) (node (lf 132506789388457) (lf 7674584201973245181964) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 81605370723237347941498886) (lf 3408255) (lf 8117540260117842952228) (lf 81605370723237347941498886)) (node (lf 3288719405) (lf 138546787024940) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192777) (lf 8855464093750886432854) (lf 62128917192777) (lf 62128917192777)) (node (lf 17114718415) (lf 6493992582353198022670) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214797335) (lf 1008901982968873006) (lf 882809993186279484) (lf 2214797335)) (node (lf 12416639129) (lf 7896044228741662457902) (lf 12416639129) (lf 12416639129)) (node (lf 972895731106496662) (lf 1022435872601735188) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 15571026104) (lf 7305649324896429572116) (lf 15571026104) (lf 15571026104))) (node (node (lf 270353) (lf 918836587625283642) (lf 14899871824) (lf 270353)) (node (lf 125907571876035) (lf 1135030259721961524) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025212113) (lf 15235153968) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260709) (lf 882809990636142614) (lf 3260709) (lf 3260709)))) (node (node (node (lf 204817) (lf 3440993) (lf 7674728328156437577760) (lf 204817)) (node (lf 11745452195) (lf 1035953267681312868) (lf 11745452195) (lf 11745452195)) (node (lf 121510062301381) (lf 9298239979323086733370) (lf 121510062301381) (lf 121510062301381)) (node (lf 109412288176133264657432618) (lf 8117450174931155845132) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288604689) (lf 3490021381) (lf 122058542727206) (lf 3288604689)) (node (lf 1466419) (lf 1026922976333217836) (lf 1466419) (lf 1466419)) (node (lf 132506252353741) (lf 9372081019704308629600) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057660081) (lf 8117414147233648443406) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12416458905) (lf 102263507337268) (lf 999920076172525628) (lf 12416458905)) (node (lf 855787295844221082) (lf 8265105211006091182126) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14967087307) (lf 1044959918455324698) (lf 14967087307) (lf 14967087307)) (node (lf 2089087) (lf 8117450179329202356244) (lf 2089087) (lf 2089087))) (node (node (lf 1351717) (lf 1135009369605242938) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 8855274924974350483510) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843875) (lf 12617474108) (lf 843875) (lf 843875)) (node (lf 3506479) (lf 999917874599100438) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1384601) (lf 3539303) (lf 120957017227296) (lf 1384601)) (node (lf 90673421238059478307651596) (lf 1144040757645852677) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 43435743043599) (lf 8486511192379956658252) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584194605) (lf 7674512145478718750734) (lf 7584194605) (lf 7584194605))) (node (node (lf 1812111379) (lf 117656670355500) (lf 936853187909517360) (lf 1812111379)) (node (lf 93089501971846011145191444) (lf 1080977167783411756) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134419) (lf 1022425976460066828) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 999907978457432078) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094669) (lf 126450682724357) (lf 122060556189788) (lf 10403094669)) (node (lf 16912982202) (lf 1008906378532012084) (lf 16912982202) (lf 16912982202)) (node (lf 15101305037) (lf 1022408385884373028) (lf 15101305037) (lf 15101305037)) (node (lf 3482023) (lf 8117261029244364079126) (lf 3482023) (lf 3482023))) (node (node (lf 56628003266595) (lf 1080976068271767557) (lf 56628003266595) (lf 56628003266595)) (node (lf 7047028807) (lf 8412679167994082541622) (lf 7047028807) (lf 7047028807)) (node (lf 9003074085041039229124) (lf 1022438076188426328) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3359035) (lf 91269800181786) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 127553684439066) (lf 1204359)) (node (lf 1384489) (lf 1080977169327194190) (lf 1384489) (lf 1384489)) (node (lf 13893214411) (lf 8412634134196832010298) (lf 13893214411) (lf 13893214411)) (node (lf 57731273498665) (lf 7231799293808627335180) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 9887797105876965343236) (lf 3449251) (lf 103365099356196) (lf 9887797105876965343236)) (node (lf 131403519221903) (lf 1080959575597105196) (lf 131403519221903) (lf 131403519221903)) (node (lf 8191291231262545068174) (lf 8855473096552094679118) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7449927759) (lf 7969687072256372719630) (lf 7449927759) (lf 7449927759))) (node (node (lf 3691175955) (lf 95661001654277) (lf 1044939579503476792) (lf 3691175955)) (node (lf 105015642742935) (lf 1144046255204073516) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104419007622332438) (lf 1022435872199081998) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800631) (lf 6493974571253223391252) (lf 8523800631) (lf 8523800631))) (node (node (lf 990895282450497676) (lf 1035927978913873974) (lf 8117540278809540624454) (lf 990895282450497676)) (node (lf 4765294659) (lf 1144026463994478644) (lf 4765294659) (lf 4765294659)) (node (lf 1144037465621446862) (lf 1022420481317765168) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3227925) (lf 91269531746326) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1220741) (lf 3473749) (lf 7231970441589584003104) (lf 1220741)) (node (lf 12416524453) (lf 1144031962157006934) (lf 12416524453) (lf 12416524453)) (node (lf 51132727140365) (lf 8412724206189379584058) (lf 51132727140365) (lf 51132727140365)) (node (lf 16175145129) (lf 7231916387398939181068) (lf 16175145129) (lf 16175145129))) (node (node (lf 927820697673220230) (lf 3539327) (lf 14899511332) (lf 927820697673220230)) (node (lf 3288702993) (lf 927841584031383596) (lf 3288702993) (lf 3288702993)) (node (lf 101553901350691461164236816) (lf 9298239994716249522262) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974385) (lf 7674593210272011567118) (lf 1974385) (lf 1974385))) (node (node (lf 3825410069) (lf 1035923580733145134) (lf 122058542907452) (lf 3825410069)) (node (lf 11585104750433446281242) (lf 8855274920576303972398) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 6510288983) (lf 1022401787874983958) (lf 6510288983) (lf 6510288983)) (node (lf 2072701) (lf 6936768486617095995412) (lf 2072701) (lf 2072701))) (node (node (lf 15100813457) (lf 963872583899070522) (lf 14899937368) (lf 15100813457)) (node (lf 8412634141899923931268) (lf 1144039658134208564) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 123710025113761) (lf 936849884207251512) (lf 123710025113761) (lf 123710025113761)) (node (lf 3309863) (lf 122058542596118) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1106053) (lf 3539297) (lf 7674737335355692335136) (lf 1106053)) (node (lf 12550758539) (lf 1135032458745249797) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 8265069198701746569292) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941675) (lf 999913475881435148) (lf 1941675) (lf 1941675))) (node (node (lf 10805715087) (lf 100064484048940) (lf 8117504232420335550502) (lf 10805715087)) (node (lf 12550856883) (lf 1144016568389681196) (lf 12550856883) (lf 12550856883)) (node (lf 8855446076609906966728) (lf 9298240003512342544486) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8892402629997261095088) (lf 891817189354029070) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3959644179) (lf 112155286732807) (lf 127555966140476) (lf 3959644179)) (node (lf 1548349) (lf 8486511175887282241582) (lf 1548349) (lf 1548349)) (node (lf 14966939803) (lf 1022413883174158368) (lf 14966939803) (lf 14966939803)) (node (lf 210015244730478) (lf 999913476418306068) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 88255274378863047984037892) (lf 1144016568994218042) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486173379) (lf 8265060179407863906358) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859747) (lf 1859774) (lf 1859747) (lf 1859747)) (node (lf 3375413) (lf 1044957169407819798) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1138699) (lf 3457387) (lf 855775199671664676) (lf 1138699)) (node (lf 26941189349415) (lf 1135039056419192944) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920481182758518798) (lf 8855464088253328293964) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 8389501005) (lf 6124994650483552600078) (lf 8389501005) (lf 8389501005))) (node (node (lf 12013707411) (lf 125351036813317) (lf 12752126000) (lf 12013707411)) (node (lf 93091568025198314593222676) (lf 1035945568885194796) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 6241804309) (lf 124809469067276) (lf 6241804309) (lf 6241804309)) (node (lf 1859795) (lf 114358739402766) (lf 1859795) (lf 1859795))) (node (node (lf 14832328845) (lf 131950455947316) (lf 7674737355146901635140) (lf 14832328845)) (node (lf 140200551833775) (lf 918836583665713204) (lf 140200551833775) (lf 140200551833775)) (node (lf 1810637) (lf 124807321780260) (lf 1810637) (lf 1810637)) (node (lf 3178761) (lf 6493974572352735019030) (lf 3178761) (lf 3178761))) (node (node (lf 88859811084653856798556166) (lf 1135019265209892940) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973352521) (lf 8486511180285328752694) (lf 5973352521) (lf 5973352521)) (node (lf 9003074083391570215076) (lf 124809469722716) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506491) (lf 96767358402586) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1335435) (lf 3359055) (lf 90170691190816) (lf 1335435)) (node (lf 7046766631) (lf 1144027564110495822) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 9371864826031473524794) (lf 13893198019) (lf 13893198019)) (node (lf 15638257893) (lf 7674566187574735667212) (lf 15638257893) (lf 15638257893))) (node (node (lf 918813498284261508) (lf 3391869) (lf 7305793448880598712356) (lf 918813498284261508)) (node (lf 131404458745999) (lf 102258474123308) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092016033906830) (lf 9372026966613175435342) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 6936696425724523053070) (lf 7449731119) (lf 7449731119))) (node (node (lf 118209782161559) (lf 837765197128482862) (lf 999907981276004408) (lf 118209782161559)) (node (lf 855784546461073558) (lf 1008901980485484590) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122610110881943) (lf 1022405086275698708) (lf 122610110881943) (lf 122610110881943)) (node (lf 16443580633) (lf 7674566191972782178324) (lf 16443580633) (lf 16443580633))) (node (node (lf 2214780943) (lf 1080963975187660854) (lf 120959567364166) (lf 2214780943)) (node (lf 13624729795) (lf 1135020364117164084) (lf 13624729795) (lf 13624729795)) (node (lf 53332555735073) (lf 936845486160740400) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211543) (lf 999895884366217238) (lf 3211543) (lf 3211543)))) (node (node (node (lf 122887) (lf 3424599) (lf 103364830920736) (lf 122887)) (node (lf 15637881001) (lf 1080987064797626464) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114947140) (lf 9371954898024021098554) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1007725) (lf 7674674273965792755724) (lf 1007725) (lf 1007725))) (node (node (lf 1187857) (lf 126452897726469) (lf 7231952430489609371686) (lf 1187857)) (node (lf 132503030849705) (lf 1035927976698888236) (lf 132503030849705) (lf 132503030849705)) (node (lf 114912858316945) (lf 8855464099248444571744) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577312605488510992432) (lf 7305703364793423233038) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5973155865) (lf 1080959577141149742) (lf 999906882032795708) (lf 5973155865)) (node (lf 105016045559987) (lf 7896125293534955274286) (lf 105016045559987) (lf 105016045559987)) (node (lf 123709622509769) (lf 1022435872735952918) (lf 123709622509769) (lf 123709622509769)) (node (lf 14020088513050138345532) (lf 101165002326036) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 2886000675) (lf 1026922978548154426) (lf 15571075176) (lf 2886000675)) (node (lf 1630279) (lf 1135039055815114804) (lf 1630279) (lf 1630279)) (node (lf 123709622460577) (lf 124807321976892) (lf 123709622460577) (lf 123709622460577)) (node (lf 3440941) (lf 107762206408726) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646727) (lf 3457381) (lf 108862389141536) (lf 1646727)) (node (lf 33538393350181) (lf 1144039658604183652) (lf 33538393350181) (lf 33538393350181)) (node (lf 8707854109071898132676) (lf 9371873843126332932172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1859787) (lf 120955675049996) (lf 1859787) (lf 1859787))) (node (node (lf 11879456909) (lf 102263641554988) (lf 855785096081768496) (lf 11879456909)) (node (lf 12550824083) (lf 1026932871938015276) (lf 12550824083) (lf 12550824083)) (node (lf 8855446076609906933904) (lf 1022395190134030348) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 974965) (lf 122058542530574) (lf 974965) (lf 974965))) (node (node (lf 1269907) (lf 117653515960325) (lf 122059079794758) (lf 1269907)) (node (lf 33539064504365) (lf 8855464071760653877294) (lf 33539064504365) (lf 33539064504365)) (node (lf 122060556288154) (lf 1022424878290599968) (lf 122060556288154) (lf 122060556288154)) (node (lf 17114710206) (lf 120956211920916) (lf 17114710206) (lf 17114710206))) (node (node (lf 92370051022980) (lf 963882479503720524) (lf 92370051022980) (lf 92370051022980)) (node (lf 8486430125394151096454) (lf 9298077847537477845046) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280612) (lf 1022435875957178438) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 6936696432321592819738) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9597722763) (lf 3375473) (lf 855780697229885476) (lf 9597722763)) (node (lf 11142049619144025096206) (lf 1144046255808168048) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 114912858300559) (lf 9371981929517390020684) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517101) (lf 7231799294908138962958) (lf 16980517101) (lf 16980517101))) (node (node (lf 14161207443) (lf 126450682658821) (lf 114361021104176) (lf 14161207443)) (node (lf 11437512781245968695318) (lf 1026943867054456876) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 5973254165) (lf 1022401787338113038) (lf 5973254165) (lf 5973254165)) (node (lf 2007157) (lf 120955809267726) (lf 2007157) (lf 2007157))) (node (node (lf 14832378005) (lf 139646432870405) (lf 108864805060676) (lf 14832378005)) (node (lf 139650796044462) (lf 1026922976333217844) (lf 139650796044462) (lf 139650796044462)) (node (lf 16980386013) (lf 1022438072698765348) (lf 16980386013) (lf 16980386013)) (node (lf 3293449) (lf 7231844335302459260950) (lf 3293449) (lf 3293449))) (node (node (lf 100616656707747) (lf 1144026464464650316) (lf 100616656707747) (lf 100616656707747)) (node (lf 14027399367) (lf 8486529194683838267446) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798918) (lf 1818747) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408193) (lf 990896381961666586) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286739) (lf 3547567) (lf 108861986488346) (lf 286739)) (node (lf 127005875298467) (lf 1008919575289135182) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012101) (lf 9371981917422762115126) (lf 15638012101) (lf 15638012101)) (node (lf 1071984270166999206) (lf 7674485122781442850828) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 11476787339) (lf 3539313) (lf 855785095276462116) (lf 11476787339)) (node (lf 97318524510375) (lf 819750793317302316) (lf 97318524510375) (lf 97318524510375)) (node (lf 131405666967695) (lf 8412724217184495861838) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135039063399366860) (lf 999881590177972238) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 3556974613) (lf 138546786959365) (lf 14899609648) (lf 3556974613)) (node (lf 101717107957911) (lf 1035953265466703916) (lf 101717107957911) (lf 101717107957911)) (node (lf 12544308436063285182484) (lf 1022418280012775438) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 7852564533) (lf 5903633724897170210836) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832279693) (lf 927841587856785462) (lf 118760409858116) (lf 14832279693)) (node (lf 3825606689) (lf 927853678659469364) (lf 3825606689) (lf 3825606689)) (node (lf 123710025162959) (lf 124807321796646) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260685) (lf 999887088273063958) (lf 3260685) (lf 3260685)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 8117360113933724549152) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 1080981565829988357) (lf 7046832169) (lf 7046832169)) (node (lf 1679437) (lf 9298086856935755857978) (lf 1679437) (lf 1679437)) (node (lf 15638257833) (lf 6493992581253686394892) (lf 15638257833) (lf 15638257833))) (node (node (lf 5301723147) (lf 3539325) (lf 107763145932836) (lf 5301723147)) (node (lf 8781505959783715618958) (lf 125351036878892) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62128917192783) (lf 9298167937122211463254) (lf 62128917192783) (lf 62128917192783)) (node (lf 17114718439) (lf 8117288046444081840142) (lf 17114718439) (lf 17114718439))) (node (node (lf 963870386017198214) (lf 927837189676056622) (lf 120958627840056) (lf 963870386017198214)) (node (lf 3825639449) (lf 8855256906177794457646) (lf 3825639449) (lf 3825639449)) (node (lf 122609976533143) (lf 1022425976996937748) (lf 122609976533143) (lf 122609976533143)) (node (lf 16376463544) (lf 6493992585651732906004) (lf 16376463544) (lf 16376463544))) (node (node (lf 1318945) (lf 1144014369970962486) (lf 999920077514702928) (lf 1318945)) (node (lf 6778593349) (lf 1026943867054456884) (lf 6778593349) (lf 6778593349)) (node (lf 1585320401323032608) (lf 124809469362224) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3408159) (lf 8117414151631694954518) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1237127) (lf 3318163) (lf 122058542678048) (lf 1237127)) (node (lf 3020251147) (lf 1144037459715145824) (lf 3020251147) (lf 3020251147)) (node (lf 114912724082829) (lf 8855473085556978401338) (lf 114912724082829) (lf 114912724082829)) (node (lf 811051) (lf 103363488743436) (lf 811051) (lf 811051))) (node (node (lf 2214731789) (lf 95660598984709) (lf 882809991709884454) (lf 2214731789)) (node (lf 131953275027600) (lf 927843783054671916) (lf 131953275027600) (lf 131953275027600)) (node (lf 132505178595473) (lf 9371981940512506298464) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507191877809) (lf 999900281875922958) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805780629) (lf 1144009971924451374) (lf 8117540273311982485564) (lf 10805780629)) (node (lf 105015911276699) (lf 8265069182209072152622) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272217) (lf 1022405086678351898) (lf 15101272217) (lf 15101272217)) (node (lf 139104597278908) (lf 103364025614356) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 12013854883) (lf 1080966174076698682) (lf 12013854883) (lf 12013854883)) (node (lf 56630687948871) (lf 8264979114614571089974) (lf 56630687948871) (lf 56630687948871)) (node (lf 1013431976446263456) (lf 1044959920737026108) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3408175) (lf 8117504223624242528278) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1253521) (lf 3424615) (lf 8117540257918819696672) (lf 1253521)) (node (lf 90671650296583557193433100) (lf 1135033558256893957) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898083468) (lf 9298122895628379537484) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194661) (lf 5903624714399380570126) (lf 7584194661) (lf 7584194661))) (node (node (lf 7674638256168252850316) (lf 113258623778860) (lf 7674692308155511570480) (lf 7674638256168252850316)) (node (lf 64325255864357) (lf 963883575726948396) (lf 64325255864357) (lf 64325255864357)) (node (lf 5839151171) (lf 1022420478901846028) (lf 5839151171) (lf 5839151171)) (node (lf 974899) (lf 107761669537806) (lf 974899) (lf 974899))) (node (node (lf 10805797005) (lf 125353251864628) (lf 990910678028746840) (lf 10805797005)) (node (lf 8389107757) (lf 9372080992216517935150) (lf 8389107757) (lf 8389107757)) (node (lf 8389402717) (lf 124809469231136) (lf 8389402717) (lf 8389402717)) (node (lf 3227907) (lf 7231817313704694988822) (lf 3227907) (lf 3227907))) (node (node (lf 1368103) (lf 1026932874287022156) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 8855364996966898057270) (lf 4899528773) (lf 4899528773)) (node (lf 128108474179749) (lf 1022438075651555408) (lf 128108474179749) (lf 128108474179749)) (node (lf 3522871) (lf 8117288053041151606810) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 120956614574106) (lf 1335429)) (node (lf 8486322021408760414342) (lf 1035941173053407310) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560262142083443769540) (lf 7600977394952135344186) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 7674512144379207122956) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3473779) (lf 855787294299750436) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 963865983540641836) (lf 97318524477583) (lf 97318524477583)) (node (lf 131405532684431) (lf 9371954909019137376334) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584211023) (lf 855768601125404686) (lf 7584211023) (lf 7584211023))) (node (node (lf 1237015) (lf 139646903238700) (lf 8560136028093227171896) (lf 1237015)) (node (lf 105015642841255) (lf 1080990361923141676) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106488855) (lf 891790799799894030) (lf 48934106488855) (lf 48934106488855)) (node (lf 16980549861) (lf 82473304375316) (lf 16980549861) (lf 16980549861))) (node (node (lf 990879889287708812) (lf 1026920779524898870) (lf 127556503011396) (lf 990879889287708812)) (node (lf 175925887369248) (lf 1035940071326974004) (lf 175925887369248) (lf 175925887369248)) (node (lf 17114587351) (lf 1044959919260631078) (lf 17114587351) (lf 17114587351)) (node (lf 3244303) (lf 90170020102166) (lf 3244303) (lf 3244303)))) (node (node (node (lf 303109) (lf 3375445) (lf 7969822190140798730272) (lf 303109)) (node (lf 12416524455) (lf 1135024762902249558) (lf 12416524455) (lf 12416524455)) (node (lf 51132458688525) (lf 8855401027962940342330) (lf 51132458688525) (lf 51132458688525)) (node (lf 15638241481) (lf 90169349013516) (lf 15638241481) (lf 15638241481))) (node (node (lf 113811198713999) (lf 3441023) (lf 8560262117887677497380) (lf 113811198713999)) (node (lf 62125695688749) (lf 139646432870444) (lf 62125695688749) (lf 62125695688749)) (node (lf 101553310987325458780586000) (lf 9298185951520720978006) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718383) (lf 7674584203072756809742) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825410071) (lf 1008901983103090734) (lf 936853188714823740) (lf 3825410071)) (node (lf 101717040758936) (lf 8264979110216524578862) (lf 101717040758936) (lf 101717040758936)) (node (lf 999917878962077846) (lf 1022438071625023508) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1024123) (lf 8117306064141126238228) (lf 1024123) (lf 1024123))) (node (node (lf 794657) (lf 927843783054671877) (lf 127557308317776) (lf 794657)) (node (lf 125907840311491) (lf 1144037459110920244) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212065) (lf 11812167728) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309861) (lf 891817189890899990) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335889) (lf 3473761) (lf 8117450185926272122912) (lf 335889)) (node (lf 12550791339) (lf 1080989262411497477) (lf 12550791339) (lf 12550791339)) (node (lf 114912724033677) (lf 9372026955618059157562) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958125) (lf 999906878811570188) (lf 1958125) (lf 1958125))) (node (node (lf 5436088337) (lf 8925904940) (lf 12752044070) (lf 5436088337)) (node (lf 3691421747) (lf 1035930175722176556) (lf 3691421747) (lf 3691421747)) (node (lf 123709085556881) (lf 9371981942711529554020) (lf 123709085556881) (lf 123709085556881)) (node (lf 132506789224625) (lf 999902480899211278) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14563942553) (lf 102263641554996) (lf 8560280145480326545468) (lf 14563942553)) (node (lf 855787295844155546) (lf 8412679163596036030510) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967087259) (lf 15234973722) (lf 14967087259) (lf 14967087259)) (node (lf 1720444884832141422) (lf 107762072190996) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 55528894308389) (lf 1135009369739460666) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768226848774) (lf 9371783759039157452854) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876195) (lf 114361960783952) (lf 1876195) (lf 1876195)) (node (lf 3522863) (lf 118757322850326) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1646745) (lf 3309929) (lf 14899478560) (lf 1646745)) (node (lf 90673421238057828838834188) (lf 1144040758115811430) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12322920481182758551622) (lf 8855446073854818779212) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8389501029) (lf 999880490666328078) (lf 8389501029) (lf 8389501029))) (node (node (lf 1812127763) (lf 117656804573228) (lf 972881984928546864) (lf 1812127763)) (node (lf 93091568025198314593337380) (lf 1144027563506122796) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728707) (lf 1022431474018287628) (lf 1728707) (lf 1728707)) (node (lf 2007267) (lf 108861181181966) (lf 2007267) (lf 2007267))) (node (node (lf 12684845205) (lf 126452763508788) (lf 14765506652) (lf 12684845205)) (node (lf 105015911309487) (lf 1080963973643681844) (lf 105015911309487) (lf 105015911309487)) (node (lf 16980386013) (lf 1022413883442593828) (lf 16980386013) (lf 16980386013)) (node (lf 3514795) (lf 999883789738131478) (lf 3514795) (lf 3514795))) (node (node (lf 56628540137507) (lf 1080976069681348684) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436416069) (lf 8855401025763917086774) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041039229092) (lf 124809469689944) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391803) (lf 855780696558796826) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335431) (lf 3440973) (lf 6493992592248802672672) (lf 1335431)) (node (lf 2751782949) (lf 1135020364117164037) (lf 2751782949) (lf 2751782949)) (node (lf 13758980291) (lf 8486421110491804434490) (lf 13758980291) (lf 13758980291)) (node (lf 13282128667113555558440) (lf 82472767504396) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9887797121270329483268) (lf 3187075) (lf 882809991575666724) (lf 9887797121270329483268)) (node (lf 105015105904807) (lf 1135002771930857516) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781587041621250719886) (lf 9298194954321929224270) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7449927727) (lf 8117261024846317568014) (lf 7449927727) (lf 7449927727))) (node (node (lf 5838659603) (lf 95666437521454) (lf 12752191544) (lf 5838659603)) (node (lf 855785096552530086) (lf 1144052852273938476) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610110882003) (lf 124809469083662) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798679) (lf 6789122476433113088020) (lf 7986798679) (lf 7986798679))) (node (node (lf 990895282853150860) (lf 1080963973643681797) (lf 999917877820325958) (lf 990895282853150860)) (node (lf 13356277955) (lf 963883575726948404) (lf 13356277955) (lf 13356277955)) (node (lf 1843297) (lf 124807321878576) (lf 1843297) (lf 1843297)) (node (lf 3277077) (lf 855780696290361366) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1351813) (lf 3490133) (lf 7674692299359418548256) (lf 1351813)) (node (lf 15637749925) (lf 1026943869269082208) (lf 15637749925) (lf 15637749925)) (node (lf 59929625468997) (lf 8486511182484352008250) (lf 59929625468997) (lf 59929625468997)) (node (lf 8855486620552901755048) (lf 7674638245168773726220) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 7600842263877932630150) (lf 9060057093) (lf 8117360117232259432486) (lf 7600842263877932630150)) (node (lf 7583703085) (lf 963870381587218476) (lf 7583703085) (lf 7583703085)) (node (lf 114912858317001) (lf 9372026971011221946454) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722499121) (lf 999890386271125518) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5972893717) (lf 1035923580867362862) (lf 12752224316) (lf 5972893717)) (node (lf 11585104750433446215706) (lf 9297996778346138517550) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 6510288969) (lf 1022405086409916438) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050675347548) (lf 855780696156143636) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 123156108083344) (lf 1008908580038639674) (lf 127557845188696) (lf 123156108083344)) (node (lf 1026930679425286276) (lf 1080990361923141684) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 123709890961617) (lf 1022438074040942648) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326247) (lf 12751912982) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1187975) (lf 3375461) (lf 7969885240535582031904) (lf 1187975)) (node (lf 837765199679471754) (lf 1135032459349426276) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130306960629957) (lf 8412643151291691417676) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958115) (lf 114358605185036) (lf 1958115) (lf 1958115))) (node (node (lf 11879456911) (lf 100064618266668) (lf 114360350015526) (lf 11879456911)) (node (lf 12282388643) (lf 927853678659469356) (lf 12282388643) (lf 12282388643)) (node (lf 8265082710607389065360) (lf 9372026979807314968678) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1085498367919390896) (lf 936853185627815950) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3959644171) (lf 112159246352436) (lf 990899682912469060) (lf 3959644171)) (node (lf 4094124085) (lf 8855446057362144362542) (lf 4094124085) (lf 4094124085)) (node (lf 14161633435) (lf 1022418281220735008) (lf 14161633435) (lf 14161633435)) (node (lf 1720444884832141422) (lf 114359142055956) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 88255274414891845003001860) (lf 927853682484691020) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023044291) (lf 8412634131997808754742) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876069) (lf 1022425980218163268) (lf 1876069) (lf 1876069)) (node (lf 3391797) (lf 14899396630) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1006739467) (lf 3506539) (lf 7231871364596804927524) (lf 1006739467)) (node (lf 26941189349391) (lf 1135039056553410672) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920480632667160590) (lf 9298185946023162839116) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8389500973) (lf 6493929531958414721038) (lf 8389500973) (lf 8389500973))) (node (node (lf 14161191059) (lf 125353251864620) (lf 8117450194722365145136) (lf 14161191059)) (node (lf 1499191) (lf 1080981565829988396) (lf 1499191) (lf 1499191)) (node (lf 5570600981) (lf 1044959917515800588) (lf 5570600981) (lf 5570600981)) (node (lf 1859763) (lf 999917874062229518) (lf 1859763) (lf 1859763))) (node (node (lf 14832607387) (lf 138546787024901) (lf 8117459212916736180292) (lf 14832607387)) (node (lf 105015844192430) (lf 927843783054671924) (lf 105015844192430) (lf 105015844192430)) (node (lf 2072797) (lf 1022424878559035428) (lf 2072797) (lf 2072797)) (node (lf 3211529) (lf 6789122477532624715798) (lf 3211529) (lf 3211529))) (node (node (lf 88859811120682653817520134) (lf 1135019264605519879) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7047094345) (lf 8855446061760190873654) (lf 7047094345) (lf 7047094345)) (node (lf 1892455) (lf 1044959922884509788) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 101165404979226) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1597579) (lf 3408207) (lf 91270202834976) (lf 1597579)) (node (lf 3288670245) (lf 1008923973201428566) (lf 3288670245) (lf 3288670245)) (node (lf 1695947) (lf 7896134307331279798330) (lf 1695947) (lf 1695947)) (node (lf 16175145191) (lf 8117288045344570212364) (lf 16175145191) (lf 16175145191))) (node (node (lf 1171471) (lf 3416479) (lf 7674728330355460833316) (lf 1171471)) (node (lf 7010555477762724118670) (lf 112155286732844) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 9372081009808703979598) (lf 1712209) (lf 1712209)) (node (lf 16175194343) (lf 855771899660337166) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782145171) (lf 837765197262700590) (lf 108863999754296) (lf 118209782145171)) (node (lf 1515577) (lf 1080959575597154350) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 1022407285298987028) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443580601) (lf 7969714097152671875092) (lf 16443580601) (lf 16443580601))) (node (node (lf 1812127759) (lf 1135007169977434117) (lf 14899789894) (lf 1812127759)) (node (lf 14161600707) (lf 1144027563506122804) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 1022431476434206768) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277079) (lf 96767089967126) (lf 3277079) (lf 3277079)))) (node (node (node (lf 188423) (lf 3473751) (lf 882809991307231264) (lf 188423)) (node (lf 1400875) (lf 1080987064931844192) (lf 1400875) (lf 1400875)) (node (lf 100344827885064449117683724) (lf 8486529196882861523002) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 893003) (lf 999900281741705228) (lf 893003) (lf 893003))) (node (node (lf 1140973581) (lf 131950455947269) (lf 8560118003799113007142) (lf 1140973581)) (node (lf 132503030849681) (lf 1080963973643681836) (lf 132503030849681) (lf 132503030849681)) (node (lf 123709085573321) (lf 9298185957018279116896) (lf 123709085573321) (lf 123709085573321)) (node (lf 111225344864161882050265136) (lf 7674638246268285353998) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10268893333) (lf 1135002771930857477) (lf 107764756545596) (lf 10268893333)) (node (lf 105016045559979) (lf 8265060175009817395246) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101272279) (lf 1022438071759241238) (lf 15101272279) (lf 15101272279)) (node (lf 114852565098911132447113276) (lf 855787293226008596) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 11208532131) (lf 1026922978682372154) (lf 11208532131) (lf 11208532131)) (node (lf 56630151028807) (lf 1144046255204073524) (lf 56630151028807) (lf 56630151028807)) (node (lf 1013431976714764496) (lf 1022424880169648188) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457325) (lf 8117459187627968741398) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1187973) (lf 3506533) (lf 7969930276531855818784) (lf 1187973)) (node (lf 26941055082509) (lf 1144039658738401380) (lf 26941055082509) (lf 26941055082509)) (node (lf 8117504253868195217548) (lf 8265105227498765598796) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859755) (lf 14899314700) (lf 1859755) (lf 1859755))) (node (node (lf 14026940557) (lf 112155286667269) (lf 7674674293757002055728) (lf 14026940557)) (node (lf 837769598262853778) (lf 1035940071326973996) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8855446076609772716176) (lf 1022398488668962828) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 958547) (lf 12751847438) (lf 958547) (lf 958547))) (node (node (lf 12550627467) (lf 117656804573236) (lf 13289111622) (lf 12550627467)) (node (lf 68723570860085) (lf 9371972905825460846638) (lf 68723570860085) (lf 68723570860085)) (node (lf 120960373571738) (lf 1022425977802244128) (lf 120960373571738) (lf 120960373571738)) (node (lf 17114579134) (lf 14899380244) (lf 17114579134) (lf 17114579134))) (node (node (lf 1026913085091496068) (lf 1008918475777507404) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466154191170060422) (lf 9371864823832450269238) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678058756990325784612) (lf 1022438074980466758) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359031) (lf 855771900465643546) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10403029131) (lf 3408241) (lf 7231916400593078714404) (lf 10403029131)) (node (lf 11142328842871013457958) (lf 1144052852273938437) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 122609573945543) (lf 9298239989218691383372) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175177933) (lf 7305586271203111387150) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013756563) (lf 126452763508780) (lf 999917876343930928) (lf 12013756563)) (node (lf 11437512781245968597014) (lf 1035951066443415596) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 6241689621) (lf 1022405085873045518) (lf 6241689621) (lf 6241689621)) (node (lf 8389566565) (lf 1044957168870948878) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684894349) (lf 139646903238708) (lf 8117504248913009967172) (lf 12684894349)) (node (lf 139650796011694) (lf 1035930175722176564) (lf 139650796011694) (lf 139650796011694)) (node (lf 16980353229) (lf 1044959919126413348) (lf 16980353229) (lf 16980353229)) (node (lf 3326217) (lf 7305631311597431685142) (lf 3326217) (lf 3326217))) (node (node (lf 127005338443943) (lf 1144026463994478599) (lf 127005338443943) (lf 127005338443943)) (node (lf 14564270279) (lf 8855464076158700388406) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563847118798886) (lf 15571116136) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440961) (lf 122058542628890) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195205) (lf 999913476820959258) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1026933971449659397) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564335817) (lf 9298239977124063477814) (lf 14564335817) (lf 14564335817)) (node (lf 8781695141208057757862) (lf 78074720927756) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 13624270987) (lf 3359091) (lf 7231952429390097743908) (lf 13624270987)) (node (lf 105015240155307) (lf 837765192095219756) (lf 105015240155307) (lf 105015240155307)) (node (lf 122609439695047) (lf 8486511193479468286030) (lf 122609439695047) (lf 122609439695047)) (node (lf 1957999) (lf 82472901722126) (lf 1957999) (lf 1957999))) (node (node (lf 10182836929063844724740) (lf 138547391594540) (lf 127555160834096) (lf 10182836929063844724740)) (node (lf 105015777091751) (lf 1080989262411497516) (lf 105015777091751) (lf 105015777091751)) (node (lf 12544308438262308438036) (lf 1022420479036063758) (lf 12544308438262308438036) (lf 12544308438262308438036)) (node (lf 958517) (lf 6789077440436839301140) (lf 958517) (lf 958517))) (node (node (lf 14832607381) (lf 963870384875814966) (lf 999920076709396548) (lf 14832607381)) (node (lf 1441184869865881632) (lf 963882476215304244) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 140202833862871) (lf 1022425978204897318) (lf 140202833862871) (lf 140202833862871)) (node (lf 3326221) (lf 8560009908611962896406) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1089541) (lf 3244369) (lf 999895885037305888) (lf 1089541)) (node (lf 7046897705) (lf 1080981567373705302) (lf 7046897705) (lf 7046897705)) (node (lf 44535388921869) (lf 9371873833230728282170) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175145189) (lf 855774098549407756) (lf 16175145189) (lf 16175145189))) (node (node (lf 43433863536651) (lf 3359103) (lf 108862657576996) (lf 43433863536651)) (node (lf 8781505959233624260750) (lf 126450682724396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412305) (lf 9371954913417183887446) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911055) (lf 999887087736193038) (lf 16040911055) (lf 16040911055))) (node (node (lf 963870385950048390) (lf 927837189810274350) (lf 14899675192) (lf 963870385950048390)) (node (lf 11511025036863824265240) (lf 7527109347266800336942) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 999917878962176198) (lf 936830092997951508) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 16376332472) (lf 6789140490831622602772) (lf 16376332472) (lf 16376332472))) (node (node (lf 270361) (lf 918836583665713157) (lf 8560280156475442823248) (lf 270361)) (node (lf 6778626117) (lf 1035951066443415604) (lf 6778626117) (lf 6778626117)) (node (lf 1585320401054597152) (lf 1044959919931719728) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3490079) (lf 999902481436082198) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1368199) (lf 3375457) (lf 12751994912) (lf 1368199)) (node (lf 3959808043) (lf 1035953265466703877) (lf 3959808043) (lf 3959808043)) (node (lf 121509793849541) (lf 9298194943326812946490) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007659) (lf 936853185493598220) (lf 1007659) (lf 1007659))) (node (node (lf 3288473613) (lf 95666437472300) (lf 891817190964641830) (lf 3288473613)) (node (lf 1080961229026295952) (lf 963872580610506796) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085556937) (lf 9298240000213807661152) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507057856721) (lf 101164599672846) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12416393365) (lf 100064484048948) (lf 999917877149237308) (lf 12416393365)) (node (lf 105015911211163) (lf 8855364992568851546158) (lf 105015911211163) (lf 105015911211163)) (node (lf 1008925627905540248) (lf 1022420479841370138) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 139104060407996) (lf 12751896596) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 12013887651) (lf 1080966174210916410) (lf 12013887651) (lf 12013887651)) (node (lf 98530627489893313900199942) (lf 8412553067204515938358) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1013430876934635680) (lf 12617277500) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3440943) (lf 999913476552523798) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1384593) (lf 3457383) (lf 118757993938976) (lf 1384593)) (node (lf 90673421238059478307651620) (lf 1135033558861054054) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1695823) (lf 9371909871923351961676) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 6051198666989325418510) (lf 8389533805) (lf 8389533805))) (node (node (lf 1204243) (lf 113258757996588) (lf 999902483180912688) (lf 1204243)) (node (lf 33538661720085) (lf 1008919572671741996) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761491) (lf 124807321583628) (lf 1761491) (lf 1761491)) (node (lf 811059) (lf 7674737325460087685134) (lf 811059) (lf 811059))) (node (node (lf 12684894363) (lf 125351036878855) (lf 122060287754328) (lf 12684894363)) (node (lf 68723570810925) (lf 918834384642424884) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725987057741) (lf 1044959918857977888) (lf 68725987057741) (lf 68725987057741)) (node (lf 3260675) (lf 7674539171474529533974) (lf 3260675) (lf 3260675))) (node (node (lf 56628003282983) (lf 1035940073407561804) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436416071) (lf 9298086854736732602422) (lf 5436416071) (lf 5436416071)) (node (lf 130307497435301) (lf 124809469624400) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277113) (lf 999887088541499418) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597573) (lf 3293511) (lf 1044957169676255258) (lf 1597573)) (node (lf 8486322024707362447494) (lf 1080977167783411717) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1663051) (lf 7896125300132025040954) (lf 1663051) (lf 1663051)) (node (lf 62129454243941) (lf 999880490532110348) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1155085) (lf 3539315) (lf 7231970443788607258660) (lf 1155085)) (node (lf 105015240155279) (lf 1008901980485435436) (lf 105015240155279) (lf 105015240155279)) (node (lf 131406606491791) (lf 8855464089352839921742) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584210991) (lf 7231817309306648477710) (lf 7584210991) (lf 7584210991))) (node (node (lf 3691192343) (lf 139646432804871) (lf 103366441533496) (lf 3691192343)) (node (lf 105015642841239) (lf 1144040757645852716) (lf 105015642841239) (lf 105015642841239)) (node (lf 12618104419557713788998) (lf 936826794463068174) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523800679) (lf 5903651739295679725588) (lf 8523800679) (lf 8523800679))) (node (node (lf 990895282853200020) (lf 1035927976698888197) (lf 8117504250012521594950) (lf 990895282853200020)) (node (lf 1441184869865881632) (lf 1080976068271767604) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 17114587343) (lf 15235072038) (lf 17114587343) (lf 17114587343)) (node (lf 3178773) (lf 855775198732140566) (lf 3178773) (lf 3178773)))) (node (node (node (lf 565253) (lf 3391829) (lf 101165807632416) (lf 565253)) (node (lf 15637749927) (lf 1144031961552699397) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140421) (lf 9298122885732774887482) (lf 51132727140421) (lf 51132727140421)) (node (lf 15638241449) (lf 7674593209172499939340) (lf 15638241449) (lf 15638241449))) (node (node (lf 113811198697611) (lf 3473791) (lf 118758262374436) (lf 113811198697611)) (node (lf 3288719401) (lf 837769590141796396) (lf 3288719401) (lf 3288719401)) (node (lf 101553901283135817486237712) (lf 9371972927815693402198) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040714415) (lf 90169483231246) (lf 16040714415) (lf 16040714415))) (node (node (lf 5972893719) (lf 1026916381478387758) (lf 972881985733853244) (lf 5972893719)) (node (lf 1531963) (lf 8412553062806469427246) (lf 1531963) (lf 1531963)) (node (lf 999917328870719638) (lf 1044959918052671508) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1040507) (lf 8560027921910960783380) (lf 1040507) (lf 1040507))) (node (node (lf 6509830169) (lf 927843786880041018) (lf 999920078051573848) (lf 6509830169)) (node (lf 125907840344261) (lf 1080989262411497524) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025179345) (lf 1022420481854636088) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162407) (lf 972881983183716374) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598033) (lf 3490145) (lf 999906880153747488) (lf 598033)) (node (lf 11745452171) (lf 1080989263820882020) (lf 11745452171) (lf 11745452171)) (node (lf 130306960662733) (lf 9372080998813587701818) (lf 130306960662733) (lf 130306960662733)) (node (lf 1941731) (lf 107761535320076) (lf 1941731) (lf 1941731))) (node (node (lf 5436219409) (lf 9060122668) (lf 107763280150566) (lf 5436219409)) (node (lf 3959857203) (lf 1080966172666970156) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353737) (lf 9372026978707803340900) (lf 132506252353737) (lf 132506252353737)) (node (lf 1085498367919587536) (lf 103363622961166) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14564139161) (lf 112155286732805) (lf 120958896275516) (lf 14564139161)) (node (lf 846779546229620890) (lf 8855401021365870575662) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832787611) (lf 1022407286104293408) (lf 14832787611) (lf 14832787611)) (node (lf 1720444884832141422) (lf 999907978860085268) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 55528894341157) (lf 1144016568389681157) (lf 55528894341157) (lf 55528894341157)) (node (lf 127007486189767) (lf 7600977392753112088630) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892579) (lf 124808529952848) (lf 1892579) (lf 1892579)) (node (lf 3244337) (lf 8560280124589605617686) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646761) (lf 3359083) (lf 127554087092256) (lf 1646761)) (node (lf 90673421238059478307602444) (lf 1144040758250029158) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100949364581849158054887438) (lf 9298167931624653324364) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7315693645) (lf 81373390077966) (lf 7315693645) (lf 7315693645))) (node (node (lf 10134659219) (lf 123154228576300) (lf 990896383438061616) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 1008923970718318636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728659) (lf 1022435872064864268) (lf 1728659) (lf 1728659)) (node (lf 2007251) (lf 8117504219226196017166) (lf 2007251) (lf 2007251))) (node (node (lf 14832328853) (lf 126452897726516) (lf 1818814) (lf 14832328853)) (node (lf 140200551866551) (lf 1135007169977434164) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843421) (lf 1022418281489170468) (lf 1843421) (lf 1843421)) (node (lf 3547567) (lf 84672461881366) (lf 3547567) (lf 3547567))) (node (node (lf 56628540203047) (lf 1080976069815566412) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286981) (lf 9298122883533751631926) (lf 5973286981) (lf 5973286981)) (node (lf 8707908163813707907236) (lf 1044959922616074328) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3440955) (lf 8117360110635189665818) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597575) (lf 3457357) (lf 855774099891585056) (lf 1597575)) (node (lf 3288670247) (lf 1135020364721520718) (lf 3288670247) (lf 3288670247)) (node (lf 1679563) (lf 8855355991966666555450) (lf 1679563) (lf 1679563)) (node (lf 13282160193960214593576) (lf 6051252709085342334988) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13758472331) (lf 3219847) (lf 990896382632755236) (lf 13758472331)) (node (lf 105015105904783) (lf 1144009971319816236) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092566125297806) (lf 9371981930616901648462) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735119) (lf 84671925010446) (lf 8523735119) (lf 8523735119))) (node (node (lf 5838921751) (lf 95666571739182) (lf 8117450199120411656248) (lf 5838921751)) (node (lf 855785096552530070) (lf 918829986595897390) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 119311441748119) (lf 1044959917650018318) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 855771900062990356) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214813719) (lf 1080963975053443126) (lf 118760544075846) (lf 2214813719)) (node (lf 13624713411) (lf 1008919572671742004) (lf 13624713411) (lf 13624713411)) (node (lf 53332555800657) (lf 1022424879364341808) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293461) (lf 7305703369191469744150) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1613957) (lf 3359063) (lf 8117414157129253093408) (lf 1613957)) (node (lf 12416589993) (lf 1026943869403299936) (lf 12416589993) (lf 12416589993)) (node (lf 51132458639373) (lf 8855446063959214129210) (lf 51132458639373) (lf 51132458639373)) (node (lf 909421) (lf 8117360102938608271372) (lf 909421) (lf 909421))) (node (node (lf 927837190414786694) (lf 95666437472263) (lf 96768163708966) (lf 927837190414786694)) (node (lf 7583703057) (lf 1008906378532012076) (lf 7583703057) (lf 7583703057)) (node (lf 123709085573325) (lf 9372081014206750490710) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129454063665) (lf 91268994875406) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825475609) (lf 1080959575597105157) (lf 7969876248729490063420) (lf 3825475609)) (node (lf 94905178115550791936065562) (lf 9371783754641110941742) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510288921) (lf 1022420479572934678) (lf 6510288921) (lf 6510288921)) (node (lf 14020088513050675347516) (lf 7674638249566820237332) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1335331) (lf 1008908580172857402) (lf 14899970140) (lf 1335331)) (node (lf 1026932878448541828) (lf 1135033558256894004) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123709890961569) (lf 1044959920468590648) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375405) (lf 7674728322658879438870) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1253511) (lf 3391845) (lf 8117459193125526880288) (lf 1253511)) (node (lf 26941055131661) (lf 1135032459483644004) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 8855365009061525962828) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958091) (lf 118756651761676) (lf 1958091) (lf 1958091))) (node (node (lf 14026940559) (lf 102258474057733) (lf 118758396592166) (lf 14026940559)) (node (lf 12282388627) (lf 963882476215304236) (lf 12282388627) (lf 12282388627)) (node (lf 8855378520966094717072) (lf 9372081023002843512934) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1085498367650955440) (lf 972881982646845454) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1270046982567772170) (lf 113258623778868) (lf 122058945577028) (lf 1270046982567772170)) (node (lf 4094124077) (lf 9298167915131978907694) (lf 4094124077) (lf 4094124077)) (node (lf 122060556353738) (lf 1022420480244023328) (lf 122060556353738) (lf 122060556353738)) (node (lf 140203773386943) (lf 118757188632596) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 88255274414894044026257412) (lf 963882476215304197) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 127008023109831) (lf 8486421108292781178934) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731139018789) (lf 15235317828) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424565) (lf 127553416003606) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1812045835) (lf 3539307) (lf 8560036937906308562980) (lf 1812045835)) (node (lf 26941189316623) (lf 1144046255204073477) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300615) (lf 9371972922318135263308) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315497005) (lf 6936651389728249266190) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403111059) (lf 125351036813319) (lf 107763951239216) (lf 10403111059)) (node (lf 31339772698647) (lf 1135024762163740716) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241853509) (lf 15234859020) (lf 6241853509) (lf 6241853509)) (node (lf 1728691) (lf 118756785979406) (lf 1728691) (lf 1728691))) (node (node (lf 10805747853) (lf 138547391594548) (lf 999907982081310788) (lf 10805747853)) (node (lf 1144019321196298414) (lf 963872580610506804) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 139103322218701) (lf 936838889090973732) (lf 139103322218701) (lf 139103322218701)) (node (lf 3227913) (lf 6936696430122569564182) (lf 3227913) (lf 3227913))) (node (node (lf 88859811120685952419553286) (lf 1135019265344110668) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047159881) (lf 9298167919530025418806) (lf 7047159881) (lf 7047159881)) (node (lf 65427989127239) (lf 15235514460) (lf 65427989127239) (lf 65427989127239)) (node (lf 3350935) (lf 855787293628661786) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335443) (lf 3440975) (lf 855780696961450016) (lf 1335443)) (node (lf 3825541157) (lf 1008923973335646294) (lf 3825541157) (lf 3825541157)) (node (lf 13893197963) (lf 8265069188806141919290) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404873) (lf 999887087601975308) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3154255887) (lf 3441021) (lf 7969876235535350530084) (lf 3154255887)) (node (lf 8781505959783715651750) (lf 113254932578348) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412365) (lf 8412724221582542372950) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114734831) (lf 7231844330904412749838) (lf 17114734831) (lf 17114734831))) (node (node (lf 819738705199775878) (lf 918829986595848197) (lf 999913478834225208) (lf 819738705199775878)) (node (lf 3825655861) (lf 1135002771930906670) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631495) (lf 1022413882368851988) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443449529) (lf 8117288049742616723476) (lf 16443449529) (lf 16443449529))) (node (node (lf 157232310468630) (lf 1135007170581987382) (lf 127556637229126) (lf 157232310468630)) (node (lf 8338874188302428700867) (lf 1080981565829988404) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401323098192) (lf 936845487771353136) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326231) (lf 7969822184643240591382) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3490135) (lf 936853186835775520) (lf 319495)) (node (lf 3154485291) (lf 1135030260326170720) (lf 3154485291) (lf 3154485291)) (node (lf 100344827939107644646129676) (lf 8855464078357723643962) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 892971) (lf 101164465455116) (lf 892971) (lf 892971))) (node (node (lf 2214731791) (lf 138547525812229) (lf 101166210285606) (lf 2214731791)) (node (lf 97318457376912) (lf 1135007169977434156) (lf 97318457376912) (lf 97318457376912)) (node (lf 132505178595529) (lf 9371972933313251541088) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510795824) (lf 8117360104038119899150) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805780631) (lf 1135002772535476270) (lf 108864268189756) (lf 10805780631)) (node (lf 105016045559963) (lf 8855355985369596788782) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564384969) (lf 124809469149206) (lf 14564384969) (lf 14564384969)) (node (lf 14020088509751603462204) (lf 7231970434992514236436) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 11476967587) (lf 1035930177802911802) (lf 11476967587) (lf 11476967587)) (node (lf 56630687899719) (lf 1144052852273938484) (lf 56630687899719) (lf 56630687899719)) (node (lf 8302034753247350751392) (lf 1022431477239513148) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3506477) (lf 999907978994302998) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1253509) (lf 3539301) (lf 8117504229121800667168) (lf 1253509)) (node (lf 33538393350157) (lf 1080990361923141637) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707800064226900869260) (lf 8412679180088710447180) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1663147) (lf 127552744914956) (lf 1663147) (lf 1663147))) (node (node (lf 11879587985) (lf 112159112134700) (lf 101166881374256) (lf 11879587985)) (node (lf 33538930286629) (lf 1080976068271767596) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728595) (lf 1022405085738827788) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 7674728318260832927758) (lf 958515) (lf 958515))) (node (node (lf 1269899) (lf 123154228576308) (lf 972891881472720976) (lf 1269899)) (node (lf 68723570860077) (lf 8855473078959908634670) (lf 68723570860077) (lf 68723570860077)) (node (lf 122059885199514) (lf 1022431475360464928) (lf 122059885199514) (lf 122059885199514)) (node (lf 140203706269886) (lf 6493947550754970746902) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1026913085091496068) (lf 1026932871938015237) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466157489772093574) (lf 8265069186607118663734) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 107598678076771388835266596) (lf 124809469542470) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408183) (lf 7231844337501482516506) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11476770955) (lf 3441009) (lf 7674638258362913259556) (lf 11476770955)) (node (lf 11142328842871013457934) (lf 1144052852743716988) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 114912858267791) (lf 9372026965513663807564) (lf 114912858267791) (lf 114912858267791)) (node (lf 16980484325) (lf 7674521152677973508110) (lf 16980484325) (lf 16980484325))) (node (node (lf 14161240211) (lf 126452897726508) (lf 118759067680816) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 1080987063388209196) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7852498965) (lf 1022407284896333838) (lf 7852498965) (lf 7852498965)) (node (lf 1024117) (lf 14899331086) (lf 1024117) (lf 1024117))) (node (node (lf 14832377997) (lf 139647037456436) (lf 999913479639531588) (lf 14832377997)) (node (lf 4094107697) (lf 1080966172666970164) (lf 4094107697) (lf 4094107697)) (node (lf 15101321431) (lf 15235055652) (lf 15101321431) (lf 15101321431)) (node (lf 3178765) (lf 7674566193072293806102) (lf 3178765) (lf 3178765))) (node (node (lf 127005875314855) (lf 1144026464598868044) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638012103) (lf 9298185933928534933558) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563297027211302) (lf 5903597691702104670220) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3473729) (lf 12751945754) (lf 3473729) (lf 3473729)))))))
set_option maxRecDepth 524288 in
private def p40651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220c43353138b06155a93ac64b24ea1fc2988c53323654c3e34d80a9261b0aac13f530b87ae180a984c8a70fd61d3e397874f0dca0cc2983c8991152229c3a65305a4362262939c73124e54c0e07184dd00de0b22980c3c51bc14bfe44e8848a5fb226440dc8a9103549ee2e5927aa5f7035405952f98cb61bcc2ae42ff822e0bfa97bc3c50bf54bd61b481610aea472a979c36525e30aac1c652ef8826116a976c40500e14a768e3834f23960b6416d929c8f4322543d047798ef201428e3c65f04a2094c8e3487190e2227440e47e9908a1fa23b8c7710f6d4bae33e86cea5d321cc32552e78d3e1d6295bc41d256d4b962b6874525c71bbc2ab52e1822e3f5296fc3c51dd54b761e2919ca5b71cb43888750a5371bdc16c82db2536157a96cc5590dee0d423b4c76911354b5e25086bea5ab1dc444c8736a5a7093433052d186e21ab43af52cf840e1812966c7f907191d4e3978752a59706b42d252c987ae470a963c6970ea54b16396867506ca0aac39d838d109f226c44e87fa89b3136440d476d8eda213a0d0c09d03414b0e07b8126a5831a2c91752bf8a66144295ed2690f850b1611c82be85830b1403382c09f1f045c0f78f8ea57719cc95952b98d3248ba95bc6a10cc14ad620f841b00494ace397873525631f34957c72f0e1e1a443a752ad8b9617fa955c5cf0d4e0f5c30552a98ce61cfe37f873ea54f0dc43ad52a586e61d6a951c22f045217b2938c65b00de08bc1149270a543173c2e9820a90df1dc4437864aa53f192c44c88a910dd4a76211929b8842009220cc419082a009294cc66b114e1dc443d9297856a1aea94ad27f11594a4e2e885d300494a462529162a51f1c443a6528d9142205e4418816a517226c44e887ca10b089c1109084a513475443d52878d161d32938c6510826106c9385285856a1afa941c5cd0e1a19fc2f647cda4d2229a3b7c76f0f991dae397876aa50317f43e3927f9126219293ec23f055a09f28eed1dd0c9549ee1e285fea4f3219c441883ca4ef036c163476b847e1daa93ac88310e51dae3aa88af0ed61f24155827ca4e70b441985271876217ba937c143023d49b6270850ea4d7139c2ab474d8e5e1d327f6d01f1f2a065c7f6526991522262933c8830f9149963e48883115d498e05c80b700320194090526184121aa4106525f81de042a3bcc8790ef1497616b86f901f60c5a92dc39507b5077601a822903b94966184832ca4af011c115828b04114956273855881e703d407986f8a0bb16cc36a50558a2a1be2829d05320aa0f9c82e505387d20fcc82952538066051c03852418c020ffc92041dd837a0772928c0490736104c1ec524f86be47d2926c6810cfa18d2243c48707360f628e0d1c1249a0f7c1ee847d072a116a926c3f907f6116a8e0c4872381492e2098660a483011c9205249808e08b4038524786ea1ab41bc52458aa61982921c4170cc14906106802307b9147e28f86f8a47f01241ff8070a47b41bc35b9062a477173c37c5237845248da91cc14b036948de02381bd0419202e44a880aa46b131c03847ed8fda22743d2523381520682918c67f0e1a1d0a917c72f0e261d52916c40900e148ae913873d245322643b887eb110e0cc432286eaa44f18e431f86eb0662489644588930fdd488e032854690eb2064325876d10e9488627085330a1d487e29885a2a3c3139c8f0855f243b10841ed521b91521faa26cc8a9108d134e269806909b147168e2855ea433127c2d252178e5e1a64123875323f20cd28f6c5c90e0a19c48f65215863e0e2a909c5330b3d48462e685eaa41f105c2ae520b86ca45428e8c683082e1d24377855c976b33548e88bb52416334a906c8b3071a200e3b78802a4171c242ba8744a413100c3915207a3aa211a900c7090e8947f608b819e976b1cbc5da8c4524021dc444c86ff23f9481639d863f066147f61ac91fca407139c2c5841d0aad480639787eb114e1d443a986e50e22190c34b8cb10672324c0a891f189ce162c8f2c41d0abd2ed63978bb523ca22643b888a70ea21d4c389869918060db45af51e58e5e2c342b291d2a3c71c0433a91e2976b1cbc8f2824d16be2c3434c86750ea6229c3b88899176a1c048f1c3670e6d474666a872f23e231148e8877111320da4669856506a6478c39d51d1914e33548f88c450e5e1d443a991d10e261a646018b5f049a0db48ffc16106a147c61a9872f23e2334c8ff88990ee21fac45387510ea61b943218330a3ff0d4c39791fb11561da43f691fd0dbe0cc41218b0ca3fb159439c51fb8e5e47ea8fac72f23ea1dc444c91e70fda1da445591fb8ea21d4c36d86370e6d479e19986df23cd47e645591f7913a1fb28fac72f0fd6229c19986e50ea147c639791f10fda1da4455872f0ea21d4c38886971962324c8f9c4e7083a162c2ba8556a3e30d4c5868bb5048647be1678330a3db073c2ef51eb8ac647a624f859ea3cf0cd431f8736a3cb05841a651e38cea2c328f0c41d09ce157a8efc72f0d3208fc3a7864b1156477644e8870a3b70e541fc870b07694766155869907121d3c8ebc7f923ab22a445351d38cea0d9439d51d185a6300c8e7c7130ea147363b688b0a397157437b834ea393158c28051c78aba471627684ef0049470e2e786a9040e182a8e0c39b07c146fe20883c508d946f6032806b0591) (q (ReplayFast.packedGroup 6 0x1c142e48671055608fc1b085db04ce3cae42c88930f753c8e155938e9c530b3418f82f89c47196436a4e17a4ce1fc2700c3f3070d363691286ea8b8b16142e247c38d2a1c5c0f7928105011dde45487c2814f029c01a8d7f014e00dc9c28a551bae175c6fe4613842a36321c3d36b00a1029e01b938514aa00d41c386f112ee3cac4cf80a72136184c35186cf120e0d843bb89f3074e423c0b3836b145709341b683508f130a2414783508eef017c02e84cb0369184e01b938514aa28ac053909b12ee184c0308053001a082c533800f00c61ddc1d389f30f123c8c9c583da8f1324fc02e803500c213f448382bf06c20aac83c818121011dde0308053001a082c49f805d006a00dc83a8277057e41f2246c05126d602520e6c6a109821b3a053c0a70c220734246838712ee1bec01b938514aa172435186d10552241c3388361048a099c3dd889310b21e242ef40a78c2207342468037270a29540188035127e184c0538075142e38a435083a70d9e12e44f94613927e18448c18906839b28ac533838712ee00dc9c28a55006600d430981cd1e5e428c27d90ad0e3e0c8c844448d8eee1232460c6a3049a0db41534777806e4e1452a86110eee1e261d3938113e51e0602e8061057d1dde0188035006e40640628e288c2325dc01b93851c2e2952246c789006e4e1452a8a2b0c22299c4bb88c1004e00d43bb909b091a24fc35186d10d9e388c08280510eea225c3c08e011ccf0e9c8524e018062009c0048053006a27cc04984b925f63802711c03300a6003c01a80631cce3c8c23f83da891b28ac5338977006e4e1452a88c1004e09c48c1848d020a040c02887730eea225444b87610f0202440188027006a00dc7148e23074607ac003448d80ba00cc0048053006a399c79180b5091a11fc367518384e201740048053006a018415582bf0da23aac35080b4a13725dc70bc1cf120d1dde3c48037270a2954515861114ce25dc4608031004e014c007803500c6460c49f86a30d9e241c0e787770156119c1ed8f23020a01443ba88970f02426c1d389f30126132c70b81ad147d426e01a803720ea428c2fc909aa7171a8425c86cea7131a7c3ad5183806e4e1452a80a9142e1a8436784b9098227cc51f83a7006e42f60d690508c23299c01b8611074a46323c4ca2b14ce25dc01b938514aa00c4029800d006a018410582710d461b443679375051a241c0e790bd1d5e1e2405f80bd1c2d1e264bb8037270a29544608777006e4e1452a88c1006a02ac233938b212a132c1d389f28eef00cc0188027006a00dc3c68789112222543bb877f00a204147048f29074e024a85ec035006e18441d290a2945700dc9c28a5500be018c34e86030d9e42f423e84b909820f5c4f98a3f1456151c1d38533230542f6795899f1ee2081c34e86cf0c0600dc9c28a5500ba0024029800f00c6285c05a83d9217a4e22894d2e7264e1464183872aa17b081c49f8037099614f44f9872b074e0c1c0548ed09e5700dc9c28f2b14a942ee01a803720e242f42eb90ba9ee31a743024f2b85ea25dc02f8035006e018418f832d2252422c2eb9118870f00dc9c28a5500be017400580531e5629fc973869f0e461c9436886cf0eb616bc1548a3f036a06b41c3899f023e3dc408b858d14550e1e18e836f06e6272c49f89770e62091c1678355070e0cc47c3d21b0ff13dc601a80371f0e3dec2eb8f70a723158c909538f847e09f2795c037270a29547958a170d421b3c26084b90e464e3c02f80630a8d4e3e4f983a7006e162c8c5538d8a7a1c8a795cf2b147e1a5c397938f0d3a299c3878755115a224c41d87230a7a4e349c8538f9e5628fc34b86cf093a132c4f98411271e11b440f889310761c8c9c8c5310a7a28ac388926ca71f0eec39186030a7a299c9c6c3c514553cae23385951e561a8c367938b80ba018c9c4d38109a93cae02e8061120e3cac533869d057e1b42795c93f0e1e3cac1b089769e571cbc392831d23b13c8e01980351e5e3cac2fc8f22a70b17349c2486590ca224c40f538785a60c529c0c41727014e1638586270bd54e0e0d6906ca70300c401b857308c54dfe441885aa6fb1a442fd537b91221ddc02844b189624cfe99f8050a6f32164449889ea6ef050403853758516082a9b9c32b00e14dc69a8934f0e4d1e6644a8798a6df1514038534f82964d3a444c89d11121baa3c8c8970f214db6028809126d74d4c3ba536987ba126a9b3c54526cb13440385363859e0b445b7536185f622b43f0c8930fc14d7e382888b9126222c37547d5913a1f52420c89110814d7644a8788a6b71c3c348849507761d5494a85faa6b3090c1ab9272a6af4c543f853558e2a143c93c85fa904b20949a9c8970f014d460a6934f81be01c29a6c36506b2236a9a5c4070e454d261b1835916f54d1e0a78724a68b0f145055343946a28dc038533fa67e1dda9a0c841267f224441347a991221ea299eca5b14ba01c299dc0d700e14ce68eb8388a66f053c038533584860d7c19a533389ce0e741ec533186360c5407b814102414cbe20e926aa65b1aac3af532b81c206d403684daa6530b6c16c8418a54f1ab495353278d4a1d6a992c731239d0bfe38c82fea647037c0da5321912620ea98fc68d0942192c438846ca63b2144411531b829e08dc98cc0e300e14c5e40287f4a62b) (ReplayFast.packedGroup 6 0x17c03086f105a60cb439292af0c3a25b26e9d2af12da173c80b4991814e0d8c4c88dd306d637226e9c9910b9e029c1b1870104ae00dc9c2805f00c24a9c6e9836d065a425a6e9c25713224a9c32d865d0dea173c05383630e0200dc9c2803106920d440ba816708c6374c4f08a5b149219cc42d4991814e0d8c12b805f00c226441b58e27065a4252713c3630d464a947139134a1131f643dec8830f79389e1b18701006e4e1480b90c506c61c0401a866d1c4e216c84981cf11f9389e01a939312192646053825700be0184713832d2306017c030832d006e4e144c8898d063e44524c8c257254e017c030832d049a029c1b18037270a422484a89910e4a1bc41a8816702ea374a4c8c61d1321422602f8061065a42228c1c37106c61c0401b9385202e425e84b90c594b64e5447a50979322422280bc6a30c3a1814145930893231c04336836310b600d447e90171321425601980352117424c7a282e3221d422601a89a3121a405e18f81cf2115389e12b824d014e0d8c38086a3006e4e1495282d306da0d241a8816702ea374c52d88f50cea216c524861d259d24ce01880371265374e33683630e0200d401b8dd310b642648c181cf0c3a23f26e9c031006a00dc48681cf202e389c84a9097035a10dc52189fb1267132c2324257814e00dc9c282571ba642242e7805f00ba2594862866d0dfa25f497389332563160c0da5269835a35a2844c2571ba6029c1b1836b0caa0174019803700c236f4691905d057e1b4439084fb1b81374e12b85cf014e374c844891500a6018495085cf128e363c0f7896ca11300dc9c2928112ca25b4844897ca25316c40da505d806600d46918d7105c636ba6e9c0a704ae00d46bf80331a620b8c6dc83631b92017c02e800900a601846e9833f24b202c46a68d43033a346212bc0a704ae4172862c72d12ca24544a5866d0dfa1a641ac9268a15b1a84368505d80ba018482e896d057e4c2282ed05d006e4e144b290898dfa19b442d907386ca233282ed05d00a601840069089041249d401b93852702014c030800d041200d401b89a31286296c536837713a2172434a871703de43148398359048e175c93993570bf94176030805f00ba42b482e897ca15b42b44be5089806e4e144b2897d0cda1bf4973928121124ac449950898d3e4b9c029800f00c6187430286030d9e44a423e83d89267252c1ac800900ba014c05889150e5a0034030820b0b06257c0d687371d52226c44e87fb203a09dc1c64257814e00dc9c28053001a018412b820924ea24cc84452d58d42130424c50bba3ae0e2a499c05f00c20cb40298061001a0824380836325aa24bc85d8932a5ab0d8c380872d13221c4c18f91d9217e07bc47e4991931a264485dc66d10b542260298061001a095c1049275006e4e1402f805d2112417402f8061065a014c00682091346250c52d8a6d059a0c7c2e486950e2e07bc85d82f90c1a1f942fe880510d542260298061001a095c104927500be0cb496a938113460ddc4a1908914d94e061ba9388a6d7091c93947398e5a1ce28f7c24723dd4b5601b938525aa42b6973869f271200cc01890ad067e0cf40c6854b0cc14b5696a8a5aa4eb18747b84257a4ea4e040538701006e4e1402e8061057e4c2412b88f514920d8c33a885a84af19b49b581cf06ce172402e8061057e1c043968031006a00dc39b9093214a38b484188a104ae0aac4418181126621cc85886910c9610dc2078463124149d69c092b1006e4e1493a8a5aa563017c02e806120bb4b9c34f82bf20ba06d293ac0a700ba00d403085c90cda4ac415f836b261249d2958c05d006a01849408943057e4ac29c0c0a70e0200dc9c2805d00c24e044978363271e296c15f88f526124e5633a885b14914e3e1b1872d006600d497392811376091c16783310fd622a43fc8583146a06b4790838b05c6406a9c0c0a70e020174030866d057e4c249c7836b270219b42e4803524eb49d41b39393839e424a93ac00d00120954396890d11b2231c47e869f06b2091c16786950cc20cc42079274a71f017403082bf0cda1c0494092d527034dac1b381cf27014e2e35084c10da94e0601a90830556216c499536b8e0223f41b1885aa613187434e86d0a5ab017403082bf006a250c958c90d0556073c841528186de4e22934c247244b1cdc9349308a30745c42eb9158a19f220c41050b9835a0e2a856c0330062428e0ca854d031541d696a87ea9ae72294401838890b71cb495887368aab433c2fc917a814f1554053860d006e4e1452a9075120e35cc4cf8977039e216a6b9c907006a25dc0e783611ae20dac1b68d729e5f073c797509b85ba1be2847c731048e0cc2844c1ef063e42e2308c8b3255d155601b938514aa029c30689070c2215544cf897710b719c42e4870506c20b3418f85db05da216c44187d88aab184483a86a3014e18745338037270a295402e800900a6155415486d5211e09341b6866121120a8a847c907006a272c1ab836b2125155648386710c1a172484789770e0a0d842ed885911261eec133823d048619844e582d306da0d442aa86f8a11f19c430685c90de21bec38e85db12ee215442c83611152224c43087bb04ce190c12189cb254e0db453f83150e1e07942fe508988f602ca83ac977006e4e1452a80a70c1a24fc30889071e5f))) (q (ReplayFast.packedGroup 6 0x4312499c67d1265496e0249332a483163c99651e3808e49828edc5cd25454746019925ea307012492d4ebb808a4b0a716c697251d121e0248486933308bc9204209808e0822105c04704150836023820c8423011c10843dd80920f721f0c04907c10f6e02483da87b301241ec43df80920f7a107c047041d229e2b891d08393174c0e4439f8ba20e7a05ac043016902e602180b88c17173c3054121808a0482091c0450245049e0228126824b011409240b7808602da058c043016102ce02180b2813700c404d410b8066042a08fc045023d17b62e685ec8be317342f846098b9e1822303c5cf0c0d18162e786048c07173c30141db806a076a0f1c03503c5077e01a81de83c300d40f043b3806e0eca1d8c03707610ede01b83b6876b00dc1da43b9806e0ee2439c72d23c517be2e685ee8be717342f9487180864ec2433c035230520ee33c93849047011c95047c9806e476a214cc0718062c9441d864d0ca210a43e4860d17da1c5434a93d517ca02a41e288208f9310a43268b2517da300c93887590b1e0f7c5f293d901520f1403390f91dda18d406885e11ca22af412e90a68e7706b496245ff90e2192a214c64d18062fb43968b25024a30249ce8429279a22bc44188670f92194432687150d2a172c2ff83bb078a2f9424a809d050608fc55e4429a7a2300c38a8b250d2a1cb4604939d115e220c43385cb0bf6208c0f393df0ca2193497b8be526b621cc45388a91132215433182730c9610a403393e301a2493431a8bd90bc2159c55e873b132b097c12d8e2c88531cb44cb8071016218bc03d8bfd0dfa176439a83a10ac210a422e8bd89077300c5f68715180e049475d93c118121ac495788ad112620ec9f3860d0e5614c493693c127a204946018bed27821ac49f385f9132a019c9ed4995824a300c5f693c10d624f9c1128467133226549f4837d1f6a458c088819b27ae411c2ca81b4a7d30df48b7848f1db94f9e9e88b251812172c95788af1106219c38a882303ce1a542fd93df03ca119c9f353138b961c2c393853109c24d52410cbed0e561c9429886ef0a8e1384287883d1106208423a841117b215ac98953db841e4f6a9e0cbed18061aac1ef8be5078a46743ab915c9d77300c6038ebb27824f440928bed164a30242e58715255e22bc44188671046079c34a85fb27be4bdc0f293e7932e09cc9f08bfd0c5e01c49f1837d23fe034c9f2c1ad208d4f8e05d8999132a0df47da9163022212c29f0d2af115e220c43988a7115221542e5872d0cda1bf42ec92b30c960e842b08429081e116c5ec53df86fa45c29e0c7590b1e4f029e9c1ad20514f065928bed18060f7c5f280a9078a3bb46f093c1017149c65f68c0327aa0f7c5f283c5233d48de3398bd89d77301c4cb93d327be42dc6d5820f246e08440e180672106008c3308ebb24e2104c5fe83b30bae43da9efc60d27be019c10790bf070a40749e593daa7bf18346018bed0e2a2c9434a85cb0e5a4f649ea8c09273a22bc44188670bfe0eec9ed8211003602c49eec41d09294f6e1be90cca7b32c945f68c0307be2f9405b80a9078a3bb275dcb2517da300c1ef8be5016e02a41e28eba8ec31d8400353d7819e12c29eac72b0eb216242a353d3a79a301a9e8c37d21e54f36306872b0a62300c2fc8bed0e2a2c9439693cd18124e7445693cf912620ec93653cd8e561d642c18546a7971cac3ac93c98b62151a9e3ce17050512c61f384b0a78b066476153c381624f0604280870cc14efe780819920252a569df82b1056a2a529dfcb6105562c421cdc499092e0e6c1ee53bd87ba17441ce86f8a7771be408093b4a773197412982510df213a627484eb00494ede81d91430b3a45229dac65d0cb6023494953b3a076443c1c290e8a39b06540c7807d0135208e34885fc8eab1cbc34b84710eaa473441153b181ae11ec9d6447788ee48729d7c6ed0e454eb604380b2a75709341b682a2a753010c02382a0a4eb173c1039274a74f1c2c2e685ed0e4a4e9611992fea7471c2c3138722a74319c40e78266a6171a842e7861d26154e4e9c9939f809214b29cec6950e1e1d529cdc411093e11c29ccd127070a41b2912d0d904ee3bfa8ffcedd04ee43328c6c32b23fd15562aa918c8bd71c2c90485ea8237046c91253978a524e563778726a6d3007420f9368a72714b4294839d07b54e3e1fe8403073d4dbe2a1936ea703050c0a08726a6af1bc497fc7230e4a053c19652cf8d42104c24b52258a8214b28ffc32900e13c6e31983290e493c6678d8e6508d23c628c1c059002a077a7efc045008e0c6a7bdce9f1ef606747ef4fe59fca3e0c0ce8ea4a18b1a8425c86d4a12f1a8426286d4a12b1a8431884bf0d9d18463fa88050c21226e97f889a8fd71cb491247718ee21faa80bc6ef0a2e1c9a713c5c910aa1f4c2ed82ed0c1a0c743924dd38dfa19b42e4872d10aa1f4c44c85df05e213f439e49918dfa19b439bc72d0e6d095e2e79274814f264401b938512ca029c71390750e5a19b437e8737113222a445380a7202e095c713907513220dac6e99134a02f029c12b8e27132200dc9c29016a0eb0d941ac88d8a0e716ac0c650178d461cb44b2894b119a25f433686fd06b24a944a3907526b1389e053825713224a9c4be824d20e61cb401b938512ca1bf43368737113222a44538dd323fe) (q (ReplayFast.packedGroup 6 0x2f946018bed07be4b7293ec70d0cfe49f297bd3cd25ee4f5c9ed8c06a7bf0b3c19c53db8e124f662a38726a7af2fd4601858f18124abc455876927a24f565ec856711062af29e8cbed17ea151c29985650ae646c29e6c58b25ed4f2e2808835906a217297bcbf518062f9497b91eb98124abc45588b10ed21db48f553c38ace4f063398734a3d74ec460387090e4e4e1429891eb17b14ec637f85650e6a19b45fe870b0e4e14c49ba52f78b1a300c5f28bed078a0f7c21486ad0d262fd40d6905b279606d4306806725ed225e24f8896a73b10749be538f883a15b42ab526381ae02da686c6830e8517ee2be84738d061d1a214c429093a2c946018d0d0bf630242398be50b02498a3aac4b717b21d541dc8bfd24b30e9c8c54d0d88524e3c68692fb24c53436214938f17ea4e7460387090b16343493e868309ba038492c53ad8eda167a9cec429271e2fd424e8b251806162c5f6858f18122254458876d24271594909538f97ea2c9426d8be501c2035c05481ad1d514e16341934f8afa1d023aac70b0c5e1c92239c895115e433c387869501521d54239840f08220f145ec8bed0afe139c410c56b0aad17ee2148b2518064d3c2fd8be5103f1aac2c487588bf72fb438a849d0d2a02a41e28473103e49fc2fd860d0e5620842d786570eb14df62b78556a44b2c943ac86ab17ca02a477f80b70172034c00c808320da047c2fed011032e3f52214c4290bfa2c949c28c0726ce4df431a935b00ce08bc2c68759220a1aac05b9224a6fb4d9c592899b132e4df29c2c4290bfa4d3c592858d0eb21aac5f280a91dfe4ba45fa85650b1a449c8db910506fe4e640c09150a6fb18bc038820f26fa03542c687591dfe1aac0548be4a6fb1634882922501a64e629bac1ad0b454da611881e2a6cf1c24392535b847218d29aac4e70abe1be429780fd24dd4d3e2c3853d0eb24b1c9cb86ab07b64cd6010811ea66703dc08f52c78a5a149c275811e8bfb10a45928c0918062254458876d115e4dfc9a793330bfa301c37f93351336265c11c80710c6a037c38587270a7a4b1a9a7c663269e301c384867f0d062ff45ec8703074e1c9430685d8a69f198c32886ff256615842b28bf524d715fc93545fd964a3024601889511621db49998c070dfe17f499ac72b0e4a14f43858bf517fa159433692b2a6671c243a087270ac215b4298933517e917f66018b251812225445793150e1e1a5430685fd11621db4999870b0e4e14c429e8bf50aca4cd62d181a524b14cce3068b251812300c34a8bfd27c209cc9e853318e1618d2996c703263f0e9c2ec53138462076a97dc6ab0eb110a61608428a5ef4c4c31a52e981aa02da963cbf524b30df49f2409f813e4b3a1cdc39b0927195c2494429933610a46869258a1af435c2fc9196a3c30e541ee4d0d8e121c9c392860d17da300c59286950b96478432686630cfe1a0c3ac863517b22af4033823f0b1e0f7c5f280b7078a02a48df84111a1a477443151e18a622fb434a874109c247841e28be50d561d642d48546a4b34b1c5928c0917da300c4cd84290e2a172c384927d0ca2198c3418bd9157a477c2088be524b218343925259847e225445792670d2a172c92c809d26194b3e3b08766a58f266c214864d258b1c2493ec5750e81498e1be916e9c4f1c1471352598e5e4d6a258c04109611236014848ca457104498f52278e5a48aa902c72d240947be02193c2a3cf00449b451e18b964d528ecc4cf26cd474e7ef93308c7718ec91351cf8e5a479a8e0c72f23b117ae2e685ea8f87172c3e151bf8e2a4bda3b5c6990ed522a602491c0913b01248f048978d2646fa44ac72f2739224e39891ee9123172c9be488f808e4dd2446c237269d221e398933491071cb48e948818282496243cc68f24f921de022926290c31cbc8e7485781b60b2219ac731066917662e485d8820f00ac08345fb8b9617ea0ebc02d03ad074e01681d283ab00b40ea41d1805a07421d4c02f075102460148090812700a404940958052025208cc03d023102ae01d80aa83e700fc0f941f5807e07d20f8c03f03e107e601f81f883b300b40ec41f7807e07da1e4c04107910f2e02083ca878f01041e343cd80820f323a8c72f0ea117f62e585fc8f7322743dc482f913a20ba428c89d10ad1dee454877a906f22a44304829915220da3eec8a90fb91e8e45487a2800f21e400347ab90f21eaa3c2c8790f09203643c88288ecb22443b24809912220223c9c8910f252016448880c8fcb20143f247db900a1f6a3e0c8050f8120fe428883e906b214441a481990a220623d3c8510f4d21b644192e890b3220c44047d791261f5a418c893106120ae44988588fef1fdc41548118fee2042422c84510d91f4642287d08f6721143d947ad908a1eb23b1c8970ec5201e44b88068ec322543b047af912a1eba375c88f0dd51df644686ea8ef7221c375464b90ee192a028c77d00a11dd63bd80508ee71dd402847678ee60142003c767000d1d963b280068ec71d8c00347f58fea2014961c8b30e994a8e39792c686631cc419843398e620ce2199c73106650cde39883368e6b1cb439a473d8e5a1cf22edc5c90bb517762e485dc8bbf17242ef521d8092487223bc04908ed4a8602193aca4e317449c7526f808a49ba930c04325f53dc62e78f70a4bf12e496750c58cfa) (ReplayFast.packedGroup 6 0x2c92409c1a117ca48ec60486970b9e2fd42c984e70df220545fe943d180e4e144098bd8a87b2ff433686fd280a4a8ca1dc7cd0e6d4bde39a881b913247543a948158c361c8c28c86030c12193435491db25ed204e337849f0822158c38183a708762054409882b103617649cd846d0c1a02a41dd8b250d52180aa1cc1c103b550de20b856b02c21572a1ac0d7054550ce0de85eca47716342c18bed17ea50ac91d5431859e0d74a16542b8df61c243858c0728562ff2a17c39507b14eb62b393c3093e4eb4451523b8b06163491d542d8e6e50a69828332a477068491d8bfd17ca2fb45fa9429180e1bf4a15c66d0a66159439a88a30eda4dd2a14d38517b2509e24f8411284b19bc299870309c2158c1d385010876205c419523b8c3648eca1187228aef15dc9f054238d4a0ff42058602a84306cc2e3541f8a86188c391523b8d4a186c39286030c0a08b41ec839d26ae48eaa0dc1971f69505e19d8378a7ab418c82d84691d514f361178208a5ef07141044c0381f2400a0d0d3cd1806068425e92f70a86505a601cbe5279a4bdc0d08c0327aa2fb41e2919d07fa506aa0ec4fb1eb9506e1fd94178ade16f29ead3cd0342150c97b806f00da4b1c1ff832d0e554f369e68bf525ee300c97d8c09255e22ac3b4941727fa15cc9ea54078dfe4f0a9fec565236d4f365f28bf525ee0684601940f082e4f34036853f09ce14a4999855ea79b2fb41e2919d07fa4c4297bd4070b02300c5f28693280e4f345f692f7180e06842e585430b061c246049385255e15b45ec88af0e824c543268653237e18349fe872aa82319fc3868740a80f501c5fa92f7180e068403680690e12163c2ba8745036a06b4823940986d20de2a03d3cd17da4bdc60381a118062f941e28be517ea1c249c28bd909a6127c8c883fd07fe1c8a9e6c57f0b164bdc60381a117ca2fd4384853f0e461024316840517fa4e145ec849f074e460297bd2f70b02300c9e68bed25ee160c60492af115e4c5434881a10a86172c5f283c5237e1834395831d1806160c60492af1166200c45587690a861bfc91b94090ad22f6426385c7034a501aa04c7352336198c33988a917b14f362bf92f6a65f419c82d850d1f114bde9978c0317ea4f345f685330b1e302495788b10eda4bda997cc0317ea4f345f6871503422f941e2932f280714cc2b286ff09c2143c39a876910714f360d08c030dfe4cbc2b28735113247542c692af18114cbe331866d17fa496631685eaa44b1a041d79210a3d71cbc167874d111222aa6fdc67f23d521de04180b088531c249b3840b0e4d0e6e0548eea83435024a01842910ee30240d08c070e124fa45fe9385077249645ec41a198064abc45887a711561da44568bed0e2a4f346fd85cb1336107427086ff246e222c8db85570ab60b2c2b486ef02a24ef45ec84b70b860e6c0d281a088535024a018429180614f4912941118124abc9978c070e124fa4a058722a65f22ac3b4932f0dfe48daa0cc0f72007050408f487797da500c60192fb27ae2f941ef8b25078a02a47758877016e034c9f68fbf20b2065c8015411a726050408f92c700420f6aa04cbf5280610a46019411279a4bec60492af1166200ca049417980e1c24a0ac575270a46dc2b18bd8a8271c249c2541197ea500c2148c03244a302495788b3100650246038709270a503c2ba932ea81f2f645fa8be509a6127c8d55225a5f64f5c5f28b25244a02a403280b71dfd500ea018429180615fc2c18c09255e22ac3b48581281a301c384856d270a1d045ec864d0ca64ff2a06cabd10e62db2a05c23b0c69500e214831d18062fd4a018c09255e22cc4019409180e1c242ba874506a642e2a04c31d035a501e1c5940586ca2af2a01c58d17da2fd42148c030b1e2f941ef83c5035a416ca00c14b036a019c19653ff835a14cc83353fd98122fb438a86910e9a22bc98a90cf17ca0f1420892ad08ea079404e80a9164a0a848de93fb846e0cb29fcc2a3054a092c10653f7849a0d229fac2cf06654fce31a8722a7df073c71353ed810602e29ccd39922094c7e337931e913b19d439e47558af2171a214c89d085215140358754a7d71c2c393489d88522fd444e8bed27d614cc8d9814d27054fae44e8bed17ea4fac9f68c09083a4fbc60387090aea4e143a08bd90cfe2ff41dc856327e30e9c8c453ef98064abc458876d11561da445688310a66138490985650dfe127495985012786198c1d08bd90ae6116a9f6c58f27d722745f68bf50852300c5f283df078a06b4299905b029a465a8e4c3a70a66138438191c8913b2274214533182321e643b352f78aca4dd28f5c70d2421227603585410eab1cac99887268853300c4cd8997085247ac9f593d7181222745f693cd255e1abc20e84e125ee0eec2488755098601c291bc5610ad648dc39a489da7d622748f553eba3d6300c2bf85830b022fb46048be5255e0f1427092f6a7d31c3433f93e78ada1d029f1c57b0e894f863418740a7b7020c05953978ca21d0244ec53d272e4b1c08f80f711394ec625b841309214bde38a88af115a4c5499088910a1e1834298872aa3d710a497b8bf5180647ac9d88bed17ea151c98853b1a5f6302495788b10eda22ac3b488af262a1c3c6fc93b1083a301c38493670e4e4d5430683bb112147ae6018be523d64f5e3568758a79b)))) (q (q (ReplayFast.packedGroup 6 0x51d4a6181a10e265194a3e5475a8ea22ac3b49486a97715cc2ba82fd0ac2336463f81ad29b61db42d185a50a66127c65a858b1935522e5158b54a9075284a404a2b85a628aaa40d2db169d51d6a5092a3168d518609f8124a7cb034c05b52fd8d4e0814305479b820e1e443cd4e9d8d4e1982414c6990e990bf62ba82fc8f4b067474e42fd8b0615cc2c6858f0a9a1584a3a81a105fa331c64c8cb318fa06b408b87190a66127c95f88290b410bf6a3a81a10ac21cb417e932729b2519437f835303021cf444f87a527ca33045d484e1059a51823d2c4d31946538c8b142fd8eae0dc497e81170e3252046448c6d16aa1044054869b0f4a068ca4588a1113e499c86787e108ea0eeca4194c105f91e963d28769291552060d694baa5fb328c6418c6329024bf45a754e586a20b6c09354e39906538624f8c62a97714cca5d92bea9bf0c741c554dd84421de2a6dc8a30ac252d42b785731992501c63f489d8dfe2272a58c2d306de52bca5854d9869a19643ad54d78a66168aa6ac66f2921534e3c28794a9a30b3c1aa8332a99f019416354cd975232ec0e78afea997045c38c94b8a9931834a63c7090e4553163848742a9870b4c1b69484a9830e1414054bf81ee0482a5ec181069952ee2d188299052211aa5cc31f059a0beaa5bc23f28b55216126948527ed52d645888a30ea61d4431b86db0e6952ce611849f182d52c61b7875aa95f19641a854ad86b2473aa55d3d1159d52a616986f8a47714c491d54a78d4e0f5c30154a5839e1c142ed54a386ba224aa50c6990ea5527e37f8738a93b0c7418b52a58d5a4a92a4dc7090e4d52660628094a92f073c176547586de0b4ca3a875aa92b0f1423a54938cda19d45835491874e177aa47c6ff0e6951963399464a91b2e3c24f8b98a917220c57f54898ed21cf290ac36324294bf697e9454a90f4f0c39c8363171d52160ba8350a9074a9c5aa81e503de182c660548191062bd2a3fc3410df10bfe0f782fe8c9702a420882830ede192aa3ec73528f71f343a85479815211d29aac6a726a920563858814a8c71c0433a9462a8ef19cc63654758cb20d440ba8348a8e701ec01254718cea1cd23e1c0a90f8551be1dd8474a8db1a5c917546b822e0f142895469827a047aa33c1ef04f9519633a8adea8c70d9c39e54618b961c5c445545f8e021ce2a2ec24306be49caa2dc0a90d3609faa2cc77b1131515e0f790cca8ab02a434d939aa8a7045c38c92bf89c24afaa28c2d10665513e0a181248fb71f6c375544d845a083aa25c16106f151261558388a88f12742d24fcb9f96066c77a5445827e047aa21c161253951060b0933ea87b0d5c1218334a82b1abc330540f8e2214cca06c751240e168aa02c33f06f14cfe20b85730ab948de37f853323b71ce45f6c89b0b452f661a7824d06f92c9699f84ae902719b437e87348bd7021405c41a183421bbc2f5881310422f645f68c070e1a15b45fe8557074e10845924bed8dde20845ec856917cb15bc8db4b25876e462a0d0c5eb0342204c4198c090b9e476c6038b2517da2f9420e86ff280a4b6c8b7915111560de419f8769246e156a5f2c1a10b9e204c2f58b2517da20cc6048be51c5a22ac3b491db281a301a9fec14b00e1208620b8820a3b717ac2bb8bd90342204c419941f0ada1d143a0867f17fa0ee41d3836906f2455a601c4b70ad6170a592c4e70a7a1be42948c030e4d17ae2f58b2523b54d561eb8490964b17ac3778813034220cc6048bf5164a2f9420e85570ac21bec3858bfd0cda1cd444c91d5287a1a9c37783d70c061c6c29345eb97ea204c2f59415180d17ae40993fd03421a9c233883318124d542f553fd97ea204ca079385180e15cc9fe54378dfe1c4429994370b454d5620e85cf09ce0f5c9aa8526a87f1be4a01c399076120ce35287589027204c2c0883323b62fd440988330df61c2c5fe85650cda1cd444c91d5280630242c5943d97da50ae3888750a8071644a158beca7a319d41b28736906720cc2c08812a5eb22c43a84bcba3f21d42419c1a110261a9c233858b0b1e30245fa8bed0a661c442f58c07270a2f642b18bcb17fa19fc30d93a68bd72fb43888bf50dfe1594a1b85eb0ce64f0ca0188a107764dfc97a86028bd72fd45f685330aca168c90980cd0bea2f642b991b10bd62ff4336940310660f9c1c984af0792201441345eb8c361a0439285eb029e4f42a1bc849108e1da48ea94338e6a18dc3a6532d8e46180c29883bb0a1d4bd6306861b265a2ff291dc60d0e452f2e1d3866f10671c0c2708501106620b49bf88290bb2143c30683bb0c05205630d881490272f9491d8c0910262f2c8edc709180d2f2e5928bf50afe2c945fa8bed1c5a22ac3b4869717da138438886fb0dde1c2c5b68bfd0b9219b48f58735179615a4a1b8bd8964b1a5c2b286fb0e162ff433692f6902b180c304864d0d52476ca19820890272f9491d8c090d2e1cbc409857f17da38b44578815180e4e142b693e917b21d045fe84110cde194432985c910da2af412192f5179520565f2923b1812204c2bf8bed1c5a22ac3b481a1102a186c5fe866d0dfa501439b481597ca48ec60488130afe2fb471688b3100622ac3b488ad264222bc933871103421a5c39187250a620c7437f84e10a1e1444a0283bb0e6e0e2c30186090c7e066c35481e50506) (q (ReplayFast.packedGroup 6 0x585e2e685cf28164d6c6f65615908a1dd2b09c5cf0ba214641ee561181ba1b52b07cdf11bd216746b4560d8c1e37f26dbc5971abd34be6be8d2f05c636dab05c8ab23ee0ccab04c5cd0b9e28e451b860f1479558606e9560a6971bb4204934aac0f1c142eb82ec9aab35546a782e31a3537b66b48db9070a36aa69fcddf1bda143469f560584760cb2b01c5cd0b9e5806036806b0c6957fe20486cd2bfb038c26d55fb8e1a1d22afcc15f02b600924b3cf8707190c4601e83111d0d1f2632686530545148e0e282dc862300fc75b896706163b1c18880411dda474473795f91dee1f24385871b1dca07742918f00abf3474473784fb1dca0c4402087c91dd955e61ca83b492cf010477689670a4a3bfa4b3c9671dee049c18880ef1cde010477687c909f63b924b3c0411dda00fc75b89991e020c440a1812301de1f2438f870b1cde3b9476381dd0a473abc17185d712cd0c4601f8eb700823bb468c8523028614741fe9579008a0c4418587250c024ef2af8c41d092d148eaf88ea9027e346429195f7aaee047a291d5f11d5204fc01f8eb700823bb468c831306220c2c92e8523024157c601f8eb72be20c4c76e55f180823bb468c95f12aee049c291c5230df157c601f8eb72bee01047768311038a57c410655f7845608b476183851d8d57d60a0872aabe708b410655f18c021c8aa94d529023d474609e91d0837b06f40ed434985b209441a453cd8c164f3430155ef8be608d49084b398952129459c55ed81b6038c22f55eb82c215cc94e55e981a621daaf3c6cb0d8a1982af2c4170ad6156a94dc6f72535094e32f825104a64712af1c36f0ebd578620b8556abbf08cc0f155dd803e077aad8c2572612576c11595b0abb71a7430e86cea87750ec3a646d9839e1f6a36bc6d90c9a1b5aaecc67d09961b3a8dfc5cb237d575e09f8120abab1bdc2a48551238e0d42ae9d3d125164a5a3bdc2cd0e321deaae8c58d0ebd573e0a08124ab9b019408f529b8abe108c94d55cb89ce149aae4c3d70a4d571e3b48736ab8b154494e55c38f9a4a8aa0ed18b283a46caae0c3a10bb156fe8ea92aeab7b15fc92a55bb84160c52adcc41d092156de3078689252d56d611882beab6715fc41055b181c60afaad7c74d0c860cc2ad6c2b504cd56ae1698348a52f19ac94b55a98c321a7436747dbaa1e0b343ed485d90322172904c3b9080a4822ad3c5830eb1569611a81e2ab4710141dc55a18d165472288c61b0e510bee36f86db0dba1bec3f0932105f6144418e85310e4d567e7c38388ab3b0ad41c4559b84860cc2accc1bd0411565e25b92eeab2b214443e5593829a564607081b4ab1f183c2ec558d8e020d7439b558ba5121d32ac4c1612b0f139c99f548f8aca523a5dacbb519815616abf8143024249bc28b830f2af9560e31980a700e1560626984dd01ae126aabfc0f901f655f638d86f883a30b8c0e8557b87ba0f649288e9caaf3048cabbc0fb01f21be2abac6a9053d55beab78766aae7182c31a446588ca194422e557185aa0cb21e6c2d904a20d3a0f9c5f903e60f343dac8110f69492e1da83b10d02492aab7c7af03e209c4058556d805203243b3556b881213743cfc6c70d82198224cc8110f3d124e2498498aad31dd43e882b8aacf16748d9556580de01b4196556381c61372ab0c45109b9557e06e84daaabb01bc0358546aa7354e426e54cf80d6533aaadc14d03695566163823704721caaaabd14306fe4482aaac5952a8d554e1ff83deaaa3193432b8460aa8f01b40da553fa706551c15a82b127ae4bec0d2953f1515553e90d87f90715553635b91baaa9701bc03384daaa93183c1d45547a7ae4414aa2c6b30581550e1f5937aaa8301bc163553f8d661654252906d265646aaa9ec6670e020d8c39b553b8d52081c302438f871e1aec42c87feaa7311142298660aa6f087c016803d025a1de2a9ac3b90762151c00b862f26dd1df698a877caa070344a81553381fa1be2a98c5b50a8d54be340952d8e1617b2a95c3050df154a618886f8aa4f17941da47ad88fa14941ec47978f5a1e5aa92c0750155548e03d80d101651d3e8ea921b0e9d54863fd87f923ee47543a7551f8dea0c62a8ec7312a32546e43687f1115e1d3aa8cc6e10dce545e3a69515a3f20cc2a89c23103bd544611981deaa1f0b3418f82ecaa1b1bfca85c5650e71542606f9238a5db00dc97655078bca0ee25c0cb8106ae2aaaa82c36106aa2b42a81c07b01355406056837aa9ff139c29454fd95920d9461c54c186b25302a7dc365158d53e66c68892a9ef4de42ec54f58dca0cc2a79c0c1017e4082794c0cd01863a626f7c02b005e00b47944ddb860e0a641be4d8b9bb6362c2fc8deea9e30c2409254ef8eea211430b54ed8cea1bfc39b48918e1e4abc94a8890a9d7091c13f54e980f602c28f0c3f923c1539e0dc81d0a9c70ed422d54db851e035415f54d9985e53061ab8af6a9770d941ac83631535521e01b803108bd520e183828b2899519612392330fda0cd217ec56105fa15d42b9856f28ca331c6648c6d0dfe19cc39a947d11321c4c8ea81a12942530c5aa54658ae615d42b094bb28ca520ca608cb2a907158437f948711324754430948329860682a60c1ad281d51962ba94bb0ae615842c5946518fa326434b849f28eb06b43a99207a40e1692a32c5610dfe) (ReplayFast.packedGroup 6 0x1c4c8ea921b0e9a190c9395757849608040e44487aa76470c1ff925b090e1572baac66d0dfa176aba9c56f2ea15a76347969caea35d2cafc85590ab613bcba7c42300495d3610281c8ae9713b42108556a46b133491a5741ae821cdaba4c6a10b02125ab9fc3550cca5cfc3b8959aae8f1a2c1b082b52cc15d161b082ab047e4e82ba1c359048e2644ba0d30524e55cfe0e782432b595cf61ac87371132486c38992730c8650eab8dc8990c865c6ab9dd1c32a765ce61ff83d8ae6f1cdcb9ac7cd10c15cce2b79442ae6321cc3e694a0ab67139cad9572f85a60d3a906c699056248343a952e58e8e1944972572d86ce08fc156887327425cae3e088a4ae531cac2dd86d6a6cb133c9b2571fab1a4c14a51559b859e0d6cacd464b8d36192aa9cc0dd2a71560e3189582aa6b100ca9a41f387d607ca91bc565246d4ef602493bca45719a491547f58e261fd2b72c3552e3d5b8e33396e4ad3b199cb71566386ae598aae2c8232d3954662a495c48c831904a8c570b825e5c2ab61c4012d85596e099965aa9cf0854a7341d1843e0742601c58118055c9e2419262adf708d4b7d567d827a59f2b36c5af2cd959c62dd9670ae4b051c08551bf8d2646faad4c6792b511eb61fd87acaa4b02f4a9254f3818653ca794c0cf1e5153c60a094f0a927199ca49538f8b024e3a447c22b111d5c2611b8856ab330344b84422984525662188c03b062155e61fc9578ac530344b14572388065862a17c3f9285d11de1fd8476a3070fe48c147f58fea49cab90c363056235cca9e532988324ca40ac834eae3f567cb32571da62e229439c571ba4360cc2b8cc4170ae6156ab8bd6990c055c5631b863f2a2d5c4e141864908e94cde11b9336ae2322243ef82f8ad730ec4b5c83b4ae1f0db415f570d87f611f41ef570b8a1a03b408c570980f6548c35780b0ae0f1abc43b5705807a04bc9bd57038436175c0e9c1b903a5201635082c6815711a406187830efe20149ae83c70007000c055570181ae120c9ed56ff8a7a14b2b7ec6af0929541e2029506adf717940ef56f982764deab7bc0d510ed5bd632c865f09355bce9a996baade3005c1da56c3806e03742268071002e0eca916c0dd2d85022e11c922c8113022c0448660addf120c06b84d4addb1a8420996eb8cfa1982949c15d02b24a4ab74c2932dcf03548f7443b882210eab72c2b527a24a2c35f56e385621aea2bbc7090aed405e29690170a4d0f6e2e885cf0de6149c152c3fb07b50a761528659053909fe347827eadc3186ca9d55fb8cfe57eab6fc8b30ea55b7645591f728a15b6e2ad855d09ce164ab6cd3270c695b5609f96d5024213bc2ab445d88ba11843409578a7ef0b4c9fb558f8cca563ab6bc0d327b55b5609f96d3aca652fc2ae51fd89ce16342ab51a190c247f43d388b0a32b1bc418b4ef59dea46842349194ada3073c83c56cf8a4a0482b66c1410612047ab65c49323c25a6492886a7092d5b269a99690ad8f19e42f656c58baa0ed2b61c44d01355856b0a8614ad830f6404083dcaa6703fca9956bf88665aee03a96baad7b01ac03381b4ad7702f404956b98d0217b2b5bc1b903e15ad61fe8070ad671c7c07956b18b6606d223fc3fb08fe0f62b57c48b2a455ab63bc88430a715aae4088050ad530084200844d07615a7e06b969ead4f120cb52c0d701654f261fe814d0a324f22b51c783012610941d856a180ee03241c39694ad3f11fc0594499823212641e5569d803e082416b86f8a3c708348f18602ad3710141da5699872a0fe41d856978806151ab4ac0c90862024ab49c0c90866024ab48c07701255a3e1f383c6ad1b08ec038568b829a5a2606981b4ad0f0c2c116832cad0b194424d56838c4e19e43685681aaee0482187c30f0df159fe1fe83d8acfb03bc090567b86021be291fc235247d550e0209542acf3002c0098070acef00240088070aceb01940338301065959ceabb9658ace3101c07084d481031a9c302407f80fe0204330566f8a3659a2b36c4070286146c2a35527880a549a0dec2290379495e1899256acd7019c037809b003a0ec2b34c143297d599e23d84850cc159961aa8892acc7090c3a745918b224beab30c713063e4ce43a6565f87320eda0e6c67903990a4e14482930cc1597606e84450102026ab2dc0eb05c6041a137c06500da136c33e84d484cb099431f826e8bc7178c0ee56598286146c09041f58f6607d2b2bc06900ce0ed4b2ac02303bd594e29080fb0241594624492a0ac9f03dc937564d89160f62911c0692445592e105801b0161075610a81b903a9592611d82330bd9591e24593daac8b136c26a96438cfa118ab20c3f9091650ba916c0e3245958fe42888629a430114023951e9a3b34746b78daf05ce3482b1ec0bf1a2158ee68d81351ac158be1708133020d184eb1786131af9539e17394e6ac7304e40988d2aac6f0344a745635818a58ce03b8090ac6317342e995129a3b58c469182df1a3958c617082e31ae158be110821b1ad558b606280cd19d958ae01f803b1a0158a603d80b4ac270ff4b0956278b9a174ca885625a4361f4a6adc5d71ab534e6020803d1a71588e37985cf0ba214ac294847d07b536deb108d631b6e3582b10d6210b3a166c6f556219bca16646f1561f874e375ab0ecdd709f637c2b0dc4832a4558662e685d10769))) (q (ReplayFast.packedGroup 6 0x83e117820eb1830544a165433913e50cac5fc68b251d62f62b89202b177199415694a51e564e82c5cc2cf05e158961678243039e0cdcb1282f0aa2f1a641239516b16f197c151409d813a0a9ac5ad21b10a95746ae8865723f962ce30c86d0b1631a6c208886eb15f1a8c33e983cb15b0d7cc42889cb157480c0b491f0b15315ccaf058a78dee5f34210855eae9f5d2cba78556b14b057c211855eb1470804bb858a18d2e1d32a4ec10d2939627e20b91fcb13b0d7ca76571d86ba5c72c4dc3b70819626606980b2b11f623c5c452278ad2489ac4bc56927811d7e2c6875eaf9b0b54be65895a3fa624e32b9848b123035c43b5857b0ae612419f987d8cae61f2c47cba909422e5ac46c58d25cd622ec2b924730916226b3187b6b10f19ec3a05885a60a221ac41c69730c9512633b9448b1031004248580fa3ee603c8ee587f8aae05d42af5467847e0aaca3358798aea1d1437786f130f161f6273858d0abd61ee8ea87b6b0f305842ba834f0cbe1572c3bc16123e1512634b84112a39407e42794489d733ae480f54b7855652dab8bc69d0c325c5c9085875b05e2bfc1558b54b0bb3d6c8d884fb231153f6c2e94fcb0e71a8425c86d28dd71cbc375573dae2a5cf2942c66b250961c69578ca0afb74be4bed855cb0df0584515586d82c25c62ad7c68b0cce50ea322c7ef0c891bae32086eb11164c5c322c8ad2b5d19063228640ae3b5c74449586bb0d62eac1b08b00b0d70d8c1b28aa2b0d305c423052d38d464b4ac33d149227a13ec7a258658cea0d94a1d5863880a5862c30c3ff0a59617e11582bea4bf4314147925eb0bb0d64c2dc3571601616635692d2b0af16343ae554180d25502c2ac58f25f561463419850b0a713241da58518afa613e1b48746b09b50441da584b82c2471ac24c58d0eb1611e0548eceb08b47dc3988355059e603c44458438c321b4ac20c2d32bc60dbc7ef95d4b07f138431d583d882e15cc99f92f92fb713b427797db0cc160ee031803700620174b229486af4319f425c97a0a8930d94a24583997a60e9c5f858379db23ec40cd9042b06b12e4209845eb06710041dc58318ce631a2c17c2b505622a3ac16c36927ed4dd62b09374b0571a94301582988060ee243ac87508751ff63fe90b8910b21f443d888523ee1ddcc13c8032f916096158868f0d7d608e01b80350be5608602a8024b03f13bc99f581d899619f42b5981b882e1182bdfc67527a20aac11f97bf1141606690d959aa59f1a8c1be43c187824b3a914d3d1260a566a263c461098e118a31dc3590e5a0b4438c863b24521cdabf7c2d10dfe5fbac0bc3f72d5960563538602b0271bfc396981189c25ee2243d73b090e5d2ac07c6450dce0cc2c06c41d0ab55fbe27097eeb0171d843bf54ff8a7a53fac04c10d03ca0c6a1a0c24d06a20d3416c82db0682195c21184212ee2011c0125807806200cc0c658058a8a14f409155ef8e1657bac01c3f526f560061d3843aafff1abc24b57fd847e56b2bfdc3ef2d595fe618f959cafef0d9456957f59616183c58757f3807e00ec14057f1a60a4f42bf7c719244d5fb6306953aafd7011c024860aaf930ac434797d72f9253aabf4cb1d05562aa2bf3c825095956769e8884f2b395f962b781612b795f8e0758106901300ac01785068753209c40483a8afc31a042f754af85a60dbca5795e2ab3b0d94ace57b98b965ee2befc1512fb95d5e16a9756afbb10742c0855aa1370084011909aafb7093c1258024afb31cc416893590e323632bebc24706695f5627d906490db172c349886cafa7139c37c55cb8afe572abe8c19707155f3e01183ad2bdd5f3616b8024af97054419b57c983320e32bdec68d2f795f1e357841d0cc15f160a895bcaf870ed423257c18d5e1242bdfc7bd04d55ef625086b8ab3f0d5cacf959aaf77540c0c657b98e2a222abdbc7f12436499c3fc827d0712079418e8314af6b091c158959f06615ece3528604af6303c408557af82420c62bd6c40307615eae15a838caa9f553ca2857a988ca0fe422e475f8d5a0dcc3af57a7884e1afabd2c5832bc95e8e1cc97a2898f131c1da57a3880a0ec2bd0c41308c15e7e0ed85eea48719f4921579d9d7e066c7cc579b80d6019415f443f882210fabccc0db01355e5e33b886caf2b08dc15f52d787063b327d3c0f72d993b367d3819b1d993e5634692d69d733ae40cd8f9488b3094c94d834e8893112422c8660af27193432b845aaf230e5c1db578f88060ed2bc6c61b0c095e2e0ca80db239940de765903703363e929fbc36d27ed5e26af7976d07612f661cb83b086972f641a5578780a21fdc2565779832e4092877c56f2b7943b68778f3509f243b2bb9d7792ee62c4ab0ac3f52c295e162bd8748af070524085578180920f5401256d186c25b42bbfc22d04155df61189766ab2b199430795b72b2a5292bbdc143024155d61039574aef30ad41558b62aeef01b499a577581c60b2296cd2d90cbe156abb9c2b1152d0d0637b83410ab95dc614f9261054d5dbe00e80b2aedb57bc037840503b617b2bb5c66b04d55da62328461006e1062bb3c0d505915d96129929b06a157be2f995ef03b54ab698a92acaec74a5c437887a85f30be413e92670fc55d8684c82611c91176e9bf88590bb6096c35d575f82820482baec60d0d755d6e2c393d6aeb3) (q (ReplayFast.packedGroup 6 0x1fce3b687f2aa8f01a4aa3593d89c264f23cdc0e902521e6ac9ec5330a01546e39786970822546a41ec83d0a25363639782d11b1a49cac9cd2a3035a481ac93d48f310b226ca6b54718c1e46faa12c4a5291e4f0644d9212a5174a2c9e0540d81c6135a9cec76d32e94c6e2b4931f26f21cf290cc58f23c9482e389973ca03f407c9e851f38d46490a8edc8ad25b5425e333948ea12b06b41ac91da9c3f6214c4e4c498d9219821e8c3d10a5d2216442969c988f1a7cad34c458dde160cc9e95a6987b19f49694c358ad6483a615c581273930863e6950c982b2fb4a864c03af364c8a5e4c8a110b25a72566c70b15992df631386d6959b1a7c98d49bf9806311c566867b137e30d4598c70927cd2b364df8c351806311c70f8c49188a1a2c3a988af26fe2cc461e8577182a535456681cf16f92cc64df8c3518064fa462349bf9806311c3849385137d27060d6940c937f06b460a85951c3e31246018c47137e270490585310e1230ac43094a117922cc49518c210ea61abc3458c450cf6658c98d8727212a4824195918d20a24c8c84b4c2ba41614cc6158c03188e158c458876d243247cc610520b8ac6168c42588471062475470f8c490ea21d4c37186db0d161404cb18c449c3f482c61a8e1f1856300c6239413182a61546108411093e509493e8c3ca4bf134c831520b98064b8c6234e1f9c3e161ccb399389c3f16446018c47186a1634c9392e7182a134c6228563095215d48d24c03a416300c61a856522da387c2b98c14a41765ec6018c3524be3124c2a8c21094a311434f920b309230aa92fd97d180630d42b28e1f182a1d2ca1b8c2b28e222648ea92a30ea60dec610868b188a162c92f597bb2f665f660181ad186965ee6018c350aca1694424876928e165de2b99202a5c31aac248520b980630d40d6923706ca2b32601d97718561bfc9708c490e22300c2c08c210d2e482a601d2e11892300c610869732ee30ac38886ff241761945664c039c3e3054af28c0302ce482c56652e1b2ee30ac70f8c15326a160c2779967024e4b845e459798c4e1b3acbbce1f2b663052827c3fd07b9387ec4b88a30eda22648ea856932ee308420e9979186a06b4a6b8c2b2406162c8f898ab02e610942d28e1f093a12a42188c45209e1a84b4c8490b2f315bc9018c2b25b661546245977a5463124cba8c3517cb160c5f25975835a4862cb9c41d0b1e155acb8c76927854c6e33c86272d064e8c92c86cf26361c92cb7c6fd0e6a226c2d2596d81be0b22945d28b304965ae00c8120b2d311a47e45967a54a4b9c97d8b31188a308405482b11dfe4ba4882568d88125a32cb2ceff03363f52cb1c3a1074e20ec61e59618cf64b127cac2b51f294e4624f9390a8e3159437f94711599657e0e382dcb2bb092cbe3595b85620e32b90c68b0ea50a1618f9720838708ac0e1828504116566273938eb2af5acc085480581aa5b9c40280b6b2ab1c243a059538e3e145c37c5951a1fe3ce427d90f6b29f414483384fb1e41653600e801b2f111b661b086d8b297104c25c845ab09764742ba984ab29312e435092eaa82b0934a0a5755aeaa4de4409594790b21fc2bf8d7f126b1610e94181bd0c0952463819490af9f1a04be7574989825d22055c3e7015560ee33c9842926724ccc1d54d58e065352c4bc6ff312d53fe2bf94feb06b19f4c1a531f8e064c7aba6c2d52e99529633894a4b23b15d41b48161069e1bc4c8e91caaadf00fcab759458cfa1b42ca0c66f323d4b8e2c1856d32824b8cca1c6572b4d650632695a6b27f15a4bf7464b848e192ac9ec56f0cae155ac9dc40709a964e62c39932b26f127423058db8cea636ac9ac583315164ce3ac92470eb9645e0369916b26302a477d592fb0aa1352c96c28b30bd64aec2486570ade47f2c94c67f3045649e2b8989eb23f0e9cc8f59259142205cc8f4f4d89ee3d32c91c7710661648603284d490eb104443a591f893e10eac8ec6510e91646e2b18c80b2332164c8a591780ca135ac8ac68d094a1ae2c89c6890d711f2e98e87cab22341040cd8ed6866f486c19b590f8b0e4b9a7cac6691f2964360d685a6a8530d64a148738b2174de439a590986aa0bb2c83c3950765641689291210b3640bac81c6a10929640625486690d7d63fe34586b8b1fb19a457058fb894a31f2c21c69d308563e640883c8b1ef045c73c58f58cae118a62ac4a5095231525c2c4a9170963ce26098eca5cb15b497258f18cbe0a82c76c56f31d963be1eb852e8feb090c3fa53978ab2156c3779396b1db16042e14b498d322d22b9ec2d12e7913c627984f11e991fd634587f4b1d7194432b86d096931a5c5a458e981e25e0ac73c4cb0dad639634e860688331a0420c98e50049048e09e8122b1cb0eb422d587db0fa6122c71d7152875638612398dca5c74b8c3a058df8d3a186430158d38026634ac6ed8d90661636e1af945d31b34c1439e58b38d3a62cac6bc6ef0ca21572c0fc1271d76607ac1dc67d006e00c4c1a983ab1ab199c39a58d380ae042ac68c23724a551662e4945910255aae345869719115a3eb55968eb19f090c3fa58cd8ac25042956d577024d20f6956883ca7f30a7411793f8b16719e4c5958cb82a24cfac64c2473161631e121835f313a4c14198587986d261e2c62c73104865e5e2089796b1870f5cae4964f0a5d) (ReplayFast.packedGroup 6 0x681e18e9a070b9a333c5de8705059e2c4c0e782ed303360643e95a0786ae2c4ad02c5cd0b9e1bb411787273407102c31a4d599b6236541c28d58b403101c26d58bb847e62eacffc53d298d67f632986590da167ee2c3875ca7571a8c9d559f981be5e5299dc407267567de859910504ba3972cfad01b1c42097481459e9856243cace2d06b236216748d45941a1f642a412e8e54b2331c7c82a58cd8b3616648d156858dfe4c6a9a7c2ab056a24e296ac3590e7d219644b8865237d476e318863300e114be8ed852f136e09e402a80490086016c2bb870925aa26bc9a684d70b6a621a96ac709092616d43a0864d2d093be68d28ef908d246628edd2d504f214bc4db91db00860124c66934eb1cb1c44c3258cd896e124a96ac9cd0a5e26dc13c8049008626ac96a89af092616d42b491b6abc33bec7e8819b20d54b5696a89c71356015402d846709ae128429789b704f2010c0228ef11f8e066ccc252d5a3b609e429789b70086012496a934f935e4d368d5919d08d23bfa8edc04304f214bc4db80451dd31274cb29984937b139caf0452f84f2012402289bd09ce14ba4dec59508d5181e27399e88b3f1074ce2450fab7e26fa13cc279135e143c02b805b0b16151a235c05b00ae151a13cc279139a1bfc235427984f2143c4db805700b614c42a38607319a167c42391d50b1a4a8c4e94607802a127425289c70c4e4a0c98986d688d7143c23585db8aca26da235c5310a1e26dc13c80570092011c02d846b1132228c8ea876d0b3e12944e3862731ca151c4df92af0b1a274a235d34d0e7109e623589cd08ce016c02a850f04f2135426d867d0e124d3a235c5db08ce0154287805b04f2136c4de804704ae11ac4df45db80aa143c02b804900860114c9889bf0b1a26cc1e28eed1f86066c0da905a84f326f42ed89cd04f2011c12b89bf08d61bf428789b70a624eb44d592eb0cfa18343038863237e16344d946078cda1bf442887690bb2204c1d08561082e116a235c66d0a1e26dc4e992af11561da4a474279937a176c4e6866d0e5a172428789b70092011c02189c70d1a129430389d31dd226fc304860b0c1a1aa4c8a8ef32322435448e887d08d609e48ee4ee98cda4abc3079919115d181e28789b7138e12944de805900b664c44df86350c1e46b22edc9bd0a1e26dc00b8043008a016c2988709270a0ed44d58563093e65041d38edf102e3edc0cd884d0b41143e2d785a91dd216044d785830afe274c34b89b30e220124023853109c267d44e685691356236c2ed850f137e186c304450f8e220f14287932123b5176e33a86ff0092011c00b805900b626f41da99a1333e271c32692872ae650ec45786070bb6183c4df59f58092011c00b805900b61c249c294110e8226ac1d889bd0c9a19ec1d389c72ae61284303917333e30f144df59318d4a5faa9f0c70927c13ba67748581135d3ba62d785a933e216c40248047008667cc774857f13660f144df99310c1567ce0cd905720bf11a482f59f18092010c0228fbd1f8a67be2348e82b263010c3549931123967b6350865108f21b3acf5c3fd080e1242c04c61d0c0548fe33a98089c8f00d491f4e3b80420f62717ce2f1c8e38ec183822d04114c3611f930c9c531c4c71459e9808a012429752bb8dfe4aeacf3ca131422009295dc9ed25762982cf2c2d50df1678e0b099e18ade5f72cefc31f203e2bfaceec29323dd676e2868fd4b3b30e0c89a546981de51a2b5ac0492d69675e209844d33ab0e5424a59d39fca594c2ae59d18ac66502c61c4e7318502760f2809cb39f44e47a184fb2289673645591f72b3563e6b3287712e890f260d69214800701449bd88110f1a000c1e44281b1f2014213dc2810c8609ea70bc6951c2d672e1af82430fd71a643f559c98b065d4ace3c1991db56716355849aafff104cbff5983b30622bace1c3fb07b96706167870131b966fe36f8736b37b1c5493d57418dfe5d02cddc4e10e221baacdcc5510eb166de97c855d0842108ccdad7cd0df166ce3359762a53f1724336929f132166c6c4b937929a95456121835f0fd71faccd886df2a2966c63a686db0fd54dae33387369c2f4dac0f78e1704f966be11a81deb35b0b641288350909f213c43959ab9d9240c4cd4c19b1f45669e7d4819b1d9d49ee349927ab34b090c1ab8330b1c71ba437186dd06b25c6eb8a98e32e361cda89bc4a90cd260927a0cf4109fa44dab89c69b01525c4a7d0cec71f42066c81750958aca4252975c69f25d565be3368567093e65ba982c35f110e4c144c84253868e094a979d3d1109e4bcacd1c151090d647e337931f0ac6647ac64c73131916676cce845ab34319f4265999f882e15ac22d444388861b3accec18908bd662ecc5931eb3371b3c36880e309a9666632f845ab32f43dc2eb9082b32b15bc935599381aa0a34c2f5991840a3dc2cc7c35f287566361ac943ab3174de4c4b59898ac2480acc3c6a1092166168d585bb20d9660e9bf931eb3031a5c34c8b28ae931074ba452998d164a62162d9492f42431406d82c4b2ff2d44a9d8beeb2fb4754a7a597b8cda523ac8fc85d323d659e20986a1099619f424885792af2565acb1c55f0b5a1572c04c23f23b94bf6c7783d726aa4bf408e92b4a9eb1d4c3a8864329e921d6c04851290930e9c43a482f905e21223aac4cb0ea9))))) (q (q (q (ReplayFast.packedGroup 6 0x37129dac6550c9e1b529d5cd2f0f5e365c32a864f275637143688d7d81b605c46be836a9b8b547c6e2836306ca2ab29d5c7af1b7f1c846a04d7d94565e526a5c7af1a5e00c46cb86550cba193c36a8d7d01ba364c8c68d4b05564ea44a24dbd99ca36f42188dbe9afb0d64bfb4d41ac3a34c2697c7af1a82589c6974d4b8f5e547c6cb864f12220dac58a9a3529763712697cd2f06d635f458a4d2f86d634bc1b28dc89a831ebca8f8d970cba1bd49d58d4b00ba0154b138d4125260d3c1a8830934460d4c02a805d0cb61bcc37a864f0dda035407193bb030e11840d286550b9a193c36787210b8e5884d088ccb18e2422633896849a831ebc6cb951f2756352c02e8055034a1bcc32e86f5304203540719089035a0d3c1a893b516060c240808d41030e1c842e358218caa193c0d68b0309a21b526a5d86f1a961ebcbca951f1b2e1734b13832b3042250c4a28b5d1642476cd1358218f5e0cac194951f1b2e173415598211b4e18c499e58218f5e547c6cb864f1e5e0aac4bf9a351b4d352e9d587af2a3e365c32e86f50c9e24448448351061268d46a0cd41032e352a9d5cd970dea60841b68a2b27ee3f7c9d581670f5e547c6cb864f1ace68d61959582a757195432782bd275668c606b86d49a9f337c6a9825d1a9d6086d1a87af0cba1bd4d1e834f02b20574c109a312f2a337c6ab825f1aa568c60ac815d30421ebca8f9a311b2d60862e985d100ba6082d1eda350f5e547c6cb865d0dea35a40b38351061268c402e8055347968c6cfc814b0b9a193cd18823b0c62560c99e897f1e5e2512d1ac7af2a3e365c32a865d0dea193cd1a8911121a42241a88309347a359c69a8d45033a0cac8ed8cfd01ae035436a5a3d8de61bd432786ed02f24eec06980b724725e549c55a358dea19741a790899222243494947af8f5e42246f64d33a4ce4c3267dcd3319f6066c6a25a07913e21ca844c7af211235a46e483811b7142261b590890f025e6c44787af1a42547c32e86f50dda681c1a89a35057e536c03480db276a03bc08e818d0e4e151c6fcc5a91bf168d611c8dfcb40f348437a833f25260c5402e985ea1130d4c690951f1b2e196c2e68a2b29864a4c4998a7f12fa296c4fd870120eb19b498d47af8b9e174cd1a87af0456082c83a836b02ce28aa83ada350f5e174c447925721121974ad58d2f1afb52ec6e44d2f8b9a2c546be8bbe8f5f68d406f90891a42547c6cb86f5062a34bc15f90890dea365cd1a83152a3e3484447813f264634bcd1e80df05ea09c4d0393f720ea01c49b287af2c5752ec683cb1506ae313a3d7c3e32c5637146b88daf1b06341c6df840b005a087c0dc81f1018637043d7813b0ecd68f606f9a3bae1e0daa697c1a50cba1bd42e68061057608e41bd9293069e05e46978aad17662efc59086fd25e568d66909a351b2d41d653f897d20ea4172d1cc34f06f568d63769a35346f05343935a358caa193c36a86d12feb0384ac14d7d989e5fd46be5a338cda5c7ad18c6550c9e1b42844da311b2e195432790892c621b4ad18da093462564e2dd9592b463365c37687250d9a37b2a8fc6ed0c1a547c3925a2f8b9e174428e83dca4d34c8c934551f8c1a193c6cb86552a3e1b42d12c6fd344968ae2b08dd8aa3f0aa418e951f1b2e193cd1680a7345568b62e6897f14ba0d8c6b9cd73132168ae6cb860d321568969e8899106c62ab2d10d48506d5684e9e8972b2e896816949834eb217195432786cf2696038c8c6551f8c1a4dce6cb86550c9e1bb45408a7f0d9e1b4478d87252696038c9b9488f8dea173c2e98317111e547a6adcd5b1a9d35f61ad8d7099eb35f412e8cf4afeb33440e78b149c8f08d4723960d881655ca6ecc5d30ba2684a6ead90b0bb1325e344868d192d365ed0285cd0b9e6884b069a250c1a502c3908405345637546f88dd7331613dc6fb85791b2d3756d029a212c1a689411d9a1f3456589cd148bbf2fea2c52675cdd91baa10c46755a2bb44a68842e685cf28161014390960d0b9a2eccd148cd106c637c46eb8dc909ee13ec6fb81871a6168a632786ed27cd6896d10960d0dda68a43919a251bf968a619486550cb61bd42e685cf0dda296c52e8ccd1bfa4ebc2a1853d26de4ef46578de10bf20f146c78c911046130c05684949b2f2b8c2e685cf18f631dcaca8b929a3f347c27d8d96ac1b68842e685cf2c1a580ca058721343e1024d1481b52c1d68a62e785cd340a32fc6628bad2b2a2c0abfac2c9056a073c6b6560db40a17342e797f5197e58346625a27839e35f2bfada21340a37f419497f5056a36ac16480df24d16896b138d7f0bae5c8c6eb5a218dda682cb019a17343e1c9c2059a21036a585ad11cd7f1b56097467b5a218dda1c9c6f685b11bf1687e2e685cf343b01a40338634b43712a45815a198d12574ad0bc5cf0b9a682c11c935b342b01a41645a13abf24be2d08c1ad197d5fd62e685cf2fe9683e35b8daab40f1bd4147828d062968165de9a052c4e681ad06c1cf1625681e2e68ccf1626073c6bf5a05b40e31342e68ccf0dea682c3069a05062a0db45b18f2f1625681e2e685cf0cb61bd43769a073416580cd0287270632102c31a961700ce06d429e85b72da9648e12182cf070a648c9d05a0b8dda1c92d04c6ed0e4d42262e685d3335d0bb616787050486073c9d0908905d9) (q (ReplayFast.packedGroup 6 0x1c9ab0fc5cd0b9e587ab10c3e92df1587e366935aa7570c2c9d5561d9bd6143469e450789c2141ab08c66d0dfa216ab07cdfd341e37a2af4c6912875377e6f384691bbd375637e866d1ba9547e09f94bea9d30ff4d1754738de6502602280490a554ed60219472a6e3101c2a3526981de5962844c5cf0ba2670a82ec22b051a208a6ddc077018e02426d8c0750121369e14788769b2b10cc04a4d858b5e151a69bc0c90ee534be01f821b0ee5340e3a081810e8533d6000809099d30a3ca744c098e0a1c045844c058c9e1bb4bc249a5817e032c68146d38d161a4458643779b62065c0cc8cf885db010c02382a6842333a432786ed19ea0ddc6f68dc9042206043a0421185da17341088c0118160ddc6c2860d0dfa33a46f685cf180a26943768727029a1b4c6049a19158133d617682111346269432786ed06a61d0c67a8c0a86ef0bb42e68211180258c41bb8d7e99eb0d646ba8bcc8da7195432797f50da90dde56081cf16e108461bb8d3706d61b4c1bb8d370422369c6748cf51a5e36e267accf500ae49a45224cf59b2a193c05382ed1b0233d43768ce90e4a1c9c37986f52b064e040a49a2b25261e249dd81891bed369e69b86d31b2a0bb46c0837706a6084467485cd0ba21bb439287270d9a08e431885452d3636ec6d38b5d19ea4cf26ddc65b0c9e66726d3c6ed19d21c943068da716ca365c5a14da799d21bb439385450e4a08e4306864f014e0bb46c08cf526de369c540908913fd36566749a169b03173c2e9822b041935560a693229a5f0c7c59046d3a0ba33a46c08d950caa173432785cf0dda1b4c5568bb917661bf4d0c8bbd0daa37b42dd87268da736046aa905d1b2a33a46dd82ed0b9a173c5568bb91766689445088592b6e2ef43698d2f341237b467a955a8da71bb46b387290da6556a82ec60d1b0936ee0d68bac9b6334d40ce8cfc9b2b34dc6c08bbe9b0b33a4d054d8199d20c7c6dc4d6f848663726aac211152e17345ae8ce90ba607846aa8b209a6f33a469b8db106ee0bb4a044d379a6e356632786ed0e8134de67485cd063e2ecc214857d2c32587c5c94d2f8b9e174c684c22f04190dde1bb8dbb19d236bc6848d2f1a6e41746ba4d3799d236bc684897d1ae934be17683789a1301140238d3686ef33a42e683770026015c433897f021634721bbc37712fa2ab41ab8d7517050dde1b08355121a35d456942118b9e174c1768271042234241bb8d8503de33a46d8831f1771342668496311a5e07bc2e785cd199a33a45dc8b0f1aab0c7c0e78d6e9a5f1bd432e8d55069e0d4c68482a90b9e174c1768271042233a42e68d81063e0da45568bb917662efc11f869504fa34bc3e24d558b9e174c176827104224ed413882ed0b9e4dc40f78a6d252534261388ce905da3554a8f837d1ab23654af482771a11547e17682710cba1bd41be83509aab173c2e982ed04e208449da4d379a6e0bdc6c14ce99aaa33a437697230e4554466ae8d510bf2359aa43c425076d4dce9b98dfca76b0df46c253ab8b9e174caf94dbf8a1a5ab2674cd550c9e36fc32a86d12c621b3c071823705da55942e693af029e37d499e4cdd99d233bc27d8cdca6e7363c2fc8de0a6e3269453781ef128936fe2e985cd2a2236fa83ac2372ee937d66fe8dd70bae35fa6dfcdbf1bea35542e68dfd1bae35fc2eb93af197e053c9344df59b7e173c17685d3046e08346aa86f50b9a1bb49d785430a7a4ef46fe8dd71afe363c6f085f90bae33326e2cd5b1acd36fe6aa85cd1bfa375c6bf8dab0bae333c15a8b0a9b2f1c0c83a4d1f9a3e36826becccf341a2ef26bac65d0dea68126aacd550e4217342e8969b1a81355611d82ed028e0cb267ac6550cba193c15e9a31054133aea5287afb16a566a176c5d30b9a1ebc6cb86ed1e36077c32786550cb636fc1768d21111e10a43928727028668bcb0c86cd1b8a476c9b895ed01b6035415e84951b2e1ebc21496190dda1c9cd1781430ba6173478d81df0b9e33d46668bb3192231dc67583c5195e14f408e810b3422355267ac6ed0e4a183439385cd0b9e35d467a8bb917262e7467583c5174614f4c8f8d7c9aeb1bb4392860d0e4e2b8c5768d750a7a647c5814cf59e5e073c67a8b429b8b196c2e6864f0062296c486897d290e073c67a89fa85db36fc3d786ed0c9e1d0c6fa83690656365c3d7864f0caa1b3c9a585cd0dda3c6c071933d1b8a0c74154874306a64dccc8589d105da25f29b9c97f05da274a6facdbf1b8a0c7415486ed0f5e193c6cb874306a61d042e686cd0e4268a40c083692c1e30ec65f82ed175937166cb86ed0f5e3c6c486891132161b34318872126e2583cd148b029b7f1ebc6cb86ed0c9e1d043a186550da218c4b0c8187030236fc6f64da7921a24448ed4d7d960632fc5d68f2f16b135d62e78b0f15c62be457683c519d5352e2be846299eb35e467084311ae91b4e32a864f0da6369c2e685d300ce03740ef8cf49a5f1da44c847af9a962a0469787af1b2e19543278d7d346a036cb084d7da6e6352e69787af2a3e35f46a58dc500b600c4d1581851be9371619481471b2e19543278dc50da60374b3c810a9b8b00c418e82a901b668b48c64d4b8f5e365c6978d7d0c6205ac19481470cba1bd408581832cf20d3c06d8d4a9afb4eac69787af1b2e17342e8832906565b0c9da8d7d2d36) (ReplayFast.packedGroup 6 0x574c960896d0c1a54ec4a346d3866e00d401b86d312ca337c41d870b0be225dc4b8860d119a1bfc34595d28da7263447a8707066e00d401b8cdf10761c2c2f885f30c36198c47e89070da61c3c6b1498d866e00d401b898d1a5221ec8ea89bb19be1c2c2f8861b1bd6299cba3870f1e5a267a4ddc98d14aa34a443e91f72b36268c4dd4d29931a34a452a92c50cc619ec34189e1066e0174018803700c20b24527868b056a1afc69ed0f7086238e2694c337006a00dc66f870b0be237ac3068f84931b00d401b887311422164694898d0e1617cc3408f1e931b34a4439889923aa228442c8337149e5d1c7c2898d0c1a34f278fc733066e00d401b868520461c2c2f885690c1a3e144f64d2990e622648ea8337006e20ec78f898d24ea34a2811c733066e00d401b86850e1617c430d860d25763e1634592969ef3518c9bc91ec9e5b0cdc957874d14ce1a2c93a8a729e3f0d9419b867510e61c0444f885b0fc2292471481e504ad37ae01b8a55107629ca6e7c61d0e453686480825711f936360188037082e15ccb2145ef8cf217ba6c5c9972a764abc5304d818e2636326b7c683006200dc6b7494b86d2252a6b7c4171a95359e1d381cf2141359614583189ac70d8ca1d4d5d807a4cc26adc1cf2ea9354651582d32592081c8e94d45ac0e47b269ed53b1a534abc5244cff99fe118a68fc5c926bd346e0ce8f849a273aa47c4819d1fd128763338701059e50b23d2cfdd0f4a3de219bc3370d5a017c02e8033006e018cad381b5143a4a9cc2489b50a8e33f2682c17523e1287602f805d0d5a569c0da8063254a61242a38d051a2628fc4c48a1d1a2f1bfcc1f4d13806600dc67e4d0580be0184384832d0e4d34062a3902294db199ca124a43a09a5f5478f4337866e27464868cdf14b625f402e803500c2073c4e88a7914630b2415a908293a3337c52d8035006e19eccaa857d1cce27ea4d1c24d32390cde4be8707006600c453f872d121a0d9c5368a5b0b92073c521856f066e064cade8a3106d6138451589a30e321f6a19bc1cf06ce05440b089d1059e090c19b8dd29487073c33a83670e0e017c02e8033006200d401b80631486159439e88a126fe47b4a4889fb0ae6105c2328f2d2c8a13eccbb8547215529b64be890d0e0e00d401b883b0e1617c453c860d0c3668645364cff8826136a67ec1ad329d33e61e2926c99e726ec66f89ca99df19d46b7486f8b9221bc3db93a099d31a04385982299c70b3c38385690ce6338a673c3a723d9338e1ae98d90665337e38699288c231844acd4cdd808e010c32f8657054d336eb5d84692fcd1e5e1fc990683a307443cb965a99534bec41983de97f719d4cc7480f835a48da002c005101e05ac447c6f30cb606142ae480f800a01ec6eb880f02ca05cc68d84fd1ac5203e002807b0de61bd408081f5101e1bcc002865b02fe1572407c3771a89013e6b0804f1a3507d601885d30ba24ed2027c4fb1bad012e1d08d1e800b01ec6eb83a1111e031c66e80051aa63684025817b1a3d012e6eb84f71b45001666f8cdd17f6422466d807b0176375c1d085cd0b9e3674671800505ea360491c8d351ac2359ca888d5d0a1a32a2002cce319b6223c05e807b0176001482e923919f900166718cdf1b3a33745fd908919b601ec025804f009a02ec6eb8ce7247235846a895111aba0e4c28683cb0932203c00281f499cf338c66d807b017648e469a4ce399be367466e96f897f71bcc5fd852a99bf337466d888f019201ec05d8dd71abe378c0da814509f634a266ec0bb19b6556c66e49a5829a269266ec07b1ad132a665496311ab5336e447807b19b633742dd85af1ac933760648de899b7223c06486f319b614ac29485851ba237a266dc88f018e02f403d8dd719b633746718ce719be34d42dc84f71a79339e6eb85cf1ac2344c6d085b30b72367482e8d3f1bd6362c21b8c6099c7375c1d0865b0c9e118c2dc8d6899bf031c05e807b1bae17342e78cdf19fa354c6ae8d9d20ba1434a888c61074e32a266fcdd70b7213dc6fb4cdd911e032403d8d5f19ba16b46f34cdd9bc6375c27b8de499b7223c05e80c90b9e174484483e11a22122c6f34bfb87f6588a447c88f1bae01ec66f83a119e6336c5fd85b119b9336e6eb83a1029a33725fdc07b19be269605d81b4911f33cc03d8cdf028a02ec6eb817b19e213dc8948cee80f701ec06289a5017e336cb168ce7051e5c9c679407b819a01ec4d2963d017633a46e7407b80f626946ce93ae80f702fc03d8ce31a16375c4d28d9d1a2e174c2e6951319fe175c01880bb0b9e101cbfa8cf92c3e34042fc8a4b266e223c68282f717f55fd605f807b2cda3452b0fc0471b024cdc4474ce3817e01ec6e8847d1a2901ee03d89a519c649826e8c5cf0ba20a92671c07b0906338a6d2c28f0161338e4d280bb19c53676204961e99c702c41478dd0934b032c4d28ce3019a3674b0d8da49adb084c11282211ad95b261f387789adb17342e981df1ad9369e06a8da6ac3b5b243b94d399b0e4eac69c52ed84764bb2a1ac6550cba173c2e9822d04160834924830701c650d2671c0cb018a338a69dc139025634ea6c3c041007e361a6eed61d1bb958f6066963ca4a708ec9294dd79bae5c8c6eb9863275d5e162d8955aadf31bb439456c3827e06d2b42c5cd0b9e1bb426585bb2816))) (q (ReplayFast.packedGroup 6 0x2782081c031006e1a0c22f40278eee09141d282b100a601740308027058e0cdc34c8103006e1b4c46688d912960e3c2bb89bb11bd0e3e47783690cca00cc01a803720f23ccc87182e30bae06b41c7494b8e120174019803500c60d4c68688df123623bc26e84a91e6e0b9c83f491b8e124f8a3bbc245074a0ac419b870900a601740308027058e1ddc1a983611a1a4f8c4a8805d006200d4031895f09ba12a471a826120fd1dde1d2866b048a08fc158805300ba018401382c7066e1a643978031006a00dc3bb90791c62438c6c8891b039e175cbb1840f085625443418d4a92370cdc029805d00c2009c1638245074a0ac43bb80331e6600d483c8cdf0d32259417184f08eef0cdc081891b0eee0da4679491b92960cda3bbc3a5048a5d144f387b6874b014c02e8061004e0b1c19b8cdf048a00d401b8a4f12e2240479783a3a69e665a19bc337004e014c02e803500c20e8c16390828747040c0138a730562091219bc103004e29cc12282b1020625dc4838103004e29cc12286990e5e014c02e8031006e018411f866b039e0b0c52a90f71c7236a438583a3066e21f44f9842b23b90e8e01a8037304617c4331975c84fb0b3ca8b4263848a08fc34c895113524e843a787b6804f040c1228777074608fc34c82ab12361d44457926704fa25dcbf9930d00a61e040198031004e00d401b88b706a6420c79c90f71c7236a48e0821f04c602f403a813323be10ac04987830f524dec1d281d492371ddc08189770e1e1ddc029867b2b6225b23bbc3a3048a0aac34c810312361c3c3bb867b19be014c3c080352b62420c0e78a488eef1acc5338deb04ae5d140f287b70eee3c8a48dc24507460d8435981030ea222bc45587bd23ee5d144498cf31bd623f61b488b687470e8c0818907116f19eca6243a382060e8c48344438886666a1d1c8cd0cf60d4c12280532b6223f495788ab23ee224c1b488d8848b014c48a824506c2231a122c053020624fc66f892f006e091489e83a70bf62482122c053020624fc1b48053122a040c49f8cdf125e231c0e7867112360b3cacd921b0e12389a120c4fd2101040e02989970d1634a437f8d8b122a014c4638873114221643de937f06ce22dc02e86b300c20b0c33380330062009c01a82b52ba65b8c6c6860d048a09046d0892f039e47b47128f2507465a54081980a9b4300d401b97e09b17265c3458d290dfe362c15694a10cce00c401b88af115621643b486bf31aa12742b084649b17265c46694a11b1622aa6c6c053006a00dc35d93a10c1a5f844974d29932e34a44a88d8d11565c826c6c9971b171da4a9e4d299a5235be4558769312d34a6b908996946322644f3d1d52e41271634e98088fd7091c3f54997932e014c01880371076271444c91d5294224bc48a92a3124a60d44908947118d2716c4b86ff0e664f444c680a6932f014c49c8699103625c44398900931b19f446f4947874e15a47bc4933949e33a44f648eb9132239690d997c91a722bc42c98fe8da7241c66f88f4866f00d401b86810be5041638983592e79014e0828337120e15d402944f1a6721d4a19bc6d3020a014c2b08813113e1f8444c91d509e20cdcb90890089e30cdc35988cd06c613c44698e292c2207946d044f191d60cda029c1050da60cdc02f8033006e0184278805311ca23341d399b10ad2625c7a5889905c6475488b832d11d749d495788fc80a71b4c08284f111d6014c19b88cd1202183ca9e88fd113254ec8ea92c111a523ae3368703066e662c46683630e6e228442c88e5006200dc46f890108ca1274c7f48e591be105c49940538cda1ccc381833700be01740298031006e1834cc588cd06c61cdc450885911be119424e98ff120219f4ac144f58d161aea278c105119a0414483898d0c1a251c08284f50da61c0c19b805d00c20b24480866509e2239447785772e42660c46f44f1820a1b4c38185c9066e1cbc02f8033006e018419688d30e260b3418f9287115a222c278912491cb0cdc69488d906aa0b3cb9099bb115e23ac42c92c9322a23924c6c709128e0184a9d92fe928f041447e810509ea0cdc34881050da600c401b92af115e4dfc42c89010cca183c98f86b9093a119446f44f5920e126633d9954820b1b4c19b8671128e0d840e7898d09ea0bd493a81050932299c95799cd30de272a24cd275039e0cdc43999b1113247549578d8d13cd041619b805f006600d401b80630e1219eccaa90a51e6235fc85983a5074613ec0828103215e16a42a3850b0a32146c82a90a71f1a0b2c24c95bf1c4d13d6369894706c226340e787030b92017c030832d09ea265c4c1cd8d1305265e01a80371ccd13d619b872f006600d401b84f4931b251c36981cf131a017403082c9132d13d6389831f0fb63c9c27a9086932f073c1b08703066e27144cb950f10c247543e949c586c228c4a768a73066e35bc53092af339a60b44e24d6faa761834a5288552436566c4e28d29849a0db4aba4a31839e0d8438183371142227c44c937f0fae4754a52950f0c1a362a4c6c05d006a01843598a30928f1b4c02e8061128e25dc4c682c912e20ad46948d6f12a134a601b89bb874e43da4c6c94732c225da4a3c6d30e060cdc9e8889923aa26344b889bb10c2251a4ddc33724ea4abc4b6498d8e064f4444c91d51142216419b868b2b6e) (q (ReplayFast.packedGroup 6 0x1860a0832c80bf00b4a6e405d849e02bc04640538952128460f40378a121b742814035801201c499b82390e4900c600480e301164cdc39240278cf2189ca96400f801201149bb400d8cfa1a74264861f0d9d002e15890b680130914029805d001200d403080a70bde017c05a8027058e082c306800b127e29cc50b89f31b420ac452a8273120d002e105860d004e00d401b800b001a17c44f0400d804e002c05389ed00a62484158820b00ba01841638035006e665a005c20b0c1a014c02e8061014e0b1c01a80371b42002c48088c711ea0ac4ccb400b841618346d0805300ba018405382c7006a00dc00583a3125d002e105860d1b4217bc005868f0e02017c01880372dc65cb424e8a0908ca12942bc8a348017082c3068da100a6017403080a7058e002402f80b50bde002c006800f006a679c527934f04e7073c0548eaa8417029c01385ef041609cc4808f2f126509ce10580270bde091413989f3120e3cbc6748a5484e72f24a9e420b80a6029c02f85ef048a24fc49c89250e021a34ae988c680c719343ad40338e020d74c704027814e014c02e8031006e01840198027058e34f2013c05f004e029c508805305622492019c05f004e029c5088053124a0ac402e80a700a60184163805f014e0174031842509ae43ea013c02700a6029c49c868d0bde091449f870109425b8c4634027841619dc11f82730822009c2f780a7048a00cc2508a730e5a21cc450886d10662982019c05d014e014c03082c300c6017c21284d7001202d42f78031006609d412e82771c0900ce33b823f00ba029c029806105861a6c208806300be109426b85ef048a00cc01a8d9f1e6e41fc6cd82e905ce4774bcb887d11421afc39b8a7284e710e405482728417029c12289010416241a21cc027014e128424f8583147509de02980330062003401a8e0d1c5638d417182771c5d09ce02e80a700a60184161869b0822018c02f842509ae002405a85ef048a00cc0188035006e3b7c7028ead1cd609cc75e84710872097417382e9103a52244834275814e0174031805f084a135c0048053016a00d40548eac84171284334805d00c6029c02f842509ae17bc0198035006e1cb4380820b0e6e1cd413a8437213a0b9c7a44275806600c401a8e0d05ce38aa139c031006e3b7c21b8e0484171284334869b0822017403180a700be109426b80270012014c05a85ef001a01844508899219e216435f86b90c1a09d42378d0f077662c4c15827304163aca13ac4a10cd2014c019800d006a018413a8277316236246e68d271aee082418382e31b6510ae32f845e80bf017c013c027014e29e41228a7f00a6250c2f7953d11422164b4e860d006a00dc2158a5b0be31c2c2f8442b804e014c4a1824514fe54f445087bd2e8a243202fc0a700be1ddc21547818cce5c7a215c05f014e014c9a7890085f70bec3f7405f8f02207c122805300ba029c03082c700be10ac51f47818d5617bc029800d00c20d8c40f87810cce54f445088a510b2200c1c4838d063a0c7c0d6892b13125c7cb4e89b50c1a23bc4a5982b04151e0640f85ef06c61c040538a3b0f02029c51d805300ba018416385ef00be00cc01a81b5035a3c4c17190148f030e246b987fb32e224ca2f7c0a712e2014c48a82b100ba01841638009016217bc4ab80a91d8517be013897d103e014c02e80a712e224541588061058e017c4af842b836a4f4a053c5ef048a21bc4bb872d00a6245401b883b0c3a2594053896d0dfa19f4364869512a2233411f82ab06ca5efc94f842b21ed17be43785ef00a624543c088cd0556441a2f7c86f00a6245401a80370c1a17bc4b28781119a0aacccb494b80be002c1b795e305a65b3c18b45ef806a00dc2f748ef86de4e1a437c245004e014c01b883b10de29fc49f8a5527121c1448398f92e8a073c1b089cb0f760dbc3eb950f133d21be01b883b004e014c02f805d00c2018c4778943267a21bc48648ef8e0200dc41d824500a6029c33188ef129624bc47a83630ad208fc39e88a130aa499c9878a08929723bc0298781048a029c33e86630d3e1c0402e806306c64c6c30686d72b4e64ba477c245014e19f49c48701006e20ec029898d124227841b198f92e8a073c4d487bb06de1f5ca87898291b3566c0e7921b1c4d21be3809a12848b014c02e8061048a2364163424580a621bc46c934f048a00c401a88dfa1d238e4130908291b3091445b486f848a21bc45b890090df091401a8053118e00cc15890e91e72420c17388cc8eef014c9a782b1118d10b637897ae884f091c70b424586d210b42138709048a017c02e8063036a1ddc2e786a5264e15d4caa98070ca266e48fe967b27b11dde2138709048a337c02f806100c615d4c4a98870a8e4fca369c705292d10b6213870919be014c030806325fe0dd49c496d8884f009c4e84245848a0e9633d8b30866f07bccde42458af6009c02992e3128629e434783370aee27ec33782450e120174018803700c21d141a9890d058608fc15690f51c663664216886f12f90e3eb3d93570df10cde66f802700be0174030806325c64cf2122c027074e27ea081c6a109821604adc4027848a009c1d28103119a5994131d31711665c82081c245004e091c19783a505620cdc66f86990cd60d5cb3195a10f6e21ec207976b304a109c24e810304c6) (ReplayFast.packedGroup 6 0x124021841d092a1964b7e81f9013e24b417286ff14810b9636f86db0df61d241a9951704d364744db409f8db606ec05181150092010c20e84950d0e5bf494388af10b2027c494826913b612a433486bf055a23b2134c6db01464a1c45587690df6045416190971459027e02480430376028c20e84950cb25bf40fc82690db64a1c4558769212e1b6c94388ab23ee027c4a0991d123a245cacd88c8813f1b6c94388af0f7a1b7c37d809f0e9264741a9951711b625348e082e50169027e4fb88bf0952027a134c6db0092010c0dd80a3250e22bc42c87bd0df6107424a86872dfa07e4230808f05860efc4a089090cd608fc15682690d76072c306860f0bda295a1dfc6db250e22ac3b49096858706ec0248043083a07e423096fd1a1a010c022985102e205f41bd81ad0f4909e67e8819d1df507ae0cc8e8283cf17e435d4115a40606ea051c1bb2406291408a8a810aca06ec13c86a10092010c32b81f9014627fc23086af008a079c7e88efb20d606740b2900c83cf29ec4a280550086011402c891105860ab4bce41158092010c0dd849304f2195c05189ff148a015c02a81150f6a06d40d699d2822b291408a859b0b2e06ec13c86a114f61abc4a2805700aa016402d81b5058e0ac4680411584f206ec3508a7b0d5e2514522805700aa01640da82c7035a0ac481040a3837609e43538a6f0d4229ec35789451186291425492031466027e2b18049008e00e402180451f8a434c8c78eef022204540f581e7077e0f0c051809e84f3010c02493dd037507e63268651092906ee0dd827903f227fa13cc1bb082e5b6c3da8a81086a09e23dac7090d06248213cc1bb143609e449744358aca291213cc1bb1436010c49c892b1df507e650d8a45093e158c49741bb84f2249447a801700b607e425281bb082e24ccb6d881d0f6a252c21a83b508b6159433e8a74886b010c21a494b84f224940fc88f5094a06ec4998417002e016c2cd92a311561da44a5867d29c5252e53a881314a11ed649c859b0f6920760a8816502c2606c33e8a7514a2271c98289028f6b012402180451ce211a47be41bb84f224940fc81bb0f6a207449cc04900860114cf78fbc903b129440e89ee8f6b06ec13c892503f212944f787b5103b12642b289f68f6b015c02a8043125606d40d68ea4886b24ac75241f980b623d400b8435076624940fc8279125e4a8c458876d0f6a13dcc8647b580ae01540228fb70336252a21ac1f9124a24bc47a8017008a016c20b96db086a13f41da84651f6e05940cd904a886b105cb6d801700b65f0c0248043008a05ac0b28f0903363c620fcc04304f224947788593254622c43b6804909ce01142958531321906ee13c89250d2e23d43978049008e005c021805b084a127c20883b3125e24e49cd8ef11dce3acc6878edf103a433c2c9843507260f948ee88af0a1606eca3694a1255e0f2c3da81f89273127c0228939120206b47bf4939893e24bc212805700aa066c4a18939086e252e0da904a92870154008809a9273015c02a81b51c3524be0218045125d249647a8279002e016c5058925143224cc4ea83b30ac6015c02a8943036a24e24a1c3a7141524fe02180451f8a3bbc0cd85a49273010c022904d1dc2066c7dc4933802e016c20b868329c5249649988ab0ed265ea47ac8f5124a256449988ab0ed221cc473493380922184a5092af141a26148e18926925f3f14777892b80ae015402481b533e5249613c88f50aca015c02a81b50092010c0d6905720be3a9248ac049008a245247ac27911ea015c02a8043008a50444928a75094a3f2477981b50336418a492c01500b2076c013491589ce14aa483c2c9275123d6a088a1884f3281447a859309ce23d402480450a5609e448a8925120e290248ac0170086011402d89dd076224ac5208569122a0e9c51b883b147a1284777819b1f8924ae00b805b0762277402b80550022010c022805928224d0c1d38915013624ac0cd8edf0866380a495ce1308663eda13cc05700aa012400b804300b2016c13c892513ba0ec4a089343074e06d4824904b08d23a7a492c7090d06483c490cd0d121b05c4c0d427991ea29044868279002e016c4ee83b1122a0e9c51b883b147a12848d449158092010c8be8ee108d245d213cd441241e23c413c8151315924362b489dd120f510490788f104f2054470f48f5920e240447a4907920e010c0228e8500923bac02b805b0c0e287c2a3850d1de9241e024804503363efc2348fc69203015c02a81b491eb012402190611d4e11a482c48ef90425794ad9942f24b60fec1fe846502ca16fa466c4b72762124cacc9550918f425c3e698be900b0a4c40241d183720742437c48f0912198240ac51b289d1dde06992388dbb0504b29952b2bed070e974848f2dcd003633e89c504ae173c98495db001a070c92895e68c3f097c6dd45f190e202dc05984db09aa021435196ea8bdf0024b46450980525872281c02901921dd2238c2332bba5c92237c3ed005e033409b877288db5accb9243c780524dec3b3878310165aec1e3842507220ec221cc32906290e8e02085370a665a3a174c6530c9e1934200924a84ef0024391939504764ff213ac00901161b348de4273835a481cb90424f87da0fd48bc4245adc22052105c4110d1a11b205ac66b2ff9029e82383852229)))) (q (q (ReplayFast.packedGroup 6 0x214615a8029005a214445787bd0f8709941b089748bbb0bac3e1881f14fa1a440178851115e22b49bf88590fae1774538886314a624f4306896a927b1c2c016872912ea0c74383887933c62722431c7032b1d1776016802f039a1a84529870329aa17744f8860d2bb1214640f92af14f91f0e50a82eb0f86218c5148851127a26263858722927b25d4529860f14e224f46238e2d14f924f6529802f1279218e1758a150d2600bc4318a71321e4e8c53e8a530e1e25d43a6893d915e4dfc8f6890490c72144175860f14a61c2c9c6443d805200bc2088669094210f23e1c2eb142a21444c788bf0f86294c3858acd271a29f44c48a288f8729ac42a8837237e1f0c514485185d62854017802d0c1a281c52987c3145246fc431885114c91f0e52f899d1c2622bca368a7d321e5d6c53887c31279384e016802f1c25297e349802f005a297c53e870f0e9a22bc709d37f14c9297e52f990f14e129ae016802f14cb1c0c2ee4a078c1a28541758627131f29c4503898f133926264c491be931f297c53e8693131e4a8a52fc693254a24f44ba82b10152160c3ae836f13925994523c7f124ce53aa503ca1505d61a4c3e1893d12c629f4960898f915e21644b5d2971209258e2c193d68f870ac43e14931b1e25bf247dc0f32f05073631381cc917700bc01585310a7a14142708a288fb300b4015835d31710d9e4b18a07059e5f2cbee42eb92d60bac53588bb06ce29946a589bf06aa384c47d42eb91760d9c5328d4b137e15d44b5835505d624c447d42eb86ce29942ba898f2bf6291c45d8d4b137e00b4017802b059e0d5417587d926fe47b447d498f91760d9c5328d4b137e15d4016802f00560d4c4b588fb059e384c535893105d61f649bf91ed2822291a498c36714ca0c7418f898f0e1212643928a5f28224a943068a47317624c2709c243059e00a4016802b2b361fc43f787bd0fae09b417886db2e293836014802f0056392c0c18f4a90bb21748f6436792d61bfc47d8675005200b4015836710e6228444f87bd0fae09b41788243047e0b344df893130de263a701c8310fae202437482f0887f00a4017843e9bd700b401786fd0bbd37661b1835916e537361198880870f031c10b83871b7536cea7382e70f5636963ca83c280130024a1a4da180124cea6cfc009252535d60048d749b370024c854d99801237626c8c00923b5363600499c89b170024b5a4d89801266d26bbc009336d35ce004944284a700241294d5180124bf2566c0091599352e004984a8833002420c44598012116269ec0092f9934a6004974e9a4f0024c534d0f80125f6a680c009315d33ce0049840868300241a04ce9801260f266fc0092ea52fee004978097930024bc54a7f801248d253cc0092ea129ce004973294cf00249b24a6180124ca252dc009266d295600495ea949f0024afc408b8012022a524c0092ba928fe004929a94770024a8c4a35801254d2274c00909d1285e00493b8942300248e64a0980124eea4fdc009231927ce004936e93db00249a8488d801222324f0c00923b1274600491c69397002494e49bb80124ad24dac009238926a60049248804b00240124071801201c24cfcb3b05562b5a4cbce4504ba424a4c6c69f259d262694a8e2c93071bcc37792ac92fb18fc32192f692ef13b427383e09037206c9b549718012101c98c496d889a59aa4b2c673251509a6020826880670b3c019495f808258824abc357324525461ae99c092971cb491f493f8cde600244ac6fd1129082e250820a92731024b4249338ba66792497c58b318520761ad881c878704a41e1492b81d658ba02ec41f00b9249606a8da492430db46a84917842a5ada2cfc58f0b3d23d601e8fd491e3163430348c3828e052439548958e5a516243cc2cf3211207638296248f6b1c04b8e47498ebe622a35dc6792e2d1a1e33595ac83e7086c0f945ed8aca50da21ac009081608e49a843c381d2041a1dfc3992d350b96b29952885870c2c8014269819a5b220f3c76923ee0b3cac6863f066106ee18d831501f65d7a08ac00902c25754bb240a380124a4c97c409f808601240dd81f90146045420e84952dfa196435086a7013e28f449d8a27176a225445688ab106247dc3b481e714ea64744e389732b36240a0f3c5650dfe4f0c4f7845b074264f204fc1bb014604540248043083a125435386870cb25bf40fc809f03ce287c4968a390e222254455876904d22904333873706a60efc4db8bfb11e109a650f8895115e4dfc38882c3146e57ec4b0835304fa09a2161c60f2b1e0e8422d931f13b9079e0dd80490086045420e81f90786116c05196fd092a1a1c17292af115e22ac3b49097115a4c8442c92670e1e005c02d83b5058628b44a08909244219ac15681e710f10b0e38682c28787010c02481bb0146045420e84950cb21a1c04f82e5255e22ac3b4909711621db438785cb078612a42b1893e8787276c4fb991d09c226ac8f58954877f05848e542e5814606ec08a80490086107424a86a7144662fc455876905ca425c53442e5814606ec0248043022a107424a86a7144662fc45788592dfa24d40fc801700b644dc4f4845b05861c341da409f8376028c0248043083a125435386592dfa07e437d86db0dbe027c51c8935250e22ac3b4909714d21d241a99517323a26fa04fc1bb0146) (q (ReplayFast.packedGroup 6 0x2ae4574806101520824763831f1549082605c80b70036019c104400b95d202a41388ab904ae002c58382c10562437c76182f7017202dc7ce80192b9901863da8ab915d202a413887c7160a226c12b97b3160e0b0431282b100c23e7476193ed016e3fcc06981972051226e3da8ab904f608b41048061003602e474381170b1a2bc2005c27104ae2c1c160800a8f8f09c42fa81ef289a3adc9f680b9016e3fac00c806501a6047c80e81971f251ed63e38b0725022b2ccb08b09254a2a4413d8aa50f6a15942c18afa8f8f4a9454882b10f8e0dbc56592a504f6226c2c78ae8934f059c3a2489b9522091ca2d87c523ee599455247c7a54a26b454847b786de1d7213dc833160a1d2c44d92e727ae1d7497d8afb160e2a4457489b905621edc565836f157202a438b81ef04f61f1c93f927b134e2bc23dbc2b1048e516c3e291f70ed24b8c84787b71611273e306932c93934a8c957972115d22c149858b069363067c57847db8ed254320cfc7110ea222b4990819f0fb62ae20cfc19f15961bac552419f8e221d44459880311621e9c4578859035a067c54889b106a617b458488b7160e503c2b087470cc61a0cc1284a915b526c6388875111621e9c4598803035a067c548876d0716483418e8b0713621c2424c8561243e1c9a0cfc2d327ee0db4515835302a20e2ca4e819e8dd71c443a888b3100622ac8fb88f9059e53441aa81e702a22c2438481ad07160c7c55c85751aee137c38386ea93870b3c1aa8330937326e49718b0893730d8c552489ba5ce54fc58345a58b4a226c39f49b1901e2c224d6c27127122c1c16099e8934f64ac58548d7934e09cc273856315b6614499f8acb02a22a9446b9720934f12a42528adb317a2ba24cec1172971263e0b4902892f747544bad4a1255e2a441038b0492d75b74960496580ca0cb24adc11711121f7ca5c49578c1e52924a7cb1334362b8a49ec3a72796535249bc68b04860ad41ab96630f76547443d97a6925f1c4c1ac82d12eb25c5444c92d492271c1c16799ba9217160466f42078d5209341b6820714562484bb88083054d241671090510862418a477c4c5057a02b40fc86d491d319a4254991291071f3444148e3859e347a46ec74d11af47e4a6848d18aba03d607a810a919719ec34f86ce918b03a4b1748bd817a58ca45dc12f07d2143429c48b581925a4243cd0bb10c1218e2e583c52455079e1ae81e6823b139c8f8858b023a24ba428ca8901522b5241fc2b505562cfa41ac5cd0e161be240cc1492d2d1f6e08b92be8fb3186c38587248f871c2430e93092bb65fac9b38723080e053c01847bf8d321874cbf930b169249d45f347bb84861a2c15a98892ed51ede36f936a8c4301fc04d41ff83fe18847b845df871a3e1c449441f8812137208dc6a72fd64aac1eb94a7040a08bc08e84e9083e4d5424d840901ae046c038411da94e4aac117820507ae1a9cbf58d510a4e63bc08e81431376368424d45bf8e0a073c4ab981910f1141e4508899114a499c90d98268a0b037426b443f9c2a395c2868e508737645c2df436784660cb2179c4d128410bc61ac874d115647dc3b4826d8e721b7c902403786ce09b417987c3006d0bae2508964806f1bfc017802b05d6527c44f8831006e2024283853109be0bc4c71856f18561edc2ef91832b96275c21f8a0085d71bfc017802b0736141c41882ea87375f944ad42f38dfe0d8c175802d0056380a178c9b10ade14f4ae595b32d32177a175c89f293d09b63e182eb05e20bcc1cd86ff0a0a00a4016867504864f44b95826c8a0b15a446e439b8ac20e6c95788ad115622cc41891f70ed2200c8e786ff02a25c6499f98e30f7600bc01585310a091eee377802f1bae00a49ca831d0dba0e2c0d281970b8e38542268fba8737158437f95b30fb20e6c6238a2f121613841218675005200b4017802b04da1eec41588311bd614143df8a58873756cc45e8a77144a363440f85830036283c9eb88ef01720f141cd89368fb34dac450889f1132229493387d72436200c3ec97c912f6160c9eb891285e7158437f8569134e56cc4d882f310b6273c40f8583135a23bc96e42f38cea235a178c2eb02c2158437f856905e2232c4a786752f4a216c4bd42f18dfe0584cf197e50e5a172c01682f111d2238c46e871509c21a4c1e297a50fb6242c4688e2d10b628ac457863d118a433ca3c42f18dfe0584014802d005e00ac33a94ed1142227c3de88310fae09b417882f30c861ba4372831d0a0a61942989395288215642c189f88f870d4c1b28359116a29cc46b47bf8a624e8a21fc673087e4a3439e47b7ab6664d451745df805e383489c45dd878a0e6a1b3c2eb0bba0d9c2bb802d166219fc46e88f329aa215497191d5255e242a21ed25928050d9e1d2857706ce27ac15a843d06a6246a21ec577005200b401782650f7620ac43193e913bd0d9e48d8029005a0d4c1b3843d29aa217c3e08265056a22f46a589c2887b15eccaa8653282264744dc436786a619dc014802d048609b43dd87b70f7e20ac90d881929aa4fa4526856d087a0d9a2eec2eb117e1774298853d14521c543e18a71120a177c52981cd159a285453e83c524da20fc97a45df805a00bc38186710bbe20d445d47c38a7a14c44828a2905d61c544288a15078a1f0c9e787ba8f870ad4014802d0f85) (ReplayFast.packedGroup 6 0xcc4384857d030248c490443318e121c9c3a094110d0660a2055c70902d2269a005c70900161d6c3268d028123381c2348e5080171c24393814d01221d04a0887450d064c8c0da817d02f2019c07081e30016460472a90a91eaa650489091a905c610dc54e400b8122504438487410e4e05340da80670e8a078c06980bb06d205e4392864f2b0a05f499180ab00160cc412e89971e610cc679c87090e8219343ac874506a61a0c327988708521c9c0d28a290b2241543b182cb04860cc490d87f9132e09741c64997a14a13f4858400b801629c44cb912509fa44624cbc99714ef087c1119082932f0c440998995132e3b940ce9000932f0fb41d3848c932b3f4427e8fba8157396c70884fd1c9d02463848727029a1c9421481b5264606040bd817f00ce015405d80e101a61d0c91888b71452193432786510ca618d42858759011a415428a8519073e55cc69e81bd038a4f341388a7711be265405580911c8a0dfc71f40ab9d8e0dfc767409180ea02443c180ab0f2644fc88e8f51125640124cace391d8643e47f980ab2c65237e46f8995132d29deaab90fa94e339bc788819d1e191dc63b8868694d7100426e4a6586be090c33a99bf0661171629e85c494bf17042de87ab829603842f741d98cea672a0ebc0431b4101361e187950f0a1eac0ec81d7009a33d252cc4012ac5294e0df81da892b196c32a8494949b034cb26848b2edd0ea61f683a90959102607186cd0812135a517c5e503b928a60a685468bbf0d542ef4a258332346a50ace891fb2066c7af4a0f839e4e8479594d4940f15b49cb4a0189c21c64a354889878a222441c926c93d7071410649df8ac661724e5cbf1022e327a4e4c10d1fca065c0cd8e94937304cc09b8f049363127c57549ad8b3a402248dc2cf12351ed625487b4933b40bc891859d224125ee2f295a492eb239442385a292370b345e2422f808e08bc03848f98f2e62041dc48f783820782479c2cf11b30d6c46c485db3a20e9c42e48d78ca2193402180490935226e38187071765094e1ad8252907b559c8d547e596aa12845a247b589422b9a3d8c2610bae028a3b1c053296630da029c0531822129460646eb9fe6402435b90128dd3618439142ed8ca61934176463d8ce24fba139c61b3085094e1678ceb2b3618343f887ef0e564dfc3eb831d1a8908262eb83f129dd067e14b88710cc1028e0cf8acb02c2028a08ac3691235028e0cf8acb11f209cc1048afb033e2b2c0058b0b11f21bfc0518353139611642b0856b0afe2b6c57886730e2251f2051c20915f6067c565811511f2028c126833d04a62a442c08ae90bd6611a051c6ff04122bec0cf8acb00162c2c47c97e533c615bc5788ae901461c4496d8697287622bc31e86732926433c56d8d0124862a4434e80a9292a2c12272c6a12be108260cf8acb00162c2c1048adb2b1226c2104c19f159623e410482739a962c22104c19f1596002c5859407113247544ba88611571067e0058b0b04122bec2728b07033e2bc413988d7161109ce0058b0b041209cc57d44e580162c2c1048afb033e2bc44e488ab0ed2658458483592a190826104800b16162a942728b091812079c1ae88ab24164abc55c8b050dd249d454846e98016528458544e58e12082433d93e6841313945848b072926002c585820915e21c4434586498dfe6632272c20915e2002c585891b06a6244c5524209960e0824457885900162c2c2728b090aee67fc56d860d0cd263fc250995915d11396583820911561da48fb949325aa52b42b097c48413002cb908b0a822b23e427282091596045416985138ade05844e883508413002c58582091612144c322c6ff06b223ac39c451380162c2c1048b0906b2158427291f502a256f457892db1156079c55244e584122c2457d851309ca2b2a289c20916122bec2b282091612002c5858115154a0d8c604873912f62262272c00b161609ce1ac819f15e2308400589c91615082608a82f500162c2c47988f704120d4c1b48acb154a0b3c139857b0dd22bc4388864504fa1d44990927f152222bc45590cf23ee5344198815102aa054c321864904925f742438ae9160a66f41e291bf043607c423a87b1033a1d8c27285128dd309cc2bf916e84e704540058b0b04120da45658aa515f61bac578835311f215d46cc84e724062ba40d688e525461fe4455838b23ee0c74a6881510e125b6c499925d0842108c0124209841217ec56d4209916e246c5838afb0952158c57d8b07001609cc585411584122c240058b0b15722a94604810515960d8c0058b0b11f2058408a933f2e6e19cc56d42098412658458342ff8dfe0412104c20900162c2c55c8713250e22b455287e100162c2c55c87132972267408694ff15e108260058b0b15721c4c94388b310062bec1048acb154a0d5418f90b884f712a4139420995f6002c5858ab90e264a1c45587690412425c584420991f2352a005c27b0b1a09ec578858f15d2160c57d800b160e12943da8ab9022e06b403084d32656607c7c440619f925184831400b84f62bc42c18afb00162a449538acb035a65845848359246d002e00582ff1609002e37487b50412018400546e98b1e09ea17fc7b5157207bc38b869504f616342c78af115d2045ccde83c5107a21ac37487e505fd1f1e0f293c6841309ec2c782710f6a))) (q (ReplayFast.packedGroup 6 0x3d8a73dcf7b1d1206640cb8e7a9ecb036c4a180349a93440c79c8d1189fa43da153c8930b5216c43598d11031a540c1534d11912616a42d785b10b120634a918f632cb23d9450a957f1a22357c0cc8d489ecb150c2d785b10d663d947b986b71ed64efa7b9cf650d663d9c7b5d6172afd3d9e9e286ea9ecb3ca46b4957e9ec706347afd5231ceb344c73a8e9703363dba449d855112536c620384dc9127488caae86b3059236c40c086b309a6488c4498f5f016e4a94a278e129ebf55747a48e132cb255fc50acf291d321baa449cdb103021acc26985752aba3d2491183531126285405b8f51a54e0daa449c6b309a65964a27957f254a52c479486eb0fca014c5c28199048e224c3f8926704ff0ac413f4a15942a1adc6898d1b1cea1c841c28ff49e931acc2e785cd3406583a79bd65902863944b3c840b2c1d36c635992232aba0b2477392f90d66134c6d887091ca23cdc0c695231e921c8477a4f499e5239d43754f37b2aa198ca08870918aa06341b49523170a014c0f588f31a26166c3da8ad89b633b9c97c8db10e421c6c728818d2a463cce50a8d13070a3e826d8cee70d66134c9118f290dd636c40c64e9983323bca6d8d52325f2066476e87571cea394497c86b30e1636c273ac199032e3a1a50aca151d3206640cb8e749d333a640ce8f729e63035401a4f2d9f325de47f74f2b8cae036c3104ea19efe3a840ce8fe09deb380c87d4e659cca3fca4e4c9fb1a7a1c94117831883d73bd44e481eb1fc93ca691e90289e4f008cb604f1f80fa026a215c65308553c66b918f0e9e2b3c3c0c28ab89e274a842af4f11807a3ef2787c64f0cb6116a785c64f0cb6118a091c0ef02453c265b984a916f13c1e783854d2ab6062a783d55b0329351601e8d449e07100c5ec4ef593923daa777c40307325ae2755ceab234d3a36b1b87a49b8b3a346e286b71f36065c7f84ee7a446556a73eda0108bd39460a19680892b584c24a4b099cfa2c2262acc55190a31542508c68841b0c4c1064e299c523942770c3fd07bd3b7e11c9766992f06fc0f04c418d16325a568d4bb06aa3104b688ad09d831ab41504a83856a0ac45414be797ee12945f34ebd931612944c24eb385621f92756c2b106aa4382755c3f107d645ca753d03f21d60e148884e9f8cce19acc7e4e0b8e024daa181c02b005e00a470542a386061be432e82a29c3708b418189ea9c0b381470d4d4580823512728ce511e0a04b478a4b858d66623c2528b849d370f749704e058196381270dce05019e031c70d4e09805600b40148e089c5f0d1437c42dd838a0c3416e4dc5a01e065c7e94d4f9b8a353c05148239c5e409a151c2a310451ad628c860a849f0f9c12742ad8d6a014c3f282ad0f6a2b84b8f8a9c9d2b194cccc4e8f8ba2426a746d007032e3f1a739c03d1ce53a26747819b1ec939f673e910b07064372584d021161240aa20dc4970926106c1ee4e79807a39e259fc0cb167d37ae6f58b3e9d0b065c7fe4e29826238a2717ce2f1f3537ae0678dea91ef23dc0f085d30df13a0e00e83dc84b7175c12d80a29cfb0e041c290e49cf3010401f8f909ce700fc01d8e729cc300f47304e71808e08ac03842a78582215c1b586ad045609341b882a69cd7034cb614e67a0523b0c0cd8f9c9ccb40a40cb8f9c9cc73b74823819b1f692ce620287972ae529c65388b389cc300ec7384e51826604c40948f749a5f34bc85b4e4bacee026a697c3f51a5d38fe7728ecf1e021ec47574a7194e206640cb8e6094e33c140ce8e648f4b1e945384e35a05243a41c090de9c670bdc1934e199c3246b41f591909c330fd41f3919e9c0b381406280cd1c69381670c80c9204137fe7028e330192030c6ff4e339c3602f47504e05818a033405f8e049c63269c59c4e2f83363b02715cef303363f22714c13702563c1a713c04301a201c259fd4f31e523af24e5c401167d0bee70a8bf118660b446198bf1193e272c19982fb285938960d881b300e1385e2cd90fa967f037459f4cff99fe137270ac9910dfa53da545c2b505622a2a4dcc12d137138461548e109c27402483181971f9138469d98e0d87060dfc8174e03a2420e148314cf5826233d259cce631e1e066c78147e58d662ce43f28b3c9bd7030475041b7836e07c26d8c6850c410fe602483f900e136860cd8f669aef4a94a274d5184ba028a6a2c03b1cf9347e07481189a373f5c0cd8f009a07097c6d84cf5826a04a47c04c09825604e478548c9856a0ac44644b3facee48b2585d06f0706454a584c37f20692c1e14c822888df1e442374b058cfa652a57dc70b24212bc6548878295d3050c2a34adb829a5a5a565c3ed2d412ae6327865b08bd2896512811e8bd317a41dc4aa5a17e085c86f4003807611a41f380029523089cc014a1785a6285a53ece9b1fb606747bb4a719ec63f740cd8e8c8f4b1e940cc81971cf1289628b830e934f269c51281971d09269e7f38a251d4d10a691c9a3703690f663849887059102aebd186f8811b10a40468e5b085e393a005d2e30015023621884332311002e38480ab0016052c2ba98870e8250443a2864d0c9e1944329817d0eb61ddc0da808d00d2019c02a967503c60cb437c8307039213a451487232ae60e74c2a83d8932f3b0c7f9819d1f3910a68c08e55086e46a2198cec308d243e2005c0ab0016) (q (ReplayFast.packedGroup 6 0x1acc97d8afb146a31142258194988b014c3ac830d015617ec35992fb15f6100c51a95510af2151c0a7953f1d4d0c36359805325f61d640558afb27ae0c3462292632aa1311662285792445311697d93d7016d2bee32b864d1bd6117c2da8afa861b1acc02992fb0eb202ac51a864d0eba0c34225995510a321440c6430d80a60c3435992fb0eb202ac51a9551161305d473a4afba4466802186c1430242008407d80f9061928d632b864d146a488c56d8e7c946b16dc2dd955093934f5c16040ab80a602ac317d3d72a890ab62da84d28157272415687210c5e014c055966925f64f5c0ba93ed1c19272605580530eb218bc3ae864d32aa2722156c0ab00a61d643268f370c5e014c055966925f64f5c51a93ed055a16d422e42ad80a64f5c97d93ed0eb219540ba96690cae1acc269815f02c2153c1568f070e3e2c2251ac62f00a61d7405589c9832a214619f836a87e30fc41f5917a8c5f21442058a290b6e02ac02987590e3605343ae96690cae193441993d70d6606cc51a862f0c6a01640af81610aae13b44e483748c5f18bcaf780151c49214602992fb01565b5cb38875d0eb2195432693d702ce05a47738543188a397c3928dff15f6577c4284dc583323bf26a2c131026e3cea055c05301561d6432b86ef0abd1d5e7aa91a909fa4602055c0530eb2195497d875d1a8a02ac7288f630fc902ae6a2818d1b8a16d402987590caa02ac3908e511d1102ae6a2818d1b8a16d42bd805303161d6432a875d0e4a3944055805310661d6432692fb27ae1acc3ab8e16815702ac714c33b06d5371602993d70d6611ac9118dc52a82533c01a4dc580a64bec35984d32aba35143ae8e290e423ca44408dc49c53351402992fb24464f5c392840b0a8e050c70bc0b71ce937fe3909403305259ec9d34d4580a63b9c2db8d1b8eb2269e32b855a8fcb269c808475781ca687405c801b2bdd0a9e2a285431ee5014e02998e9054d179ecd3903a8aa7294c2f3866089573884835843320c5014e2c1805288bb3ca468d8e670d6e38aa186c8352f1d0bee7a88fa085bb0cfc7314281829e151a0eec0bf018a381a029c6b300a6488c2c79a0080a70774153817100a61acc205854714521c84b3791bd0b1e548c70641dd80a60a9c359840b0a8e580c390966f145238a4911955d0c1a05442a8858f0a9a154cabe93db1bfe385c3ab834505ba504cc0d846508ba198c340924d07425e3cb0691bd0bea0e4418681dd032a38241a98d4505f6641453b87e51dea129425582808fcb43e41c2905a85f70bec58082b51ccd0b76153854d00a6102c5148195054e014c359840b0a8e580c2a8957d2cde1c8438d92231452385c1a2858f27b61534a9991bd06d61d0432982dd1d823bd43f282b11ccd385e2c793db1cc538369d98e0d1ccd224e5c48c6919d63042156c2ad1ccd014e153805302e6557471f8417054e014c03e8ee70d663c64a0985511e0e1c7c0b8885711262c247488e169e0f557423587252a663e5c0a7802524e2151a70bcf291c2e3a9ec3593b29c7f0a9c02992231e3d014e77382a700a6105c71f8ea70a9a0652753c175067e1184341836a80a7488c7838053054e0cfc2a8854d1d4e55742358d99071f0e3c3924ea78e120daa715ce2b20c5014e77382a70d664c9c3ad85510b1e15342a9864d0caa1ab4770995508d655749118f79058e0e7c0b08a4f15f63e5c38f8ea7011a014a7cbc7250df2053cab84f378e121d0c0ba87409c7f1d6c2a6955080a71f940298c55170a45c4307878118f1214604688df10a238fa153c583054d33ee8178f8905ee407220ac4650d065044230841507690a9e3599223054e680420385471452120cb36814f2aba0b2479942a7a4465574359955b1e6e4a94a2782c9054e1c8474442a7a446557435982a719f60b2404b8f370d5a11ac2c7933f19d2548c37784ed09de194c3408725004a3b0420582030c693e4620996fc9e6f1acc911955d058e556c1538cfb2c6e4cfc3778f3699f7488caad82a70ae633ea7becf7d220d33ee23288190319282637686f50de628221bbc37719f53e361b5818e9efb42dc2fc90f89d431adc8b84deb8c9a63d259fcb3f1bd53a4635b8b0a9cff0bdc88a4da19d4239fc0cc8da09cff3a440cb8e7e9ebf00bc016909c9c23265c35b8fd7033a3c02153ce110b620a9c2d4818f2cfa16247af81909c231accaae9223059238427bdc72501e65c92708c6b3244636c4aad8e11029259f42a3840b1d113846153858f0d66488c6d8955b2aba3c1ca918e110e363cde79b8e749c23488caad82a70b1e3c1ca9186b31b623dec38f8f291c223d9a7bdd2232ab61acc6d8955d1e6e3a227bcc4030772151c38593469eef016401a4f73806a01641634f6b9de640240ce8fc884f309e48064f63851e4ba27a8c381334d38d67088e349e93036c01a4e899e521bac0cb8e131cca1adc7eb4e039c06411a72fce391cbe1adc72a4e03a8363ffa244c48933b90f660cc8edc854f160c15381871c060524359955d2446151c1ec8f512a81380e15381491c06101c6c24e038b060a9cb3e81491032557491185471b16508c20586eb02f2060c794858f1d1243ec7a488fb0e3e380a744c893011a166c6298c5d18d6065c1e28f970d6e3f02449d1a922061adc8dc42a7912616242d885a9054e1c24caa864f1ca2) (ReplayFast.packedGroup 6 0x17342e786ed0d6614fc2a08be726b612546fa8c549bd7279c43d4db1a6e6292a6b6c41305265ffa6a1d7990319346e06a92a10525344e0c68e911e565b6a28ed9c71ff90e4e35980510a3a1c2429f91bd07262f9e0218f3087271acc028851d0a7e1c245f383930a2a146c28c857528222f8c73143938d66014428e853f0e122f9c8de83931e652f9e8de80df1eee65b25f1c7090582344c9ad9367046e0e3a28ec51d17c605d49014be3a3e214760288d550a3a146c77a8a259cea3d8c701451d814e3bf427380511aaa62941f892610cae6124799916f0286289437d80511aaa3ccc28e916f0d660b046898c41269a0aa41a991ab13762e14b30836b06da3a7c5f3885b17c526ee4dd8e53094a316a01ac5410a7e00d43789a209a270a44145860a87e3139cc3f422fa36e46ac2cd906c83a3139c20b987e81cb0a1c1488660814f1acc02884072bfa65dcab1405181ca029c0c0805102ea35346b481971a85014605381d12c1e03940c086b3080e375c01797230caa196c285851b29d2061cac084251b5637f46b48d311bc2032c6b683f1026201420e8c0e502ea1acc07280a72c06102cd0f822f0b9a19547238721030e06246dc8d8f1afe35346989a2303a1029e0728181014d26ee2548e529023383405145fd872639d2181c0d71b61029e072817506061c6c053851b0a2e15042fe480793765f022fec0452fa6349cafb40a781ca15d418187211cca029c38d8e292fa50e4e28d8f06860703940c085fd0a360c0c836405180821dcc028880710220e4a181c6b301ca344c1818d0509a50c0e359853f01ca344cab085fd0a3a146c0c3850b084a112c8ce8d1b237644141f883029a37346c6a24303844a032c02083032a861d9c3b987831016201c1c98e4f056a52621c9c3932a920f2a689c0e502ea3a222fec0e502ea1acc2fe8f290c5e3c9c68945fd81ca14fc3598e890bfa065c0cd8e971c62035c793848509ba3a142278dea8bfb1acc7b781990bfa3c9c7434d27b14a349a213c2b1084d3cde6eb83a12abe3c2c2694f33b2ca41b2793c4831c6107ce0dc81f29e0f28948b74ecd89ce483a744ce890a3635da512d5771449206e345881a83771bdc0dd4cdb87ce336a70acecd207136560648d949c1b19b470a47c38cf61f0a477c6a311dd24de3348936892b12547064d1f8252347a604c1311811074e10a81d29d7f14f4ae54ea7827e4c8a1e3c0bd078d00c620380309d4301b4cab4509818a142266dc0c919b5298632f8a609ca732342508c70937b3bec83581992019117680e8f9303363ada072d20301ca1c844de960f0e3e1504c4a97d31a36027c7508e532a461172750c4e7036a059c033855d25fe108c2108d889ca71c8438f960f1ef606340af845d016659d4708d0f31d42458a4dec53f0d663afc2a0959101ca1c7c39086b309ce480c4de84d31c62552c28d8e53071e398a68dc71f0a82654c18295f681cb1acc072816d02f2139c901925525f2483c28d8e5f09a63a223abc4e70b1a1562072c0e502e24954072817d0a36480ca9181711e651baea818e7481cb139c07286eb1dea1562375c0e52406139c7838ea70b1a146c04f8f272d16059c6cc855d0ca2195c781842308421bac38d957d1b121d5c4cb8eb3282e346a375c6eb1c221d5a793c18d1deb05841b54e518ad231c2072d20309ce3a9c2a0853f0d661c2479398951ab265549b384152822394404f953328fe193432885570a32146c1cf8ef502ce039277ad3db0106019c01281c52ae50396caa86530c9a039411782a11de93c9e273855d0ca26552788c37b22dd3c1e753981b0d063bf275fd2032abd3a9e3598ea71d7e3bf6ac4836a9deb0dec7314ebf8d664f84753d20309a507ee0fd831884c7098c1994e918a2a483a4ded203137a134a73ec0411e21397e38d88fa9ca75c8c7854e51a6ce6554327957c9c7f029c8794e3181ae6802706c65b0caa125a6e2d41306d535de8d5954d22091056a088403082a60a268dd8b71a1d32a67ea9011033a3bfa57dc0bf01963afa50aca15234a39642189186951b0e846eb829b052e112227ad287251213d250aca151c9a10bc7294a15886610dc8bf429f8c9a194c14f49c9ae5e0df24d3c2b1056a2a32411c1bd1e4e0782332d58b0d7d02ae332866b0145014e02992fb015518be2fe906c855b41ac710843720a102ae35980531392014c3ac80ab0d66208c31782ad015605ec0a4816f2cfa3a24205856f0a8d208e05598e900a6346a317c1850af2206457d42a791be58ca055c05325f6208c05582a70286014c4d381212cd235dcb1486b30c5e1d6432a957f05823ca43758a151ece1adc6e249a7815605fc411c2a700a61d64b3489a6861b540c8f3809a854f0c3415380ab00a61acc97d95231952101c31788230d664bec06e84d7089a548c706817125ae41b2706c1eb1c6213f473d4ca980a64bec0559523054e39d422e81710e423832317c45105590a9e05580d900a61acc153862f046e4f5c16342a78d66014c0a680ab01b205f4aad81650c5e4f5c3ac8543054e196473886f106320d3cc99462f81560364029816527ae4bec9f2955b0a8632a42dd862f132d385e0b88e349bff101ca064deb833e47ba622c1751c692a2e06380c921f528d60b0834e8c5f4d3454540ab81560c36029862e8157014c3ac830d0156)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30bc2b38c0e9c1b01b4c904d59acfa35561bd8e8c8413088410447a18f421d9a689c2250ef133b671a86cd0e553256c6690670b2e418a310c0dd0c41315e836859923650e4e318839297c745242cc903a947f15947834a3d98fe127c64d4a3785c6097454e49dd9bae10dc2178cec8be3035c2f849b9a33a46ec2fc90d892eb1a8c9fc86d092cf1a8424d490d921a40940638e1c921b032c0628e36849f093c75548eb880e5bba3e5c40b080e1b5a0e8c1e70ff6485201ac1d1006a356401a87cb008601140c0817506ed1f3651b83a713b91f2e0e880350aea36623a4c7211bd91cf665d83a718d906a66bf8dfd044206a410441d183a214fc01a865b0a8262341f8851b0b16586439e92f91b3205c402a809f1e16135239ec6550c9e1bb40c0857302ea666c31983770b432f9c0eb86d48683010c1bb41d1806a375c2e685cf00a20d4c0e88cc7198232ec1d3961118da3a2410841d1806a196c29f80510a6207442c683f083a308442e78bb50cb60fc42c592af11621db49ba8f37013e366201ac5a132c2168438497d309ce00d40e88051147a1cf4a3f833b147e0b048f882fd06811cf62d0803500a2074429f82c10e7a1d24664473d86a615d490195fd0f9638c22d0c03511d662341b5853f03a25624486893f12ce34142d0873d0f9a25d24b3c60712cd25d628c92af138a4a8c643496791d60dacac48d0502c2139c29f8a3f07e255f43288657333524fe6658b03175a31c44a38cbe921b009c1188e0c91d700d4028853106d6615c664958906a6341462b4443a62e5b7a21dc0430092124a053c205004900d601a8369087500d621d80a703a214fcac481611a0a3554221858d006a5b6c32886571a26397cccd40358876341422181610a360744475804301aa4ba47b1803491d7355473a44438876058427380a70a7e181c92a83f1147e194432b957d0885029e21d8369087601441a9853130ae562468280a71d7121360d688788bfb127c6d0443b8876623421d836b03a214fc16086ad27ae1d6c28a851924fa2f8a21dc43b06d612640ba81d10302150429f870917ce17f2423c2bb057a01c23dfd30b137d10ee0e8843b0e1214fc02885312fa61efc1a98575240657f44ba87cb8aea1a0c48695868f7f0b2c1548c4d035a0d4c5898967334910ee1a9805103a20aa43df85310aca10ec02885311de91efe66c8c4b094706b447292cc887754344758e4683a307442c6989307e10a7e3398567093e16920e8c29f32c20a7c21d81d11a0a0dac25185a10e7a22648ea92a3255e321c4e2861d0a3263ac1f8473d86a61efa2d0cc6f19162eac383869708221cbc1a98161160219dc2d08b5714562fdca3682cd063e22b43eb950f0da6072c0138cbc8b4302a411f94b70b421f1466185cb23b9128e1b581d11a0a10ec14f8353199632346388bad0dfe38a4339873d1142205c93384a31606251ca5b8cbf16b219e496947bfb12e53b456c45a184ae27140f283bb05061f2c23a44a398e23c0c7a8883b093a24fc65f41d1ab12168414f90c50876074428c89c509461bfc1a9958702a247d460f89bf0d2e1c3cc328ac8894730e466192af115647dc25194d117551686ac4843b199630ecac381511c3e2c0a251c1512b0d10ee273829f0a62142c21d884d1a0a06b460a84a30b42211c8ea886125464abc3a987bf1929168629885a30b4e158424e81611ea21572251c531182a06b468284e700a20d4c2d087f9108e0e341c585a30b4e033c11185610ac6127460c89f513e231647a892a309465b6c2ab88ab02a205b40b3851b23ee485ca1e89b92ad1213621d84e7053e14c433e90c5182a56240d683530b42213260ac1ad1e55213620b8531108e168c2d38561093a61a490745a1a3aa23949518c2488770a7c77e8d05035a0d4c2988c151902327458a8563093e19dc2d0884d102e674421d8f3119a13d4632886570da930562b28c149e630e8441d4f2b8aca168c3b694b49e53189c9d34e918cfa61ca43cc31f10f10a7e02883530a623a4414f83691a0a3ae462bc0a7198e31b464485692b864aa2053c1ad014e158c2d188470eda4754a5a92a31931029e62b80a718f93ae66648cd918fe326c37f93ac9c6330dc6368c8917521b8457f49759c6225d462b8b8f15be67349514e318ec6305c611856332710a7e748805106a614c4718870909ce15d490197d30e825044269864d0ca260a447b809f07e2157428d851902a205c40b3815b02be0e7c0128d89038a0de40d0860b053e2ed405c8eb9255e22ac8fb94510ec665045674eb9aee63ae24bac563035a25d2718cd051c623bd2793c1ad0b4938c61a98e31186e331c6368c892d561bfc3398569082225f4a8e4e3186a638c40d688e5108e22642d1950d1e0f158c63e4ef59dea3362718ce3118953a46ac4941300a20d4c29899772b0e05447488ef51e0e15948fa8c369e0f3bd48fa8e469deb1bfc664909518993a4666c8c4b19324a8c45591f729a22eea723cc37035a391a744c58d03a1394e8fc88289c9f19b40514e47982a30da479c67111e538c61a9950d11461db42b28c1723d2341461146e18d2e19dc121959b2a364c5c37092c29c5315a42b28c709a0b34149014e0d804e1c2c41d9439287d0e4e31396f11b21029eae1950c80a301441c99631014e196c3278dd7074266746f48dd70742) (q (ReplayFast.packedGroup 6 0x3d7c783859d213d1b0e3618c48a017120c2694fbb844e086410f9076954b3eec5524ff79d9a164a7f3d2b70b253d867f38316907b20f48054e7fa19a39fc7da4da183d639ec2178da08b2f453c8a4859722853a2e7b0819b1d153e8e8188fa3032e3fda816d5c52a5137ee9418dfb03b6008c1d8502b886228da795c67d30353bf6c2982d89ca73cac77e8e5320593a762e7841d1d39409e0288052a0470484092801f01f256ea80ad01523451ade35b9152a03313042de50158d6e46d2809d1ff21e53cd69ca852a9c47194c7114f1d9e6a436c171907a99eb0fa41f7917a98130874111821720e113a66048cf487a3009427483d09e0b1bbc2944cf599ea3c740978f04a02303a46ae500f8d6e12ca795c1391e552e161f984ad26822e1262bc71326c248ba4ddc9bb18ad2e161f9853895072a0cbf44965b11e16545c2948c912f019c4b247c38b2a134c3e1906289b34e4426c8896a00f475c9784cf98e2a33e2802c31f2a9d1f0e3e18c510952320a3e1c4a529c11a7634e87c28887110c8475001893e63ea7fec70b2f9d3fee33c99788c5b1c2c316922492cf010c0248966907f20fc56f4ff585562bd2053c54314b50206c0a808107a6029a43ac69528cd099e155823f04cd11d6265867d08c102761e290cf262a11d404e99bc90930f144508875113d18960649786881f568435f808f081e64da311c5c910910f3e35383cf0c46180a0fec1fd0c4a181213fc24704fd23e6bc888f89fe327cc3914fef8e620b3c38394f89fd713844714875a62a4c8443a99bc9fd355943954fe7aefe0c6a7f2d87b2e893f86211842119ba00921e0c4e11fad0ef61de83c09fbb264439b867501451df6270877c9fb71c0437e8ba48a231c2c2884fd9849a0afa7ebc70730893f4eb0587529f8f2f2ca1e42d9882e590a128c25105b2072224dc6552112126a7e2c6510cae1b3a7e0c6ef0e493efecf699029d0b3a148224fbda5ce4f5caac4f1d981233d478e4fbb8432088c85b4fb983ba02f47544ab99bae0e8455c4fb7949215727d8c223044a44327d0c23303b526b676c8fb1033a3fea41ec9ad1fd118ae41e906c8c5318ac31480709f3f10045ec4f9b808a05044fd81248c3f187c8084f9990e21b2c36296e88c3f441472e8f5d22a2449c49594d30c3d3dce070923894a706f45294d659aca0c5a75cceb9220112462489707092507ee37b81fa9edb03941bd447fad3e007423f4eb5807e00ec75a4e859ee63a147b64f978cce51da7c1c0e30d9a107a7bdc71d0df13de62998ba09eef67648794f75a2a20e0c8824f73832e3eca73bc199032e39da76dcedb1f66066c8224f3f9e7e673a3dacad90f6a2bfa7b7c72b0e4e1c2cad14f418cda60c279fcf4109ee13e479f4f6787720edc03796549e6f13f47ab4f3187ee0fac8c94f2b825e04ec7ba4f07805e00b480c4efd826e04ac7cf4ef5a3623f44286919a9d7343f42cc90269d571e5cc1d91e0947b1a0cc0d48d391a65c824ddc9bb1479391e16a8834904756944114e419c8e39042cb8599207d294e52982a09d1b1594c8d4bef8a662fba72fc0dd1e3d394e0968f809ca31a8c6874e4f8cea393a723ce4122be166c8204e41a2ca45842ce90429c63194c15046eb9b321baa70ecdf71be216646b446eba4021baa52cc48314b20a82699cf8320ae143483248e38e62238a676d04522ce16648b54c95856a0d841c64be38aba156420e85928dd735cc3754a1d8dfe4daa4a8c60d2ba51bae4a886eb192a53f45f18a1c992b53f46528c3919962c04388824317c61d448fc833497c72f8c81d4c579376332250ecc571876332450e8bac98af47d461b8b790e02206a5f1c151032e063cb3e8fa892a335cc4a881ad20d615940d690670a6653624a8cbe3229d220e64a99c49053315c8db46eb9ae620a467686eb159230a461d8c3911064b6a375c82919da34cc3758b030cea090c4a88bac8dd734cca7e86ea9c2b1a446e1c6752a2934cea7e8d332295355637f943a927f092c8f948299c3a33b46aa893f1c3a33b44148dc31606387c0a897191ca1370e8fa8151301a06440c795232cfa3852414c93f1c3a33b46658b01048620a46e191470d4629e4125924318de19dca8d8c8b083a5f1c33c84f711f244ea49fce1d19da24fc6aacac9185230ec61c92db11561da4a764a8d915647dc3b48a64927f33b470e8d330dd6355449f8d011ca124fe6768e1d1a661bac6aa85930aa2057c7188379151a293c69e824b106a5bb449f4a8d9ca21a8420e84b90cfa116cc0d8a8d33ad38c62c990311ab259f40b58fa32f4239040cd8c7108663b24241912c9ab344bc27c8f3c9aab2c0c1bd8b5920620aac870979b1aaa06446ac818e9aab5bdca5f99a91d911bae8fa81510322063cb3e8d551a021baa699cb011052332c58085931c620544699943d262e22cc9578cc30406095a718c5930d4210740c8818f1a021574687967d2a0631bc2768679197a0edc1d38e7a9a670544527943d262e22cc9578cc307a62712414c24319963294388837b16ae38c481886991052066469988ae9c63329461c8ccb16ae1c4472983349c3b53f4676cd731c3a46dc70e99c51c3a45b47188cec9c6f1bbc3914e318b260de425f84c513f538a66c887229c3b35cc62b8be3192a164c25c84c508fa06b4508967d20ce3e2482d850d2982) (ReplayFast.packedGroup 6 0x25640188961030a25547878dd70742196c327845f007208d20c2c2110dda00243928d9d093e37a2018c00504221bb400487251b3a0004021849512b2173c4b780490a7a4c044ae40059b320844b1886ed00121c946ce80010b9e174c2e880310a8205248278a4f000900c610886ed00121c9411c80010816685c025864f0caa16847a481f502de47441bb400984220004376814f0e4208dcb138185080e038c00480311b16375c1d085cd0b9e37d46d84185830a0004390830d09360004390962700961bb40a78211070e000432787210caa1b3c10882373429126e6b486550c9e1b3c6fe8de91bee166cb0443879e9211ba186c0010a860614186814f0422012c376978331a603c47a48190830b0c34000804b0e42589c0c2846e861b012c3278001042208dc390814f1bae0e8432d8387093657b478784070012075c11b814f2c624fec18682c889370e1c108804b179111be6eb85cd1b9237f467b87b11afd0e1e1c382110002053c9fd96310096193c11b87211bae0e8432d95ed08de117c203800903ae41d4186c2bf11820c32237c2110c9e00040a793fb2c62012c11b87210caa1144367927727ee0c321c3c2110002053c9fd804b0e420e1c0c5846f0b6a338483a446f8c9e08dc32a86cf059201540fa4387846e215cbcc80111b350c3632786ed0e86375c1d085cd1b9234c46bf8df526920b9c5d842a98caa173432785cf0dda1b546b08724846b05cc2374211809630146b441f58ba61744527818a8097012c11a81f50096000401a8dd707421bb41088f191e16367439284070502132cb8442118096000401a830d0096000432a865b0de6193c10882a90d9e16bc2ab42a9800207d4263804b031a1514376854317ce193ccaa85cf0ba200d48278d9d092a375c2e79055009e37dc4ee89d513d213f41e28d24842300040fa85450dda150c5f380350422196c2d7849b1bfd08460fa9a17063a00042a185cf009615143768be7006a0aa41a984951b320e1c0298c4109e20842263c5430a8a1bb47b244638e2a57a20fac001006a07d4025830d88d6366211ac16d25f107d637681f508c61c940c19627035107d6000804b0ba200d432d85cd0c9e08d42d78463061a133426381710dda1c9400085431f361bcc37a810103ea1f92186c4630dda1c94b1381a90b9e000401a8463046a150c32786550da216bc06e830d0a09118e3a48000846b012c32a864f0daa375c1d08f0f046a583c6cc83879bae17344f783a714a108d632a864f0daa00042a196168097061c02540358a7a00d2025c6ed009608d42318d9d0e4908d602586ed0e4a000411a8175070d08d632a85cd0c9e173cb1882350daa680a1c3c04b0002118c2e785d1070e00d48278005800a11be6eb8d691bd235fc6988d4d1b72087c237965a88c737b4025c175009506a66eb83a10b9a40d2025c001009616d420380350501012e00087212c4e375c1d0865b0c9e173c2e88387006a413c69c8189333a012c50486131bae00bc6b48de91a62353467b81311595012e69c80010e42195432786cf1bae00bc1d085cd0096583c6a781a91bae173439e43879bf20002002cd0b20ba361a000da091a8200041c38dd70742196c327816b08c600142e68e1d0f990e1e6a0816f00034be46a08001030a589c0c3865d0dea0d3c0a3864f0dda1c8c9a587431b3a00245c08dd7005e37046a38ad119ca35c46c98d8307de097401f8386800300146eb83a10b9a00047878db70f9b1f346cc40019a8205bc97c888f1bbe193c37687430001223e4478d4099c3196c2e985d10a9a293c4b3805b00aa1352602cdab070637221edc4f709fa34aa03dc5250249012e03d8d5f019e354a002da09009600141a0c1472f61012e1a0804b032a68a4002836b1af2412a1a0cc050dda1c8c9a585cd0b9e502c2658e5f0009012e0028c050b9a193c2e786ed0b5615e42bd81750e464d2c6ce823b28164e2c2688dd107b6003c69f804b009f375c2e689db074e2882025c6ed0e46174c2e699af1b3e013c6e440058dda1c9c6028005028e17342e786ed0e464d2c11d940b09a2299c0078340800b1bb43938ce11bae30142ca802f0b9a193c2e785d30dda589c69a818d0b5615ec391934b1b3a08eca05938b09a237440078d39000a34fc1bb8043346a57cc02597fb1be1355e06e809a9a6b301406e86f30dea1bb4391934b0476003c08081f506ed301637687271a8230140b785c6980b41246b58c050003350437687232c4e051c6f191d1021634d400c96050476197437a834f00020c1c7d18b81a97654145c0400185ea1bd418d8d57000a1954327837729b61b54d0f80b104e200046c74d6b9a82375c1d08f1502d64744a8183769aaf35fc10a8d8e95a3355c09c8dc0809f1734a5d8b8115a20e0c0274d3b9bae370427d8d228097375c6b5804a85470c1c1514d359a7634d282acd9f06d5342e020803b1a15378e6eb83ed07de378a825cd9f00b2015c1964d798dea367c19f8fde9413011c82e93ab14113386b1c963a800300fc6eb802f0ee61dd49a987b303e2245c0008d792d2a3382824c5c71bbf061c6a0cdd7074235026b0c235340534566ef8d149a6b35840978d349ad7087410b8d6a92631abc498503980b6015426e50359bea688c05149758f9225d27afc69f2dd21b52783d1630b3a45a2624c02f005a))) (q (ReplayFast.packedGroup 6 0x1cb438082cd06c60c7cb9a87370e7218dc31c874d115a1f5c44584f305dd17ae1ae88e503ce226445591fa84ef09dc62f459b86ae34b2190c9db1a95074662e832118ca166c63381d1170e0d8c2f58bd10d1f0c7c85c87db0ff517ae0d68b870e022b5cc3792f3167507465c38c65181e07640d681d117a20dcc1b585ea8b372e1c1908c650e020d8c2cd8c0f03b20b3c34e971b03ce1c3c4558c6124ea5c84631459b864231945c38ad710e622648ea86750e020d8c951973110b65cdc6288b3b18c224845e844278d160ad433582432cc6548443d97ab0b361afa190cb8718ba276c1908d4b181d0c861aa82cf0aea2b5c24c99a518c6486c3fc8d2c84ff5c848eb8d2c83b3303c59d8c6506b209fc0ec8c5f0cda267c4c887eb114a319c4018781071a06b462e41d998ca303c59d899f0642076418e96e5170d0c861ac860d0c4e221463141d98e161ca41908c6703b22b5a190c9db159a014c631427f981e0d6459d824713b2276c4eb8bd105a249cc3f893172436499c42c88b30ff21edc62f92b918ce2b3463182b10d1e199cbda842732b609fcb4e86bf064204dc05f96148f6f2f4459d9743181d17ae5c3938918c617ac3db8c0f0eb61aac3568c51167602a475692e91d911ede5c385eb2712318c56b82b521c20b048de93f717a24fec18f91088bd70d8456b40878bd6021c05c4781a54a2cec623858325c6318c3db8c65181e1e045c3469d97a21c4c56b869d18ca2f2ca2e469d86ae633c3fa869118c61a746304d2d835a5eaa3bec5cb0e2a1df48df4d2b8e222702693c1511fa520fe7599875107e127c57582ab168d34965c589371765348ebf689be9a4322b44304d1d9c460a8268dc40b1f8a67aa24bc6a1092d00c603a80309a330df471f46e18ce6358a314c0e50da911be33c86290d9d080e275820308dd11de9c98d1902821cac80b84770f3d0d6e1ad86e0887b10f441a4d19a58e0fec15293352725193e45587690c9d3456306998a810f021c3304d0b86aa244a67fc0e31f791eee7ec87ba99ef33bc799429ba4c60a6c0cf4cf1b1223cca677c0d727b500060008f5e8f3f00043cf46c380021b0a672c0011fcd3386000902c988300047bd430f80020c3a61ec0011ed930160008f9897cf0004cae493f800224fa568c00123e518860008620959700046b640e58002039255cc0012d01122600084888aa700042a9438f80020e3a51ec0012489067e000819e91f7000447d42e580020b9236ec0010db9070e00081c2900b0004402444980021122437c00110dd28de00094149413000461e45f1800217c2500c0012a5511b6000846c93df0004c8c49dd80025ba24b7c0011b1125a600097d292c300047504949800257da49ec00125a50226000808892730004c2c48eb80025f1a46cc0012485230600096ec80ff000403f488f8002599a149c001052520960009672900f0004a9947cd800259ea3ddc0012bcd1ec600095768e930004abd4743800254e239ec0012afd1be600095848deb0004ab546f3800255f2376c00129511ba600091ee81e70004079451f8002147a330c0010cc119c600086f88cbb2b7c9608ab08cb719d43398ae28cab280493c91be8c9f1bfcc6a46138ca6196436745d3824e049400c80650165174620e97c08b9f000471745cd913a4af4a5b45b5a5d216860008d1a8a3b147482245718de21c9a1ffc3ff24b500c61f680308a7f0fd4807450586aa4012221c6990885131e7df849289373edc96c44958dee349a237c43b100d11060478fb887b70d648fa41a9825a06a20c2c53f03090f1e1ab87ba874715c451e43878b5e23aa1bbc6ef1ddd07f635481fc861b11047cf42a980760f1a151c22d054509de33888d881870f9c1d140038186000a11ac02b15950826016820884231bbc13b41a9843238ca0c2cf050dd1013e381893c809704fcac8403188620324b4a88250965002607796ce800b038c2038a5a8003196c0048dd70742012c327803100aa016c00280010b76013c67f96452f0a259a027c0010062059497c404b846a00c46eb83a11e1e00240218005092a012400085b11be6379c68a842f13a900c60008005001205ec2b0865d0dea173432786ed030a1d0c0b4834f0a5e00c469088671a3a25a44a48979119e0b4437e835f19dd00c60c2800102fe0844002c23500021bb4391800928e6012402280050b6624e40254005800216540d480090092010c0188177000900c60d48dd707423c3c0048045009251cc02780311bb906a60d482358012240400041a980020024a398049008a16b42bc804b9a7e013a004c04b0002564c6cc80091aea0004025814d0b6e4c8c000817b02fe08442e9864f0b9a07840d486ed0e862e02108c7212c4e11ba0facb91074e2ec20d4cab91bae0e846c98d231ae233946de8a371b5d012e0258dd71bee13dc6f8404b8dda00243278743000205ec6ba8b811a7500260008009029a00d402585bb26e1012e376804b0e4a012c00086550c9e589c367817d035208dccb6404b801200046eb8721086a0aa40c2817902fa012c27e8d30830b0604000404b9bae0e847878da31b6a35ec6f28cf1205634b2018c3db1bad002600081791a8100166eb83a11bd2378467b808d19b63462000c0050002004cbc182112c621bb400487251b3a00040028043092a012c6eb83a11a3a) (q (ReplayFast.packedGroup 6 0x3ee28480fb21be2a941138a77220e178c39340fb836e148407d900305860c1485b821b1882441a2d5c4830b5610042f841b781f60694b3e812100da06dc87d85e109065c04b0d90730be1178628490ff2cfa03ec09081411e723b0c0cc8ff3041b069471a817503ef13e488141b7acfa03ec0908141024e142487f8131034a0fcc0db801d004607dc1888ec303323fcc8798313154a27ca0fbd0ff0b3a03340a0967d1e7200ac032806b0262069405880b308ce122c8e181f7041a38fa0fbd0f90082470c13890ff07e60bd485b8aa50eea12c43d986b303ee245c7be90832c0217942f095ee836f43cc28490ff07e6033407d81210282437cb3e8f3900560194035812705ea011409881a5062642dc552803f0eea1de43d98795036e3b0c0cc8ff313e7385c0668f3900564dec3c181a51c725afc6229102836f3ce40db801b01063fccb2d81db210506de058802504e206da07dc50921fe04c400c80f71fe6066476190f3143a03ec24190fb0b3a27cca7880ef00421ec4ca8870b2d361caa4f9d0ff08ce03bc010850b0f6265445c2870b290d03ee07b8ff303323b0c07780fb01f200640108509016601a4ca8883507691426098814313e6441487990df2cde596428d88152ca63fcc010801f003203e4077831303323ce485b8aa51d8600fc5239523016602e4b3f8e3901ae4a9487c90fb0b260f9c2d485090866440a523c02b0906122c87d90f904d21e54b2d9083106a078250ec0bb019a02cc24190fa93e743cca78851b220904c609b812b0262437c7ce8f3901de5c924edd11f1c7a3b1466d911a85f7069417d42f983de0aac11f82f893b315a495443998cf2009c38580a71e520e6478d9438939307ac19f903692b71c644ad499f8ad24fc223ac53d0fe910e621c847531d666524c6c37d131a0a8223ac4750a7a10e49c686ef28121cac11b94ff0282299c2e2c56f0b8d11d629e8439271a1bbca04872b08ea052c11b8a671f8a665223bc35102ce56aa23ac53d08721cac0a586d733fa133c26084d10b6626a43f5825713f611da21cc61d0c623afc21c921d332910e6a7f839309821714ba4813f01a63642216c85523aa62821c9c53d1229029e2bc842d303a029c265867d0b8e03640d88393333d10b6c0e80a7099619f42a2999f01320e4a1a6c0451ce9029e265867d31ce3f1436786a30af211d44e484cb1f8a15e423a98e7085a0d340be80db0cfa1b3c351865925d6029c37882bf02ca617cd1c8438869b10b4c7384cb1f8a15e423a867d0d9e1a8c975857702fa19644cf81650b620df41a68b812265275e06d95b4814f1c8c05387249393016406d82be885b639c2658fc50af211d406d867d0d9e1a8c2168059057d10b6c7384cb1f8a15e423a80db0b8e15142a18e710a7a19f422d89f314b608c4a9683b5004227242168f1a9393639c26585790b8e150c7e284750cfa116c06d89f3046254b41da802114b63f04ca486cf0d464bac2bb98052c520df4a208c3502e22e04cd549a39e9e383c7a98cdb1cd9267e39599f90b8d25ae38f87cc8d531abc35491828d6b00d49189367058208e4d01828b0d69254e75b82f71d0d248699094529117153473a48858f6249ba43ec53d00a51fee43e86bc8d6b20cc35286b48feb15bc2e042a588fa0a923f6d3811571141e1ac850726d51fae022939e8fb71ec409347b7948e423a190c93706411e06b8c85731fed1a7612392330fda4f7a324c3591439081e30c8f71037a5b1a030c2b505622a240f38ae30d5a612415a82071562074408b82b11512079c57186ad0d664f5cad3858f15b2134c56a81ad094a0182103c2b505622a240f392a515c5079e15a868b0c9207441038ac3153a0d54167865d1562349c27388e123e22b5495188ab03ce2b842ba855d08461084384896e8cbb0b3c1aa868b063e5d644b58c570ff25f42103c2b505622a244d182b505622a243598ae11d3e2a7438083632a7a22648ea865d040e216c56e4649856a1a7456a8e2d11561da428581d90c911a7615a869d15b2142c0ec8e9f15c21c4434586ff331a678c561469d8a160ad4c5f88ab0ed2076484b8ae08c932b84a9e8a9c81036054024808084ef27241a641d9b0f207640e8871104ee65845c79287115e21643248f851539192613b81d132c22e3c38892871166200c45591f7115e21643de8953153a0c86345866b06ae090c1e382b5287a1a1c1c486bf071a087c1fa81370a1109de68581d083b307440ec8b2716e61c243888277182215eca0898871826305c5618fe5250d09de38887511166200c0d6827683b3074438881d9182206b43a888b310062dcc13bc2770ac2503a13bc4991586325460b41d98af6504424c8c13182e2b0c0558b732e8e0ad4aca8bc11a4613d20e8c321170e303c16781d918ca1c240e8857b282209dc56b432183b20c8463241d983a218e463386490e66258c0ec46498c72319c0e88649188e318a324c63918ce07445c38781254e2f441428b3a8c7318e46318649181e1edc40d8701170d192631c8c6306b2192436d881a8c9318e4631868b0cce192231cc639181e0d6431c8c0f03a215bc8fa81512fba314434b8dc315ad18e631c869d18be1edcb08899118c2226410391d529422cea3dbc9db03a20d4c539469d8c720b4c1ccc83b106a4e8c1cc97ac8c732f445c382ef8e26) (ReplayFast.packedGroup 6 0x3a1c754812b009a3b3c0d48ec700ae016473a8f331cc606ac0d6816d0aa239bc015832d03523b1c0248eed008e3adc0228e8706220c043e68c410e3e3c0477b821b0a1a605a098ca95012901360988ea9009a05dc73780471d6e0114743801500b207746d985e883bb04c4754804d02ee39bc1a981a91d8e015c02a801500b2016c7d08e4b1d5e17ec173836512f10136c698e6f1c0e011474380471d6e0774757804d10cd07761308db2809b0114743801500b2175402685e88263005402c85e9008a3a1c09580491dda011c75b805700b200b410a81dd1dca0dfcc698e6f02621e544e582691de50dfe0238eb7008a3a1c70382611b6617920eec0471d6e085401680451d0e04ac0248eed06220f941bf8e0703ba098424687731b6610dc9a98e6f1df658d40b78e9686ff17940238eb7042a00b40228e8702560124776805700aa016402d81310f2a392c1348ef308a213f477d41a9808e0114743895303521e141bf83c31cdd0dfe3c58e07005206a40248eed002e0dfc75484410f1e0fac1f28f011dca549c2908eae8f1f06a402380451d6e3a1c096822901da0e0474b816d1d9d0dfe70381a9008e01144a98eb704323a1c0968057062205e40b18ecf1d2e03b477f81190f320dfc04a93230b6616c47798ef707e655b23c5c17703061e2c754478d86fe02523c5c3811d9d06a60d48785802a0164c698e6f05c617a60ed8eae835317a477980491dda01140238e871dfe143477b8eb7043204b40d487e7117209a475485b1120117a60248eed008a3a1c2868ef700b6015c2858d851dfd148602380451d0e254c29085e5b1a639ba2f0c2c70129148617183c38f36347a114c21905ee3572098c2e70785013613082e7009903ee7e29986812b05ac07d8095205208a409889970a13034c1c7c145036908a607d8095205204c40b589971f3a3fcc879877721be441479c82291c7205f4b57963721d243e414c88c5216e1e3c17b87992e165a2c87f42299e720254814813102d6265c06980fb04520604aad8521220508a679c80fb012a40a4098816b132e3e743bb90df21d223143c787950f3208a468f850b012a40a40988f9d02d63fcc882899701a603ecb4581b521fe01b4b858a4d21f108a607d8095205204c40b589971f3a43cc3bb90df220a0bd417b90b705325c9c11490fb1516420c284953682d744141c79103012a40a407d81631e7205ac761968b0a4105ae1c79103012a40a40b18f3902ca38e42f090fb02ce43a40b580fb2d7e43cc27c878321fe1e4caad85512c5e437c4b588968bc3025481481631e720e3c88195930a4313e487f416b812a05ac814438f812a263a198c0d92ab50c4e07796cc84b300d42a3420d82825a1a0fbc4830be105ae0988f9d01da03a43c28ff28263474479c802b027e03ec73583111d8643ccb6196bd2b2202ec06c888121f638e486f813302d63fcc0b4933322060c4cb5f8aa50f0604c454890ff0df2441a0b5c13f01f639ac87996c300d2564487d816b23a23ce4b5e888121be04cc76180d91c7201d405d802b01d64414b2981f72a4a09c410687832d7e22d4b4a88bd2206109487b818121d2237cb1795070bd21e448838ce11a5d08368e88f3921e603ecb5e888121be04ccb61813f2b2243ec05d8e6b062200ac3c98a9104b2596c88390e9210606046a485e52cad07de8e88f3921e603ecb5e888121be04ccb6180d91c7204fcac890fb1cd63b0c3c6878b0f264d4c12c96bf21d20604881416b88ce0cc488296cf0a4a38ea098c0bd00523804b5f40fb81f60e3c0b58f9d03ee3ce4098967c83ef07dc04a820d20510966bf1892b05ce437c6e6908282d703ec106816b0a423ce412c8a8b122d09662ca816b0bc2440c12c90ff0a423ce487d8ff3101a43e44bd81771c7201dc0498783108222ea4bdc433122d20360b585e12206096487f85bd0a423ce427b90f71fe604c4406491782ee38e2406d641033a3b0a3c2c1631e7117860b481631e72148688184f9071f43fc12cc5b1220908362d6910482d716cc8824131826247447ce4131812a40a40b18145021a265c88285853132006408540fb812a40a2068c47d285d025610681a501f639941a081a501f6399488285e1012a06b40688e39034a03ec7328e670a423e74882970121f614240418a1d007a04c4219816b2f0e019c23393da812b03ec7ce81ad01a208340d28e67220a3994b8090fb0a12020c50e90f30262084c0b5910302ea245c88390e91e7203a471c8dad1b520e3c0838795012a1094218897b21ee420c46f84050772175402640958f0a203404a84ad0966024c12c868d00f266ca4bdc4250862541c87b49178442086c48b9082871f43a479c82e721060e3c883821b122f42dc20ac307160d0e3e8748f3905ce420c390897b32a105ae07d8f39041a06948828e6521e613e487f85510e421c7c1c740d181f6069473390f31cca0344acc963702e605ac14b91031e723c7c2248d10841b069407d8e651c6a08340b88e38841b03ec88281a51cce399471a90f3067e05b479c81752e02023c10690ff1a9210541b545e18a9a440a290c02b00523ce40b58e388a130fcc1f383ed21fe43e487b81b789161464a1740fba20a06b428490ff036e142c29290f923a23ce4015852107d2010409880fb2d59148606680c5017e43ec71c961b1d85)))) (q (q (ReplayFast.packedGroup 6 0x2540e782ab214e42a449d84691262284a04fc6fd008601240fc843b14ea015c02a8045298a06d4584809e8dfb004c0088015002e1d7221dc0130022005400b86fd08761d762f099e6887710ec37e805700aa010c02281b51116027a37ec6fd14261c362c0843a8dfb0124021934d0afe29ec5138e2d11561da44b988731205162637e89408aab00c42c4855500ae01540248043008a06d43868f331cea15342c6859f00a6220c502470d9426163c21d46fd94d207bc4d045e192021bf22c4c92b0e1915562fe85890aaa004c0088015002e1d74cf38817254a17844934817a48e569a3aec5830e1b0124021934c8bfb160c3ae4555b262011c02286230e1a205c17688cb33f616244708555141a3e3c5014555808601142aa80a931ee17f2470c049008a24d44948927078a045c7d648cb902e0bb446588e1248224b4948892691c3232c40b99310086238451c9241141a02a42528ed491c3205c386804728ad232e40b82ed0e1a64c40238a6328ae24ea40bc70d32620dc44658a63127607bc02b8055008e004c0088015002e010c022881708ba679c2c481b49197015402c8371058e181a386c62313361c341b885e112311c36311899b0eb6188c17689193262264c02480430d56261405485551da63b541e28ebd33f617f2311c36f13e5181e464809485db337417689388b13162421d45fd930e07bc51145558092011c02189ca885f010c0268049008a65a47e14091a2c611a48ae4031885e181c2aa86230062286433d88cb0bfa25643068a0b11fa26bc67588e6806310bc30385550c461a7c7fd99310d66015c02a8049002e016402d8091014e10e41d283b31c9628b44fb8a69078a00c48c84091885e181c2aa86230d3e015c048867d0e1a1b52048c42f0c0e1554311869f1ff602444fb89e511c223f4384895511e626aa048c05700aa016c02c8e4b002e0ecc2aa86b3011a00c48c083a70aea295a018c043009a0124234849f012200c48bd462380922a0450d867b0bfa2714a0988fd09320e9452e8a6f13fe274c2b08a450cde1a4c48887310486127c31145558c0e10bc021804d00ae0154024801700b2016c48e8a1b269a02a437e8945036a16b435180a71ff615544ff491d8c0e2474973892b80ae015495886fc923b01244e28a0d00ae01540238043008a24744d792a72502249c4c281ef08ba3e4c0da81170872280a48ec359188e23c4502880f140524564df898103de247240bc043009a012402390d108d24352409c6a31a391c3699186fd808601249ea804d008a38ac0cd84691f85181e0218049132d17f600a801728221c342be97888aab0ecc725808c892702a4026442f8092011c02189c50aaa124c9a6919d21b246ac4958a0d0bf222bc45589b926fe1da43138a0b0bfa286440986fd0cda1764303842f014e2752303c0430092124c3038a048bfb504c98f89d48aab1d2c2aa9413014e205c3a580a70bf915560248043132e1d2c2aa891532c2205a48ac555074a27dc00b805b0ade250c1d8808c8aab01244e2892b11621db44558769122a10e402489c5125622ac3b4801700b615bc1d8883b0aaa204c8cd8a21268a292a2aac01700b60ec402489c5125622b499088af262a011c4bc860d128602340e889e913aa155427b8cf892f315a40e889e9237e275248ac74b12f21d2c4098593009227143a5801700b624541d88531107628744f291e9141517f648085fc92574abc9518a0c8bfb24ac4bc8049138a005c021804500b60ec441d8a1d013e15342a599030b2624542988c15143617f44ff4a1d948a28e47a086ff256527ce1698fde93973ac486384692191205e5408049138a29a452089cb145a24ac02489c514d24abc4578817002e016c4fb83b11076295c2c599d11431272e95788ad26420124021853319f228644cbc41d3205263e353860a92f7598c43d8f8492f3158404f4953938a29a24a6c3c514d124ae2b9809e922f012402296fe918b05440b083db0a5d181e2ca80570086011402d86070a8e280c2f685331f950d36021834c8bc31acc02a805904e20ac42f048bd8d2e370a3d8c3090f62400a45dc673324a523a35ac6b30016526c3ad887d00a6409c35a8e349173139c41a48b5832263a40ca411ba94e139cc77814302361c6c4a4484185825dcc04a480d9fea2d3a3cdc9c324e60c9a0b5c56f02d51e663839810881f160cca1855a82d7160c41998552e9662541f095a70cae1ab42ad93ed0d3e103c6258c25166a014c158934d0b8205ac0709558881f2e042c195a70cae156c0a88557081e486c3fc87ef0e62615435693ed09be20ccba5989507c21e64167879b00a6334c38397b919651e6e2e09395034a537a3ccc83317762e6c5db8b1f1742014c9a683c5056233fc87c440f86665344beb840e8f271a7c46c47918d324a3a3c7c14b06591e2e2b1940e8f0b163c9734625ab864f0a2f4c1e5037517966ec8b908a5325e41ac894c8a431f3439344419dc2554c391440fa6c64a9458f43d98fe222bca7a43c38d1619ac15a82432cc60d5c1e3887b081d0dfe218862486430d2c1bc43059e0e411a134d04707b23ffa03fc07f00b908560c7819301b206d2031c0630e810776182852883531ec4a22412b8d160c8494b40f781ee5112026c04d1d9e04ac0bc81811cde3bec77f89010b6213e477b412b808a) (q (ReplayFast.packedGroup 6 0x44423449580221252287c0112ed114360088f4889bb004471244db8022297a26bc0110a25124e008890a89030044976421180220842235c01112e110d6008843484eb004413a445d802217ba22cc01124a510ee0088d90885f00446c64427802225ba20cc0111ae50ef60088acc8767004420c4393802211621a6c0111a790be60088d2885db004468742d98022285a163c0111a010a760088ce884a7004466f4241802229fa0fcc01114f107b60088a7283d30044533411380222982052c01114b502860088a54813f0044527408b8022022a038c0111491016e0088a3a80b300444fd4057802227b202ac0111119012600889e0808b00444e84043802226d2012c011004900e6008807080633f347c4859d1f91005625285a480271a2c3324011809200e400a8031008601140088057145a004c02a85b904f215a4b8c824080af0e4c01c4011807215ec01880570d0619ec00885b303d1015e5988038809300e400a8031008601140f68015008601143f28039006216ec0248045014a46ca02ac043008a1f92009c039002a07e40184011802a00c402b80130022042c6ab818c809b1a0c1e140478932060445b40398062015cac880150699005e7ba906c802b028404f8113002a005c02689b70a5e00e42b08031093a0154024804700b2016c24c870909ba271c686868b2eea236c0b382b50cd63ae435f848110f6182c28741138142005c01c85610062015402d984f09321a0c26e409f8142005c018805500b6027c26d40a182c2013400b80390bb62732026c015002e00e42b0815100620154024804700b6028402693171166044c341825309b64abc4c78a63078623fa129c09f0141044e05080170062027c81c40a1802a054401c801707b60124520890906ae50f4213931714ea22cc9578952802f00e42b080170142044a0f4c05500b6235c34184d6814302840184113802e07a40188043008a044c77487ea8227054400a81610225090600a89170c7107a60b080150e2205440f48241139a2864c5088ab23ee50f44844241802e00540a8874b00920f6c46289af04820dec1bc91c325ba26fa120c049008a456c7d9850d22cd07a600b850b02a200543a58049008e010c46b96f5185623ac74e86f706f6474c02390cb0b120f6c48a404da9a250f44674017806216bc01c856102a205842bf858103d2504400b89b312ba23b41298a20802f00c42d7803902c216040a8857f03d21584a08801700b60ed42d9801300ae042c01c85610092010c022804d265e066c4ca8f0c83d300c42d785b3002a1d2c0248043008a044c731804d265e0dec1bc819b23863f0c0f483db33e226ba0f4c94d1431044e4d983db1459027e24c8175116d00e601c803100ae0154b588043008a00e42a695e08073044c0b491b6802b00e404f8c47002a07a4311993100b20154163860714c6266c4b9893b0e2e0c7c166869505f2240a0f4c37105d900560f48c4704820d4c02a80130022005400b804300b20b2414e92a5103e181c49d849333cd0a7602a805905920a7453a842f12110a7602a8059059264c414e8a631336271c48193590fe2499c43a896312750a7602380430cce025446482b51d82236c46a823d2e8109060f4829d0a5209041aa89cc853b160c8a8424186c614a2114c56f081d07e62d9834c83db16cc73a41e9874a00c402a805b103e504c26b409f8072015c009801700b6027c2bd941112fe042c1da8a5d10ce24440e783a51222015402c8a7b05920ad483e82411e49027e0218a81013e011473a815102c2274c70f89108227010c0228f32813f00e401885bb0b661fac5198049008a027c052d9db2339028602a805b093265542bb88d709ad027e01c80310b6616ec8d940398062015402d809f007208a42b984d480730124021859f03f264c4021804d00ae015402480470072011414e82d9143222fc53480a9014202944a092a5036a26840d6845d1f12416c0f681e9021e044c1de42d98062015402d849909b50a7602a803100b61354a098a4083f323c4c9881f91472010c0268049008a287c1148a05078a3f0c0548117125a4a944c542298092010c2cf41f98aca0a720f3c12d0451027e522803100ae004c00b805b013e079c2c581f9097227fc16c8a810aea0ec4235810b13bd0b66018809f03f212e44ff81e70b1628cc522849d2782625a14ec0430062015c02295912bc107e621d8a7a83cf027c20e8a450062015402d896709ba65dc519846b2621027e018805500b6136c26a8a1b008601343c080a9128a244456886a302c2274c02b80550ae619f45228015008601140da81ad06ae398c81d828702e21b4416c96fb33e900c60f380310aaa027c02180550092011c02c82c9012a232415a89310bc2239a0f3c0310aaa027c02a805903f20a74164843b012a079c6b79720853b027c02a8011002e016402d82c9013610ec04a82b503ce24242bd9411076602320fcc0310aaa027c02a801700b2016c2bc81f90592025446482b5053a613448441f98062155404f81f90877015402c82c9122210be15a8094853b015402c8e952f26241a0fcc0310aaa027c021804d00aa011c02c95b30e1a0b2404a88c9056a0a7447388ed085e045c0ce88d507b60db446d409f887629d402a8049008e00540218059009a027c2bd941112e60b2448181db14a2) (ReplayFast.packedGroup 6 0x17e1c386dd05ca47447a2851b2292149489f83e9008240ec09c850b027a13e48a7986708ae14e4421871d0e16454c7b3805f21250e1e17291d10a364edc89a96cd2d52619a172d1d103163e9c89a413d819a031405f91431c8a586c76740ef827a03bc10c8227043e430c8a990930bc60b921bbc3f3072a1eb48a142a587de0fdc1f48395227a454c89f915108961e5c23e82a51f0662cc26942f785ea0bdc58390c2854f443c10c8227218628bc8a941e780820c44b20913e805b04b401e821f005a072c2d8816302ee3fe472280ed068a079c3b990c326a622341534345819202f48a180eb83ee3b3a05dc40301d60ddc05d40eb81d616bc8a183f50e42454a075c14f0a8e1464390913f07d6454a05dcfa91e8a13cc1a28519227e142c0a7802d0396100c39091530e3e0884b5c802307220f2c05d83871352029481d80eb21850f2e094803d0ece404440582f5079617d42fc95f3218513ce7d483451e8a072c201914f0da2235481d8387068a146489f850b025200f418e802d0396100c6e58dc713de1c7c39082cb22a65ae411083910ece404427984ff10160f2c2fb85f92e2123568a78129007a072c2d88055012a0594900821d1c8a237c063848d119f15a42b18b008da31454201871f0e425ae41cbc3970ab90dde20181432cde146c2a386d10b5247440c7434588061b4481d83450292065cbd88ff8868b100c368903b03960e1c3b0872106ee1c7cb5c8671032e44d47fc896b068a3a3a3b0cf450396443c84595371b490e1e06680c5017e450c7228ecf089a0e1a368c5b11451074e35182930da103ae0bd8f45212606e401f8095005a05fc0b48e4511be3fe46dd80eb00ee1e0c3bf87610f520e44b8181d32d8a44f2465c1691ff1232623384692dae3b3a1cac3e907de44fc1ca913c918b04d401583f31a6d22fe11880569177101c2dd8a28916f16cc0fb4895880e54c2446c22b00ad2226094802b007a0fa46df45a1980a402cb938483089e168243ac0212c9921b616b867090d750440514325801648048138882835f0c940d7838a90d34a8c93294b690cf08dc440486584860d5ca244847851618123d9c2cf06ba374a281c7ff1a5907c60f887b30a05181e2c286072b911ebe3d78ce68ffb5d5c1bd4759975a12a45c9473f882628da399c9bf26424cb22bccb81053d131630e8d091a3902b621d84c5015a23bc4cc8d1c84df1ab43ac858f254a15e44df81fd04de1c2c30d92fe84df1ab4ad398490af226fc3ad8759254a1094399946104de1d8c269873f247206d4aad8f6f028a1f0e8d1918109f63d5239fc42500d2034c06c83b91ed61534046426f84ae187414586d10dae09bcac847338d5a569cc248579137e07f43ad8759254a1ccc12b861d138a0a2c36886d704de0fec01c8547112e1caa399c4250ec6134c399873f024e049475d801900ca40240598e988e7f07f42128e2b1c26548c14c854d011a2ce430247338ec6497a2bcc5790d5a1094c2495a7183a30a40d68733185e002ccb087c28e671ab4c2495a7185206b4a7d829e8af31ab495287150af21ccc384870b2b4e1cfa3f5c4e112b51cfe5bc8c391866246c2b484e111291cce28585f50fb6110439983c51f86569c08b8bc48e67569c60f4579884a1654399850b0d5a1d642fa92a5170215e424f83c50e7e5c341b5913e8af3109461286730ace15e239fc50b0bea21941e2860d23220f7c7708fe88e67142c2fa92a50e121f6c22099610ec6134c7e49191078a045c5e1409d8d2621b411e809c8af306b42ca873316ea2e0439f85a5113e1d8c3f0938929960dcc5e142418af20904ccf981b075e026401c4669930639d22f7c6b3056a17ba2f6c7eb166e0dec2f68b293302211c3348b2d035a4a8c45788590ffa011c3ae47fd965a1ff459946698fd62cdc2bb8b27074a2cccb9084a10cd245bc457916310b216bca6497bc908f17b459487eb166e4a8c4558769166a1bfc9e88a868bdb1fac1bd916f0fd62cdc4238b2b0e22160459681ad0ea222cc40185ed0f16503c59a8b270ac21c2424c8b33165a343454383531a59211e2c587eb1e211ff62529285150d1fae3fe8b2b108e163c2c18b29165a1fac59983bd165e06b42999427164e504c59a856517da65ea3f5c8470b062cb42c78b290ffa2cac3f587fd00a6211c2c18b2d27fe2caa3f5c00b0fd5211e9738b33108e54fc59648478ffa2cac97d8b292b4e20cc32b89bf078a4df44bb919c902f425c2b298848ffb1ff42c88b288ffb1ff4c958b2c8ffb6234599859508ce139c2c698a9164e134cc3e8563094a46942ba816f166a3d4c37f93ad09f622ea3f5ca6d16691ede27085cb0e2a22223d5c4f91e2d1d761bd90468e2f3834ac8470d84020dea11dc23b001d15f60ec8c7e81e703cc08543c38afa0f0a37ed9170b8d01c6968837100e10cde005906283df07bc19b83c510d221ac98e876f2e251bae3eb87fc8dd31a2c4bd46e7882202a434d82470e620aac33b94b70f6e1f1437391dc8dc3388c2cf99fc8ccb0ac42f74639855617ba311c7010dc1181e2c2811a8bdf0b0404a45e18cb2194c06b86e888d7050c23545db859e0d54221446f81e65c92008c01108dd001600880048b3f00443d543d180220f422c4c0111fe1126e008849a8af70044728455580226342297c0111c5114a600886ea8a27))) (q (ReplayFast.packedGroup 6 0x65c7fc85e7226a369c04a80eb1111039e05d9149005a3d1427c914f119602fc89f80bb229200b47a284f9229e619c02f8fa922a216b4444819d020e1ddc76740bf805a02ecc3391491e8a13e48a785732d3102ee06680e9207602fc2ca805f1f5200b47a28129005600f42f381971ff244d48a880e71b4e16a48a18095229e03ac078838526f6443c41384fd029e44f420180bb0e42424c8a982330a7e389c2198e4481e303a481d805f1f52065c7fc80e7228645442f383e707da44fc0db913c81d7085c111821d2186443c20a909281d30c84066c0eb2286017c7d4802d1e8a04a401580e92076179c0cb80cd1ff2454489a8da7012a0444911850b0a3244fc1f380f120220bd444b8e3481e3089411180f122a5044602f8fa9207644d42f381971ff2369c04a88770532430c10b91512c8e44fc9ed8467019a00b47a28129005606b471a84b10e421ada078c721221d03a68a889a5005a3d14088914f09fa44f42018a290a1603ac8a1805f1f5203a4094802b279244fc1f3812d1a3e35743ce80f1020d04b60759143279244fc1f3802d1e8a04448a784fd227a100c514850b00be3ea409688c902ca391409d909311aa1d8209dc3e7226a0bd4201813b0e421c7c9d2413b80be3ea40168f450252443c08382f705523b3a096c14d005a0852088c14d01d6450c02f8fa9005a3d14094802b007a05a40bf8ff91c8a067406491511d9e44d49e493230eee44fc04a910f07ce088c3b087790276424c3ce850b05ee347a078c05f1f5200b47a28129005600f402a8721012a454c06783f51a2503ae20380f11ff2017c7d4819d01d64542078d59301cf017c2f3970122a100b6078802d228603840a296b122a100b6078805f1f520c2c7fc802d01a60674767402d805a3b3c1858ff900be06747d4402d81ce0c2c7fc849d005a03c40bd91510b6205dc40c8e45227a1194046807701920fb4b4a81d126a603c42d881771c8a00a40a2805f1f5200f4088877304264c8c3bb8039012a102c7d840e781e205ec11a914907e63914064914f086612742cb830b1ff25a443c387f7095a119c02f8fa9007a00a4097878326f63fe4078805f1f52067476793e5226a3d8c14c80e7012900b6078816322a20a9c89e802d229203c409685ad09ee453a096c2c31ff100b6016853b00d20e3c078402d81e2058c7fc82a7227a00bc285805f1f5200f40bd914f02ee391421b91510b6211b41168345221e00b4b48812d21261e0c9bd88bf04460252190c5b122a10a9e07882a702f6058c8a88515072e5e3c38588fa854f0a9c8a8430b82c603c2161c0f1028a017c7d4819d2d123b3a153c0f102c63fe411a8e450052017c7d49149025e00f40ce8ecf226a0b0c18585b30b0a0a9c8a193e51ec61e0c0648299012a039c9bd430b8a1203c2161c3e307e622dc8a142a780ee16cc2d691432d26453a152c1651ff108d60bb80f0845b0fbc1f291490a3244fa078c05f1f5240ec10f805f207603c42f391351b4e02541c29725221d06469ed8190843f065c7fc40bf819a02fc8a14219827203345c240ef8e3e280444240bf818a02fc0778e451d9e12dca8141e7880e2ba2077c0cb018a02fc8748e451d9e540cb14844508a60a4a073c2172185017e8a8805f01ce443c1168ff901de16c428d92691e8a04cc9e4913f008259b48a181e702760cc472241e7a21e086410f90c3037a424a09dc23515b644f2077c05f01de079c72280c90276450a0f3c05f02fe05dc7a281c3229104ee2d9804a81df452402f80ef1c8a05dc02f817f229e13e47a240ef81ce4524077913f0a4a0ddcb3e8029221e452409d986703ce590408396991d9e1dcc21296f281df08b47fc80770052039c8879149027601041f480ef12be1de43ba87830f2a2114049842523a23d14c33965b2126541c7b381bd22a6175486185f90c2903be073910f01de041cc33422d80be59bc0b191491e8a089e0b481c389f2453a073c05f0dba1bc489a888129e20c247d396bd0b0e0c82072c6dd0de2594c185822d058601ec620801f23c5017e02f80e7054e443c81d80e50b2a070c9db91490b32453c152813900be04f4b3e818b2c3611441888385044e43a2153d03b01ca070c8a485990a9a453a0e1c1432cde49a4b2c965300320a9c887903b03160e1499f979921d1039602f80e7038644fc02f832701ca5904b3e986681cb070c89f832722920ddc81d805f027a0c44b3e80e4864f070c89f966f1ff20ff402f903b0332596443a8ece838740ec0e1966f1ff20a9c88781992cb23b3c89a8019124a0b961c28094854f017c07341c380be59f48a483e92076010402f813d01ca039ea78913481cb3d14015903b229204e4887838521d213e4c33914f020e4dec0738827084a115c2258455088e44d4722914301ca12342f784b2820f443c10f82a681cf45247a29867221e00ac81d81390ef21f9c3ca80e72116541c39540e7820e0c9c07382f5024d017e81d813d0a3614948a4913f23a23d1402f910f05ca39141c3838509f243a48a781c31ede619a153c2a72125070e212986708961154223914319b63b3c14981c2870f45241f48041207604e42ca93b70b32453c71a82270896619a113d10f1e8a00ac7c180e322a6089c3ba884530ce60cc53585d50d66185a172c05f23a2146c7a2914909f2453cc3384571edd) (q (ReplayFast.packedGroup 6 0x51c02486b3008e05ec179817908761c8c9d197250de211c40108019076e040c05e8b81007a3e9205ec34f33fa0934cfc403d807a42448a691451c8644e4765812f017a0822081c2f30166130480c848b0dae08dc08440b182b60584caf8a3c8117157471b8543026602c202bc3990dae3f1402b8c470932029c21c8161297e5ec41bd808b02060edc0848133042104262e3840d09b9040e011821f1ec21bc4904408b87c2110401186f11ec1015e21c84c10d42160408190192e96346c1ee40498212150c02b80490b76137431986d68093015c21c810901160b7436b87211c7e1c6c3f6861d0ac2170c7a88049014e60a462398f32aa6087c1008551013e24cca0242018ac2170c2a280a711a25eec100408b80ae04242b08e35014e1c8436b84d108da284202bc057021215142a185130ac2029c623808b083204cc1bd8bc923a2398a099c5430b6216ec45f8435111a015406182530c260722058c55d11a21bbc286818c81174ba4b7b97dc80af042416e85450a86144c053856100ae540c97480d52dee02c404580190b62042c0c64057821215142b080a7087204ccb3e94bf2ef60064bcc818d0b62015a099c1090ac212641b582dd02660cfc02b82018092029cc1485450ac216c473d84fd14e223ec468871b1f8903ee19f8e748117150c2a284390b86022c07d413380ae16c40b087a482130424099832b0ac20bcc21d8201065207a436b8499347604cc0848329065607a42b082f308761b5c2e2823127ee67e2118c561093209f2100c13302120ca419581e90ac20bcc21d852f0de2184c24c85c508ee0a92084c561014e1cac18585c70982102471f872b0c66158418585c703d2029c26086c70d82134409985710932311c14d823123a2042418c820106f6058473a420184020a543cf842308420092118c62110a228420c8c4f91e9904ce02480a70ac206442de9833099e134480c85c102661a8c0d8843b0a261caccfe89a90542626400c810b283906462c08133009215840c88499014e55941dc823106a610645c04231aaca0bcc3518499014e08c4319845909ba3cfc2e386c706d618840b0818c8463126471b82311e7e0dac0b0855d31d63f14b2e8055031908c60a385552f620bda0c8c72b0c6218cc26e80a7026615842e384d10e561b1c2048c470c3a15c435184990c42064426b8161053606348e88e7483230de41b5819112e908461b58bc8826708c412785610422170402480a7306610e4ae797270b060df419084f702650c867d58ed1033640f2127c72b0462130405384090d820844ad38d18842308c42678211049e1caa108c2310b66134426782110ac2136c02a98eb0aad08c62e2823106171cac318824f8c661372118c5610b8a052c11882f3087508c62e281b7b3f21b5a024c049274504cec888fae8093012405380270a8616bc5be8231036d029637f98648123024476e4049814e20ec01386270ac202941d58133049e170c024896d05ba22d2127c0270b7622fc5be41338b821cac11984dc814b5eb41d884010b79015e16e856f0a86151405384390b2a170c0be830b0a2610d406f805730be0294118817901f6084c12b80271c124f941ef98291d6a28544d189db02660c8427e8e59234a3be4127837e864339348bf917719b63b8a185c56f0b86151436b81b308750b7621c84c10b5e22ec16e966919ed0b7621c80a70a8615bc2d784d111760c2c0c6950305ba3e6c3f2430b88da0b762b785af0872029c16e88bb27310b7645d84990d961b14602862105ba06348e887e485bb59a416e836a85ef63ac2ae40fb8dae3f1407d8513092e0354cc980b104ae3a0a164cfc10abd0b0e06780c71ca90aa62b785c2854f4fb477f4131858204c2152c36b04fb2e0401642418c165ce4302423581c2564c108422dab4660cc36b422799ea46141f29196843f13b41cf421988221cc412394550d3617fa020d0851f76444a01fc041007e43420e1c6f10e4906de0ed936900460ec441d419f8b3a08620c9c3570dcd05ae3899882827b1a04120413b934e2032075d2e302d5022624780ea80ff022403f411b82365722096c23908760b22088c7151091041e52c84d281e33bf479540eb81aa1222074c55303c5039e33e845a81932e4460c827d1681030e2b886f1086a1c92045c435011616f205fc67913ba60ea05dc485033e17844474077911e58a2016c077005a40ec09e9150805b01dc02f8fa9005a3b3c05e819d054a3912016c077005a5b5c0b28e450192450c2419150805b02ec8a4802d1e8a454405f817f038502fe03b802d1c8a064c06480c70b5a450c2d090e880ef01dc76780bb2292017c7d4802d1e8a179c0ce82271ff101de8a880bf0b2a02ec8a4807707c60fcc0fb914280ef02fc05d80e9227e03ac8a193b70b2e05a40698ff9025a119c0bf8e4501e2039c05f80bb229200b47a2805f1f52041c015807702220e44061412d81a602ec8a4805f1f5200b47a298992a4600740398e4530ce03c408881078426041c0a58038822300acb8296a281e3034caaa80be81d702ec2ca802d03ee1004c3340e9817e02ec02f8fa901d240ec9db9701043d03a605f848b0b2a034cc4c965127ca021407483fb03ed03a605f80bb0b2e039c354866108aa5a62073c0bb005a619a05fc0bb229202fc89f802d1e8a017c7d480e72076) (ReplayFast.packedGroup 6 0xad416e8b83184e30c46738a0f04222154323823f137e1dec2f6848717990b762e487310f5e090c5ce8ba310c6064cbec8bb91642121c5b842a398862ecc0518ccf192232bc39882430822064c346886316ba603c66687df090e532c0c84265962631343d78bbc84171d14c6b8746810315b4900856d32aa194493584990e120a541a9820b0cde059c212987927d202045698c4d170630c467382b5039e215442f882b141e20dc3ee87c110fe190c11f94cb04ca17b45e69209054626fca38860f184e1af424e98ec8547339c415887f0cde507c8e1953b104618346b384330d7902062b684990416054414a80810f5e090ca1e82a30ee22ef2040c7310ada6554328926b0c9a126438485c902b6057c0a8829527d2226c5568af9059e534427087f10fde256c9bf879915824c7c587860d01010a8e2b6849927d235f4caa865124d619343848295074e17240ad815f02a2226c0e7943d17461fc4270937f2fb24c7cac78b710c1a2ee4040d53b01024d9c3018605283e0b0405c925b0545082e14a84250ada61e49f48c431766028c39882cf048666943f887ef0f7a433c3f087090932655466786510ca61a1c93581cb195e1e64a658ccd03225d34904809f0926087c64883bb04150a569f48295282631da14ac29528262e4a14ad8790ada0a5424c857718fe5cfc60d4295a8262b8a13ec6650bd9013649b804d03b10976a5f825bacfa0632127c70d063108c600f8019100e010a110c70723d50846a38963f12ad03f637b82d501fa0be207bd4ff087203da104c0d32dae3c4a07bc56f0afe56cc90195bd01ee593c1cd9332840309bc2f641f18fba532a0f4c3f32e09077e2b786f483bb5ea4b4c405f82da017a0e9c0a91845073625489b0836f1abc03f4191822a074c5ff4115836e2fc40c881cd17d60454c468bfc836f07345f5811517fa643c0db8c008323064460041cd839a06b40e681d317fe48dc1b280a283a70454cb08bfc839b2fc408a8bfd039a311c600411583a6045460086b30b06163c5f88be1035a12940ee8709270a134c19b41dd822a30040e9858317e216345f581ad102e2ffa0e9c1d317e20454600887d27ae1fd459181b305623ef404a41d3822a54fc600411583a6028c08a8bc7126e2f540ebc68307850456345811517e206445ff80a313ce0ad443d990130a22f5208ac11503a7074c5ff41cd874a2ffc0dbc1cd036e028c0a8924f178d074e34581b70146370c5e341cd836e2f1c0c88bf10ade1bfcbee95bd17c22fac34b87111c9e66320dbc19117e2678cbf28be117d6028c37f869731c906460c88bc7036e058437f91f117d61c442b28e4f28f906de5f08191178e16543a581610dfe18943c08bd4832306dc5ea86ff032106de2ca874b036e1e040a883da836f65dc5f587110ea222ac8fb876914ca028a0c8d3c3113223941af80a2826b00b404a83831616406c12d9050826703046814083ae02020cb4f852c80b7016c338412f81c656d2091cf4705ce426207fc43b0dad03960a080e480fb56cc2c0841d0ad61a04af288212b2e233425b84612e9601f407f83af0e920eccb65824b2c6d0426416883123aa50ca081c00f0e5502f637b81dc8117193471840778b86075c799405f82de14a202bc87727da62440348e9a808f0b8c12e8aa8807b19f422f402f83226172007c00f029606cc21d805f065207a40179275036d00be007814b036610ec02f832903d2184c36b87230de24e8c02c802f008e01240538439017a008c01e977f290601dc23b836b0ade44c201ec05f06524e8c21c80a7001e052c0d9843b005e01640f480bd0046077c01095d7003a62647e286d707c60bd4023803d009239cc2b7808b02c2015c0b28167170209c48a68f43228245148608e43212204d410d81b903e102f61f0989a80bf003c0a581b3087600f402480a727f60d9c36b80270b7216ccc1991871eb213ec8d7402f801e052c0d9843b014e10e426081cd0dae3f140db805500be640c206828d051e0edc01095d7005e559202fc00f029606cc21d84c10dae06dc3098047087202f4aeb946129e20b5c23b836b00ee017a05ec00f029606cc21d84c10dae08dc1fc803d283a003c0a581b30876130436b823707f206dc023803d009215bc24580bd1e7e059c4d6836b019708dcb8793fa817b011c0a5807786a64fec9fb8b80805f1c8c378831a801f17142b780a7007a003c36086c7005e18840c6402f8b8a13442678059001e1b0436387f50aa202c4620400f8b8a1344267803d005e08dc007856f00ee0124af040778b8a029c2b787f52e025eea017c5c509a2133c02c87f50ade00f421c80bd2e02573c02499fd31d600bc2e280a709d23d6c0659065204a41a411284fb209a08b40818679121a074c03b40cb809246c402480a7201a13ec06581971f9d032e79682250196040c8c440bd807a15bc0178109017900be02480a7005600bc01b8f4b2d322712084c5c509a2133c02c84392b9d02f62b78049237215bc02480bd044a088410d9081037a42d205ec0490ade13a40538595017a2bec081856f30b9040e3599699045a39f42ea8f3129dd02f627490651cc2409475283f701825ab46999699148500f602480a70872051c01e85c509a2133c22e81e900b21554119856f0246009c08597b1045a006408181ea807b058c053817723a2))))) (q (q (q (ReplayFast.packedGroup 6 0x486c3fc81071c420a542518f21008e406a083cb1311e6333a055c709063501fea088077159e30dc61f81ad039e41b43ae84ab055a406c0de810680bb15d403c985524061264a09857d28221c24c3c841d00ee157427784ed04221fb402e8c4d186e30b40d6878a80bb1264a0892010e1201dc05581ad0ac601fc1bd83792eae0094057805d02fa07aa055caff11e632ea03fc70900ee410c4d680d3085101e6c2a841d0aea480c03c80ab0d5e098c03b807f16065cfca088cbe80ff10742ba920300f202ac3578263059e1acc0d681fb0e1215d49018af90d5e0b3c3989879083a09cc03f88eb17ce0bb411e81f902a2154419c85050fde2b043cc8b0f04aa19c2139c53300ee19fc34180a3129e2b8c2d3882f2391098e16783550aea013405a826302a20bb434181d90ac609ea05ac35500ee244c57740ab80f20b3c1aa8575240661e403b98550156013405a827308862a3a139c355094502d61aa8913134d02ae359807705825dcc1bd835521c202acacf959b04860c743f8921b0f7a1fe4343838d0396069478e967d02da3fb2055cb03152e06b42ef4079b0f21acc13e807930f209cc05580b515a509ce03b8c3b016b163c9eb40ab86c21abc2ba9203083a140c42c937f06c261e43598709064230c417989bf04e607f40f18c43039e02d43ed8bcd06f2045c7c540798d1601e41b082b505f213c4306831d26cd01e63578575240661e42338077158e2b24c5f88af115a21643f094cb155e02ac4df80790c1e21aa03cc7090d5e15d4901841d11d222440ec83bb0d0601e41768be70ce215440fc40ab80ee54ec30682f9158e2b2413998bf014602ac46988af0e0a1274254937f2b820a8a17ccdeb1f090bcec3c8ad3056a01dc61d857512ae1a246219285320219fcafd849d05e6606c0b882ec80f315d437b9973238610742ae82d5013e0e7c1d0849902a20b2c901987900ee1cbc1a288ad115647dc03c94d1158e1e644df407980ee15d437b9973083a157424c8345115647dc457885926fe22b439781510596480cc3c836123da4fd44df869100f21e6461640798aea1bdccb9841d0aae0b54378920300ee0ad47c2807909e2183433f82f92eda0c74394955d1bf50d16957972117690cc618b831906f60a64b7e432786b247dc3b4908f0dbe1ce20ebc71b104904de25288d2818b2f5ca538bce8127050c55c407983ae0ad4335868b064e090c1e386e92cc624dc1ab95212b420e341c4887b00f2031409b92850e1200a4686809313c62bc2193d87900ee2dec619836104fd075e3458353064e075c0c89747319e2ec41b48b7a83af075c2f7986f06d50c9e1a983270df6206a193c327063a0cc219bc7111aa90cc634587250dfe2542193c6ff2b39075e1a98369014601dc13f8c33126e075c63441fbb34a3e1c2cd406380c6504c0fd99610642305c100826f0c7107ee1b081fa80c70cbc0318dc50bf50c8615a85ef012a1ab495291bd27f61ad2031c5750486002c384807709324804a08806313861fc43f790cf0fc20c84639985509a6323c441803519565154a658b5b06e60682190c49900ee0c9415a930301290c6e10888f6816b073c9bf87bd294a02d4306953b0bd90c2e384861b06164a0c28f851903823e84288430b8c3618240de928284ab0b541a6825507a6470a17cd7cf05f2164c5f386af013e0a7217cc9691d9a057c1a642f383b2306a16ec0772a8d0a8e5618ac50d064bba14ac355071509960af85511266095212ed123224a13e479d40dd80ca037412e4077a5c601da105cb8f182e31cc4798ade83f70da4016402f805e617479b918481031a8c3144077874a020403b820b0afe16cc0fd420b940e059c97241fb8ada07ec0b3920083f715dc0ec93e90ada082c0be81fb0e8219442ae965f011907ee37782a30ab901de04093e90aee15b414a80772fba56f4503818d03b2548c0fd85c530523684384882483f715b4bee8295031a548cade85771aae645c00c81211ce901de9f4856d010215dc03b857f03b207ec9f4856d010215dc1329879052a01dc2c0857f05ba12742d782f285ef14841bc42f381565c844578859299263fa16ec1d902a207ecc198e5f032a0d4c15682dd159e30fc6168c2319ce1c4421642dd859e3f4c34b8aeb06b616fc64741fb8b8a60a49008171011901de2b685c10a8a15b4c3c85c125ca07e438499550a7a2ae4328916f00ee61fc1bc832903f50a5614a8a0702da4b9214ac56d23a24fa42bb85810afe076414a97b1041623440c182a310e239d2151d79101190a560a486fc84cb61e42b699550ca249ac331864d24020d4c24c87090aee4fa40ec8265052a2dec6928bae852b4fa42b68709093248041a999550c9a198c328926b0aee0764132829516fe2ddc34582b50e2213843a684f5115a18343078732852b17249f4856d0e121264900835332aa1934331865124d615dc0ec8265048624dc5cf8703074e13846c0951b16da2e642c08493271e23e48ab82110ff909960518aa915362a8438183a70d161c44270928f07b222b49bf93212b1e17644e78aa68423577cad28fc081032cc42b6808104160d4cade97dd052a4fa4c3c889b0c9a1944331867b0aba137c27682a30b9209941088aad15a62bb457c82cf0e62256c56082dd161e121c1208a9703ca192a16ec60f0ef908462e495bd2fba) (q (ReplayFast.packedGroup 6 0x248444f410da4ce07947914109939260da05ac2d306da0c5a006c109001a2adc05a8049157902d60058abf021215a455886ff021a2ad433380b5022a1c4434595af331a0d4c0508aae822b002c55f81090ad22ac42b0800d156e2b04c9a840f0d5a66e2086c00d01ee2ada084c00d156e042407b8ab48213002c55f810d157a193c0848ac1021a62fc55e410d80160424560800d156e2afc0868131022a18dc348869715762acc26087351132475408b92db1569045e30392ab07ae16141014115801604245608115156a1c440868abf022e2ac420b8a0905e22aba08bc115156a042408b8ac08263002c37f8abe822f002c55f8711260e625a08ac00d08722ada086c10915822a1434c810d1566002c0848ac1001a2adc55f80f7156a1c4417899e3155d0436542800b157e0424560800d156e4a8c4558769064e527c557835303d904260068be5156d014e0b08228801b042408a8053001a480c08641158016014c0068abf0ace627c558410d80162acc0848053001a2afc0868a85035a1634c4f92d10af22ac2086cab3015209c40d6906b27ca3bea084c5730016158455f8ab1312e228c3b6810932ea2aca084c00b00a6003455f91f102a205845578ce31531014e0058053155e2afc56085eb1531014e0298ab509ce04244558769021a5104558410d80162afc9e18701153104260298ab515824abc55d811d25462aca029c00b00a62af45608711157e043437f8109327a0e84a3e883b1c9d014e0058ac1118e2afa006cab5001a014c55e400d801a1e14559400d956a4b9c08a8ab1001a2aec1e285730016003433e8abf115215948cd411580162afc1de81ad32de0452086c00b0aca2afa05dc5652595014e029800b157e159453690970a662acc451858f0eda46bc909857309522ac205ac6b3157a199454240ab80160a92047c1ad25e501fe27380f72b6615fc2b7925501fa5d2c29e883529fe0edc8e8802e80f3002c4674077801604c2031c5c90e32017638286d8802702ec14d400ba82615d424c987900ee002c02e801317522de45c48aa3126e2eb2009c05d001661e4009807700c62bfc6368cc9186e2194644406380ba004cc3c807900161c2403b8063187631c45818c8d2b36651c7ca4063b0f2004c03b868b00c64a1443d91d52cc64a8c60f40638d1615d4c3c801300ee2b2416783550cba02d47e98ab709ce0544b6d84230842109a02ec01330f215d403c800b00ee134c0d6806300ba0de481f91612d7a65b4875856300c1018e00598790026018c5de8b9915522dfc4328b8e80c706b4009987900f2002c03b84d300c60176009987900f2002c03b84d300ba0dec8b1406380ee0de40d0903f063e5004888405d835a004c2ba807900161c2403b84d300c640fc02e96bd2db665b40b396d70f921d1a031c01300f2002c0d6807709a6418c3848077002615d4b5e82dd00c601fc0f186352eae470c0fc83ff0b2621b41ea8bfb013e108cb6d407f80ee5af4cb682dd0e1215d4009867f2bf665340b398992db6195c5ec8a530be5018e16e80772d7a018c6fd81e280c71c242ba801300ee5d5c0fc859309ce1f349b3400b80f201dc00984d30aea61e4384920106a66554c4a87ed2822198c0058053064a531c30680630e62023c551886b15de2b6457382cf0b921c1403f982f254a1fac55b407f8d1a01fc35e824710fe2a3c3f092a529962ada047c243056a023c03f8892811f2e5c4798c8480ff1cc43468411301e1fea031cb79182230cc5648f2f0401002ea08800b0e1201dc269820b00c609bc61b85ed159e0b040d682ab2041018ecaa86632822002c03b806310d62bfc57a8aeb0b9206b410c8f7f1526045c9528abc80c7002c03b806317322ea45cf8193035a2c747bf92a5022e2db2031c70900ee23cc0318cba80f315d4c3c801300ee25943b1807900fe0b3cacd921b0e12023ca08863d00c6315465d408f80ee004c03c896530f21d8cacd931711661c2403f85751376023c273896901560d14b90830b11ee0434b6d815f037a0de41bd834d07aa470a0ded59b262e22cc3f8937f00ee134c0de908d039e4a8c64741bd80ee00d40b38e4118da5334a6a8cba821b139c38484230842109c99281a0815701dc00989650e1261e43b180791376023c4b484e70aea07e4ba5801b003e109c2ab852306f2071c32b9771058220fc878408fab364c5c45981d92e420d6ca158c8280ff1d8c1ab80798f6a073456a84a515bd017632f865708461084c51834d1fc213bc338404d86fa28dc1bc40138aea004a023c41d0d5e0bb2009d855009a61e4901804716ee2a6c5c18711093201dc5bc8b8316fe0ad4335827f00260d4c2398f08809b0134c3c9855008e01dc5518aad24062a8438887511166200c458876d115a4c840d6841d0a661e2ca2992bf2442169c54e8a99021a0eec24e8683074601742ae88a70dee0d4ca6f833080bb05c43a3404db0aa1264901804700ba013415a824306ae01dc5d18bad1a5a06b43ff88010f7a1db4bb5808f0a66169c24e83a30eb101760238bbd06ae011c9018243083a01dc5d48b9f035a128c3888a830ea21abc45591f7066a054417686830f1615f2023c57530aa1264384920330f201e403b941332aa5044900857d0c9a194c1a9805d02a2059c0b6817100fe02ac0238aff0f5e32ea023c1ad29a2) (ReplayFast.packedGroup 6 0x4c5437f82a90b8a14c467c8b0f013246a428083a1082a2b8c250899f162656a40514099822a00ec44f932115f202ec57688a1262a01bc01680bf0ade0aa42e2853119f22c3c2b48ae3082a0e84a1783bf00ce019404c813d2aa20bac3014415b342119442081712a4630d42438668877f4c8457c8aed0a6233e458784030a8a00e402481fd10810aa65768af9036606c40bc816702fa16c4017942f055215a45718c3530366074aa886811626028c1df94710c062c3a154d1a91dea466c1ac84691df502fe08a803b017601bc016856f236e15a457188212e321bbc0b382a90fea41b4677809332c902ee037802d33c60a9201dc89923aa1bfc95192af25b600ec05d807f15ca2bcc20e85810d4e109c57a841509825d2405f80a332ce23e40e883a70ad215bc8be44279132475496d807f25462b9403786672b5e1b942c0841d0ade678c2ad98c1158d105644c91d525b64a8c957803b017601fc5728af30d4e160424e95f1083a045457a80bf0146659c47c81d1074e15a4cd881cb0ade678c249855b22aa0de4bab950110ed02ee20a8aee8077229440188a30eda22643d191d5113e20c437f806f035a159460a9721294202ec1c5838d0a6e14d43a880cf04461b8c15c88090f9e00ecab4441595ce047457e4011899606cc0d8817d2aa2004201dd7050076068a1c9c8a5116647ea175c60d10210a160a8856128510456055828500de0bac0d68115153e0a7c1c980a1153904560b086ab0b1e47c48f2878519e62a84554811500190e4e14f8a9d1d1248dc55042eb83e60a14037868f00190a161c980ab00a62a3c142985515cd0a160298aa302c20bac0c9804506de00341428aff0d3e236456c84150eae2bba20ac411050a2bfc34d80a9299607bc3f18afd219e51bc4e242eb80a62a8c380806f0ac215cc56c89d905d6227c57f87e12502623400694cb15dd103e5758b0d0bba2bd21c9c6ad2b4e0e4c2c693d687272bbc1c98ad9254a0034551841700de532c3ef91f70ed254f457f82c714120544a288ac887274a94953800d15de01bcc9f8ac886cb01bc0164363899a0264287406f80de0f2c1a9841902c20e4c2a48561014207b41b1836507622a7455698972432228c9ce8a9e80df0f2c1a98161072602840f6836306ca0ec454e86ff182a18942998a9f0b1601ba206ca31212d102677b859d1de50d66cb580b285e3557415f42a1a00e5282110c4e10e220882106c3590d32083417888990db61ce2113cf0d02f63f42106c2470d321d3a0f9c161296107669538076827304e4192419f99e218ba09cc1a106260c6c0f782dc80df0d941b18aa0807f0db4a348371049a09c444b88672aca573c80194191102050410687b10e3e08ec285802100320b6c275834f042607f4119870b081201bc1da8095283a14940cf82a10d5e00fcaa5856f005d00fe113803f012a37bc59f85c5081a076409c96ad0b3a1f0a0ecd01b203a416c83793d503e5067e28580b32d4e119c437858503b21094206994f033e1f0a206d1b521ae40545da4409931a03fcb4f96a70a4d08662058c1b081a08642048c171bb2103c03f81d125b622ac3b480490e71103e10c8dd9182206b4207923703a1103e2058c1b0812305c20792a3255e1efc606440f8432376420688ab0ed2542a206c6ff0431102610c86ff0816306c20481d10e221a2c20644098816306c10c840f0ac21594608926b16e65c8445587690812382a207c2190dfe102c60d8a3131a91036c328ac28817102c2068c108817102c6238c16881b10340e88219035a103c40b8c16881f06b420681d104320ef4609866d0aca649a206d88d182e102e10c86b30816304443e858327ae1fd42f682b1012a037caac440bb0aa3034a9f858d14da0742204c4171bb10ffe38586270e510516380922881eb03d40d9922281eb051407a955b0b6e16c40b1855887ab0f54638856906fd0fe65e98569071d0fbe0b6814711a10fb638e846e87d303fc21d93fb0e550f9e393859f0e45021621580852d4d0f9637f8fdc822f045c564836506d5045e1ac81168017002c2f240c9801603220fac00b03e90f8e005900087b3002c7bc43d7801628fa1eac00b1d190f4e0058bee8797002c5c043c780163e321e1c00b1a0d0eee005962a8767002c5a443b1801661aa1d7c00b15290eae0058cbc874b002c66843a3801627d21cfc00b16a10e6e0058cc6872f002c617439580162eea1c7c00b17ed0e1e0058baa8707002c661437f8016332a1bbc00b18150dae0058c3886d3002c652435b801631ba1abc00b19150d160058b568673002c5b24335801632da198c00b189d0c9e0058cd6864b002c65943218016301a18dc00b19310c4e0058b608617002c64e43098016320217cc00b19b10bce0058b1485db002c62542dd8016334a152c00b06d50a8e0058b6e8537002c5df427f80162e8213ec00b155509ce0058c5884df002c63e426380162d0212ac00b17b508f60058b908433002c60c4215801631e2108c00b13e1082e0058ae08407002c57b420180162c020fdc00b162107660058684839b002c63a41c7801632b20dec8972aca13520d4c0c726d9064e02299ad09360d44210842305b600920c7c18f02960852098cd592261045e005985a80df2204037831329e2060418496cd004206a438583b52d7a14f40174115a12e))) (q (ReplayFast.packedGroup 6 0xe6c1f19474821f05840a88395017e0be4075831b0d2e0bb416783cb1fa503ae05f82f901b2139c8f8811b02a20b7407582ed02264aba075d87701b103760b082ec817f036406e839b01ee02fc07540dd81b203742c8831a81bb03642c684e701ba62a413740dd88ce06b42ca80d90b1a139c212849f09a641841048ef101524f5c18940d9864a036417c871101ba0bb408781511f8e07ea06cd85501b203760b0810e81b3037418982ed0636036419092a5064a043c0a882f91c5a044e45591f7287a07ea06ec2ed0636043c0a880dd073606b41e5946481bb0c9418d80dd05f2043c13893ed015215bc2c188332e960b741f092de821f043c17c811304520e6a089c10f05f2045416e839502260c6c19283c50e2a036419084e10a661c1c936883903e66114176411581b20c8408782f902660bb40d68325072a0454920858f083a0dcc2ad83130ac259943f994d682670dbca57812985fa064a08ac31b072a043c17c80d906421a9495294b106260bb4123966501521a6c3f89267219e0a0ca2a81e504de0904276933e8227043cc2a82f8821f0c94388875111560364190839507820bb4079ca2b00ed03761768697064a1c443a688ab23ee59941ca40d985ea03cc17c81d901ba0362079c325072a0396a6587e11a41037640f85832b4e20cc356813881b30c941cd81a105da514c41c91f726b207ea069d57924a2117a067c1491b1503362048ea8818f0cc419c8a2b06ed024606381630121031e8238381222a0d04048c3cb1e8e0d4c1a48091222a0e04170904702ca002403793132ec209f2048c35300120d24037823703b6045413e976101b63c7c42b97950cfa044c49e4009812a033c724825f019a0d4c7bb9047001206cc8b78595012a031c0159169029615bc2d9916d22c610cc6ca83f30f0e1fdc2598e1109ee12048ac4009812a033c72480c7005203341a98f77208e00ac8b4814b24723dcc069916306223b7409987830efe1e1c9a9935d0fee45bc06c84670122037446281e91e8e00247da40dd843a089410b909922e243342f186012aa6386c28f40d987e60c4404a80c70052549415882af202612bc46281e901ca10cc11340cf819a0d4c7bb9047005645a40bb8f4702fe13e48b640cd8f1a445204dce4f0e69025e1d282f3039e0a6a045c3a505e60dfc14d830910ba0c2a044c0890b69019e01a872a80ab398cb378268805700ac02a823301b10156015853d01e6033401585b1021e03cc0159461029a150c0d989a909ba16ec3908055019a03d42d881a500a60df40fe803700ce05f40b280972a06026c04581b70251025e029834b05b600dc1be824d04a216542128097004a0e4409484670d5e112404a918b2376037485980cf0bae0ea2094c37d04e2548c770800280cf1374109827128c216ec36b85b1034a025416191bb01ba23d47ea8d7733ee0fd4033410fb2660de2079c02b065203662a184dc819b00ac2d8916e805700ac77340678342043cab4402b829a06d401588970e3e00d405582d92b5500ae015806680eb0f3ca53854680cf033401a8ee68007436477f8fd51eba46ec4dc91ab233a086c094800280571c840a6955b00d2225c38f83011dce27bc07980550eee0c4404a8f5d23763bfc0da82250056019c07080d9110246ac72e8fd507ea01d412f81290351002e0058355043109d63c5820284bb01bc407424589c2489a098c16702c604c20d8c17d06c9069e0249125012a0e1483581b1036610ecb944123809246da08ac1230059017e0b1805e80e301c4a20410582c2064a06ed9850b5e16c483140d180de4daa05fc36f0bf902ee30c9990814729f473b8e8a8133488c178403ba0821eac8214011822a01bc37f803b2a1a2764a4f83e50e6e4dac2b086370132028c5818ae3162601f4c0e802d2a4605c40088c350eaa39d43778092814701bc01d89d9293e1bfc9b580a30176012456f40bb80de00eca4f86ff01464dac05d815102c247d40248ace817701bc01d81152a1a27641f2949f0dfe1cdc31b809901464dac05d804915e902ee051806f0076527c08a950d13b20f9437f87370c6e02648fd88ad264222bc98a92670cc618fc9b58c350dde01f420b85610dfe0454024862d15d6496c05d8661017e091458691bf247633e205fcaeb15261ac405482830c36079430440bb822a1964022829d159e2a4c1bd810501520a0c2f4800c814701bc08a803b2a1a27641f2949f0ac21bfc39b863701324dac56c8aff0c4e20ec01383ad01462304bd08e91037e275c04f82c68147164c3c0986d02a247d45644099813201fc56c88b905965624ac38d271591026658195b315c500ee08a806f1132228c90d876d007602640d6856529ae2be40518ad3017605449fa8aac817747c4ac38aed053e2b8a051d58902c22b8c8f8997515d9026601d811500de2c0c01680992fca0a9204cc06f00760454581802d121e228442c8af901762bb405f856f013212742d785b3014615a4571841709962c4c333868d0d7e1ae411282b70c1a0374068802f02da38dc2ae40d181a21134997843f034e12341fb83eb232d0376afa96d281472c0c2d985af0ade2be483580a3005e10040688ef501ba3e6c12e872b027b0e1413a8094814759f40b6827908fe3bd204cc0bf0ade045401d8af901762bb4270806f005a227c99088311142) (q (ReplayFast.packedGroup 6 0x7fe0ff8022804f009c01142eb8876008a170c9c500450b76ca28022858b0b1401142dbb292008a16cc3bd00450b1e6238022814f029c01142c3b1be008a160c93d00450af6163802285771aec01142b7af42008a158c8d900450abe460802285534a0401142a7ad06008a14fc6b30e850a763599572850749d40114271a616008a137d3a3004509a641d802284bf4e240114257a612008a122c2570045090e862802284834b9c01142338c32008a114c6270045089e30e8022844b0af4011421f8d9a008a10ec6cb0045086e3648022842f1b1c01142138d42008a104c69f004507f633e802283f719e401141f38c66008a0f4c6310045076635991bc83a712fc01141bb8972008a0dbc4c1004506a615d80228343132401141778daa008a0adc6cf0045053636b802282772d740e78b20827300b404a8035013104a695382c102520252099c7012ff104a601183af056a004208dc2710cc904563508d1a822701bc42d41118b760f9a083c06f2c2103f606d979481bb03f424a40bf8842087a038c0e30f75018e037949e80bb172402e40578e1e188a029c2230eea088c3e887e90f36090c12382b8806730844304023804606b40198053030241b417e82a480a70d9405f4033817e01bc01680bf004615940d6906b00de1bfc39c88a510060e2c18e88a30eda168c0b381790a624e54017933f1edd008e011807101ba014c0198063017e1bfc0b081ed06a6015c33a973729da068444c8a2b23aa520206ec023006601c406e8c2d0e2202fc37f875111561da4a5540dd804600cc06e8711017e015c546875081bb018c05f856f0022008c019807100c602fc45e8e1f2fbe320a029c0230066014c05f80a18d32370c0084053804600cc03880bf0dfe014ca5088ab0ed24f4457a405380c6008c019879111561da405f805303da0d4ca768057802202fa029c0bf0dfe008c01987110d326194567402380e2018c05f80530142037421782290b0615bc011883330aa0f844df8c23078a46642b4840b082e4f5c02b85ed03a63baa06ec0a100c601c406e842f0b06008c41993d730aa0f845af92dd168d037603180dd02a208a206ec06330aa09c4217801b0172160c419807100460f8405f8e1f081d0286031805300e230b4114858327ae05444199855169e32c46418695015202843f89267027653aa050c0bf110e2bd2019c03300e232d403180bf0dfe2ef42b781ed33c605841a98c9b0326004433a87371142227c93387e1296e532c5b1836d034101f6a9180a2806731345de82cf017e0d74031856f00e232d427086ff006631fc08881a101ba1c5466a807d01424cfc0a883332436041c3858ccf1afa374a083d33f02be2ef4338834d2f9e041a06ecc4d00c615bc0198c7f01ba01f6615807d0dde041a06ec0bf0dfe01c465a84e1189a04440d082cf00c615bc0198c7f06ba326c0898cd5302603743f786ef31960cca089cc4d059e02fc1ae856f01424cfc0a8815b06661fbc4718ccf1c8e1a0431687d906c60162050cc9b09da5cec0504111a9961c64c2287de81bb02fc37f872d0f6e48ec3be40a1989a02fc1bd8b630376091ca5180a90d361f1a019c2cf017e0d740388cb500c61bfc2b48673327e0914671803303421c540a88b6319aa5f74243409d91561da4a76801080e301fc031c0bf00c60274038806f058261d415290e680e302745aa80a100e202fc2c78c8915fe01bc2e6409d80c630dc05080bf00e21bfc04e8ca30ebe2fd4c6d8afe813b018c61b80a1017e01bc038949f11421ab439697ef17ea0dcc9208c8901ba31b47cb8411013a3304b70953b1a2a32ea06ec373017e01bc2b982a5226102860318c3700e202fc3228cc880c7018c05f86ff02c202845aa8ba903e62fd4cef80be81430dc409492d080c702fc0318c6d312e22648ea8cc902c22184a50948b17e9018e03880bf0dfe02fc2b9958901422ea4651835328be22648ea92db199207cc0314071817e1bfc2b0856918da044c0318113022202fc2b48c6d0ac230dc0388ca3313e0de2038c0bf0226345c5fa406397ea02fc396958902c251040508ca309be0d4c5d48aff00c60c7c33a93d11976407c45088990d024e9c5aa931523aa011c306861b00e20372089c0bf0ad231b42b086ff0236328c0898cc10e2a0454664869130ca2bfa08ac113198202fc2b48c6d0ac2046c65181f3254a30dc5aa806f0229044e2b080bf0ad231b4088811b1946044c1b996e1199201bc1f2871128f5046e05f989f2b12332461b85eb1751044e5aa80bf022661546648ba92e622bfa089cb55191202a408d81131751046e3c08593054d044e05f81f3022630dcd198cba822b13842e587151fde2ea2089c6a50fb20c1cbc64111817e15a463684170ac2043c61b8aff06be627444c91d524360444a7a8cc8822302fc2b48c6d082e15840878c3715fe627444c921b1142499c37f95d12482328c64497f109c22fd4a5b943d334a2d540a882cb090e0444660410f82c2126a075c7111fd5037605f80dd1936118c64940dda37e38b466a40d9a26605d40b3803519d902fe06c80bf05f203ac2c5831b021e05441ca92a3115647dca6880dc821f0364075857f0b1602fc3c080bf05f20364075858b06361a5c2bf839b07c60f5ca3a40eb81b202fc17c80eb06361a5c273810f24aa157c2b0841700fe) (ReplayFast.packedGroup 6 0x13f479e4083903e1604cf1856f092630ac04186ef022202641278316813300ac2de4087a9b639d2029c5370a6a129c02940158cce0052000c1290001020e06e8169092901f6299820280e7089c170847d0299016e05681e9062500061638001054a01ec000c1610156097c95382a904820cbc000858f0b1a016c16c85710e564e5430682272aa6083c99f95a51ede020c03e8085107a312404c95231ec6174c05c8e05012a394c73c803100e63024076819702ae414c3d0408598060e04190834f03021572041c3b1010e021400880a3113a228498a80831b2e356c5c440a38ad20fe459e8c5303de31aa043c0f703a102161c783830caa0d5a03ec2410b1e1c5c0098098800309042c7858d041200043ad82a9254a53c41808085010e3d8cb93814d07da01f2043c0010552016c10482410eb60c0404283cb06560b642c694f105ea03d4051810b030e0fbc0c1802103d603c4bc88e7b09ee021c7c08e8103323da2043c08703360352043cea3032e3a4a042cf732a12053415283ed188215240c74001816e105c1e281fd04821634ae7858f0412047c08d9523010e000404285ab0651047ea8483ce816f09042c695cf0b1e016c09281bd112e0f8491c92a7028e02dc08f4125848216342c7805b2b9e06f444b923907c2051c03e411f81ea0bd408d824114e2026416c825f0b1e0dc40de88972aca0ee473d84fd03d615241d897950146053419d8c408237026412f83c502360cf41d880a28237047c12f40f5823603d41e2809904be0e3c03780a3067a047e15e837482370b6408d8e7b045a0ee411b806d01ea0cb208dc09905b260e407ac2410b1e0aa403e409981320aa405540999cea09042c6812500da0b640938021076a016c8e88cfc80b70824c24955d2446097c04c83c500b60b7414382be80b702641e2825f04821c6c07a833d0686016a07ac2093092488caad80990482075c38d82eb029203d412f83c506ea15cc13283c681eb0efc12f820906e203d433899b900f903d695281fd0dee4cfc10480b1048102661049849077e097c911993b01c2026495280f5029a046ccdc93db0de60ea40e283ae82370824c249223077e64ec07a80ff0292090412f80e101324a9440a83712ab601f207bcc9f1b2e0da203ec3cb054a01f40c540f58412612412f9223077e64ec07080992ab6090414380f504360bac1ca8a3d0292108c2a58d4281eb0824c24824105b20efc911955b305264ec12f80e101320dc495288152aba536c14582871dc202fc07a9565050103d60e183cb054a078c05181c9013d03861138245325a053204cc2093092488c1df80b732760b64c14955b04be3b8405f809901fe05340a1871b01c21bcc07a837507960b54152809f014503d62e78e7481c366e473a40998412612404c40d5833a3f8a041ccb9193e46fc6424059854a2842026c06f1035010e0b0837a8083164c76d4017800a03847b984bd00b200147b999e330aa0de2002d2fb008215bc25e84c30b82016400283790c5e0cfc00b40418082010c02680831e6611ec06b82f11c6e155a041d2fb0c5e067ca25836d02ea01ee1e5802c809b010c97d8413097612d402c807b089e013203dd2fb1e6618bc04194050a51010e97d80410e3e101c02184bb00b201ec203837906fa18bc19f83470d5e201cbc1829f032901ee203804309760164002844b0e42053c1b3952f04b204d2021c04106063cca020c1b71ee63ccc02092fb06f2376c1098349054e0df423d95df04a202bca258042808306dc7b9819f06da02aa01bcb9501ee2e5a009c217002500a60e58027197d000e05585ef30de17bc15a8095015603cc0ec93fb0236000c999815d006e50140b8816d02ce411c7248d451cc645bc0d5802901aa0c1ccc982fd2c8e5c0402090cd1cfe426470c81b92add00de055811b0bde0ad404a800303b24ccc0a880f327f60d94016836101220a8c14d828b051e1a2c1f982fb0c1a33ec8d0872b264614f413f4003815609340ec93fb07ea0d4414582910f120d3c079807b0e560f9401a81251cea4c8cac985b101ea150c01b841b07be000a03dc1d9025a08e403480df1cea1be4a348949023e1c2c010969b053a01eca0e43f583b21bc40e180c312920c1c73a43f3a5321d4a1f5d8cf071d034637f80d0855f05842b98781008a0aba142d1f1050a480a1f4d86f00ed0f468f8858b02be0f421f2c37d0522211a094c0ab01e71acc09440bb8d6603ca011c0bb0045048e0918022834f069c01143e387fe008a1f0c3e90045039e073802287330e6401140778d6601da1ebd0ad0045046e359811a879f1b8401140498092008a1e2c793004500f601e802287832634011400f801e008a07fc0ff0045040e0818022877f1e14011422d845a008a1dec613004502b60568022875f13140114207840e008a1d6c4390045020604080228753204c011407180e2008a08ac11500450006000802287371e7c01143958d86008a1c8cf2b004503c60788022870b339401143819c46008a1b9cffb00450dbe263802286c73f14011435f9b9e008a1aec4e500450d36c8180228693301401143419d56008a199c93f00450ca62bd8022864b2b4401143219ea2008a18dc52f00450c4e289802286231f2c01143038d660c0a183c6b31dbd0bf6359977c85f32c1401142f18d66107a176c8ef0045)))) (q (q (ReplayFast.packedGroup 6 0xf40038243009f013c2098003037607f410985730722201417c99d72f1d013e0dd821306e500f6041955d000600f4013842504d23c0c10980e8807b10940008083005614c4c148053007a058420e804f0ac20f542b180790aba1cbc1b483870dde137c38880f500ba024c1a280b5071d013e298800100a61094c1483a7009e3b9c85e404f8a620da410084e1009e073c1c340538756071c1d285631a5500f600080831dce14c401e805306d60cc4695839680a70e9c000805307960a948194053835a0dfc1b48d0b070d00f62b1836b00f21ebc1c3402b829e000c01e872100a60ef40a6802b0ade488c046c0ab01960d4416993fa8057000c3908053029a000411b836301221c7c01e814f0056039c003808d01b614342c48d8b12c25eec07e96fd2db5014e001814f00a500f6001814f007a014e20388950a8e16bc091403d8122000c015872106c6023c0b7817302ea00f48518053000d0246001814f0806151c05383993051023e0018721029a0d8c0738007011a036c78f405b80b61caa03ec08d000d01de17982ab0671018e03783d906c201f2030c67704cd014e8c58e5d086246aa024c0030452009c0fd821307ae04bc1b94033887a09a2001c0330006014c02480ab04fa0184001804900a6003401992c1115a1f84a658203015615842b79589040209ec0034061801a4b0445687e104fa532c101831f1166200c030838b06a61062030c1ad00fe0802029c04907d202aa028c3eb040100ce01980aa809b06b42b3906a806700cc024c003002100ce079800305e5005619a83c30b2a001c1ea81ad29ae212c4298831100647241c583a5063a4faa005c533073d001e003800b00020c22005c00700de0004005821902c22e4c380801501062b8c32d8c5b00662f745158b43296e571c3e24033802a001c0008ae3172604cc00740158002001c5c9800b04320584638801514562f741e4884f15c50056000800718e22e4c3808b43011e2b8a005c01503a2000400380330106002a019c01503a2000439680070066003c2b786670dfe138406885070c76227c5a18bdd17260b3c3cc9431334631ea019c0150066074200ac001000e27e44fe806f00fe31c40d683d52a1a228c452876d10060e2c18e804d18b600542d1866d0a620122026c6ff0002001c14282cf172500560d6806f2a1a2294401838d0716228c3b68899243600542d180530b4901269f58c7680670004003800b84ba31c2003c00b0092001c03780110cea00cc0d68393009a200c491891f07160e3411182b30aca018c58b8c150b4a22640d7853523aa4a8c5924033800e00440058051009a2cf2005c00b0092001c03780110cea01840198b670e0221cc089889917ae475411392db254603140e840338066001a030c007001601445e982ef1711002ec37800a80a30124007404d80de0e4c3b787c10cea1a64a5082ab047e5cc41338f23261a22ac13596bb0ed21e0c4c887a903a9012600386ff0099002e10c8007001601bc1c9931729ea22ac3b4826d0c920122005c0510e16001c10c85eb17121bfc2068565001625f415d889900de2e34348874e8017002c0034051800e08642f58b8b00de0e4c4c8931732fa2262005c00b2a19001e064835b000e095411e820b06c22132003c00700ee0324003835b035a5c84459880300a2086403080bb06da02441c64051800e03241ad97211166200c45591f7035a1a2c11e82cf06aa19047e989c3052a00b40a8863f063a08840e891f100a209cc395860d026d001e064823d05ea0d6c1d18211035a03ac10c800b0bb6190447284a304c61fe414181af0716085419192af0d221c3c30888ab116223748fb87a702a605544e1824904423f5c2718765000e1f3c3ce82b9023203040d140eb81d661bc13140eb81920d6c0d6823d04160d8415040c9874601fc0e8871101e20864064868b0e9a22bc45588b30f7a21648fb88030256082a064c07f03a203c438880ed04aa03ac10a828300160322075c399039a03c410c807f03a24abc45680eb047903d67f2942a81e3003c030808901da0954345807f09e20c74078826327ee530c1b68a2b016a05b40ac81212ef6076487640f1810609cc434820a81db03b403f81d081db03b491788ad0fc2532c11e40ed8d2e020c13940d580de0a6c1b082f281730dec376837c80ab01543f240af85a628acb258318804b0df419d8297053202bc08081c9004902de1b182c881335394701405581f60152044c35303da0f2a017d06b137a40340cb950304b63f42007c00f0ade026404180ab02c2064c08180490b6216bc4de8f630299003e007802f0ade026405b821b011201240eb95e0816f003c390856f034d003e017856f0b8e087c2b7800f034d00be0178161005e02ce0b3807a805f02642d885ad016e02cc01740b7813216b42d880b7005f00bc0f6807a805f05e401740b7813216b42d880ad080a2622059d40317b2658a056d7912cbe1572051c4f91dad026604c81ed079600b404cc0990106094c00d9899003e059c87795d71951026623a8253003615bc04180990166035c2e140999e6615bc129801f2ef61702041c58101061fd404c84b7098615bccf099e301061514bd88058813363b4041c81f083a1604cf199e10ade30ac0d9999502ce058c0b2951f0dde020c0888379092207741e591312256) (q (ReplayFast.packedGroup 6 0x12e000830a80870004179404180020a6a01bc00116b9006e00d803702d201046548037003606040bd816902fe45bc7b187770c3d0106020801b0006010c0b48ea7027e0c84028855e8087010400d916f004218ac001814300a203bc37c80b702ea012c8a8404180860102025c16107950106020800300aa0614025405580aa3834020805d0dde149c1fd84d501c6015a02ec727129202f44b4405780061bbc29380570ca2095c90e405787e2157c0b0807a80ab15cc00d404b9e0a0d7c9c9404180aa012c0018041034217c479940418096010437798a52d4a3cca020c0010036383402580430006015c3f2804102c2153c17b405781ae0c6a025c0430006012c02b806900da07a41ac94bf0e5653c428e40578036015c2b98e0c80af012c2f88043297e1474a78872b2bfe4e62021d593006d006e0108043045e20a420385f10036079c799401b8042010c1178829080e17c400d80351e66145c0778e3480ab000c02a40438036000c02180558e2e068411a98a88087000c190855b02c202ca00fc2050489006e000801f01ba07e400d9261004206b483680df1d4e542421491951aca010c654401f804207e400d801f24c20154093800122de512c6544055800249540b083cb06f20362028c6ef09ce2ae201bd383004100aec1483b7077255e4bbb852a80531c2c27388b912660c3c16b83d08043000401583870042000c014986f06d60dfc14183830c220802015c003004200a4141986f005600dc08389bf0bd62e9a01bc00100560084014986f175a30ec00881cf2b36486c3d9402b80020084014986f002200ac5d68145187500ae00886750042000c014802b30de0a0c01b896905961bfcc638113137d00de00886750006008401482830df61c2c0898cb8805700040148021005661bc5d68c3b028a0042015c06f013a000c010802905064b6cc384029800200dc028802917f22fa45b592db11561da4439801080530004028806f006e00ac5d68ca70e02532c3ef87d500520042015c05100de000c38982ef10c222ac3b48991174a07ec01582ff16f100ae0288021049a00ac4758697172d0146000803706fe0da41c780e5070d00de02a8057002201740289989006d0176000805500ae00440378bf9175a517438087ef0fae00a202bc00100aa000c008867500ae61dc1388c3b137e1bfc089405780020154008806f006e2fe45d6870100521f5cd03402980020c7c16680030da600a4a87403780aa004401b8b6b17be570c439403780aa004428582ef006e1bfc0b540558002000c010837f071e01541b59877055e0ec41c3820106ae0b3418f946d115a1f5c36983ab03f609a4385822905823c0c391405580020cbc1bc838f05a20dfc08b8201334a4c5c459946d06ae47c402e920280a3000c4978e15117a2f7c1388bf28043000402a8051004201bc02b8cc50d3201844df80110cea21a46439877066e3282030c0010142331202bc00300ae0004010805500c201c461d8011197e63e45d6407180020184001806f055e00440038bad047e0aac02b8a0f197d018600186990022015c7ed93d11142043412240578e16081a02ac00100a22d4c0108b5900222c6c439889923aa4b6c9518b4b023a2d12028c001004201bc001805116b24abc455876900aa17b41578011000e15a444e4055800201440108b591c2a2a3a028c0510d2a172c010806f00aa0184ac48011000e08fc155805728b610444a587c480c30084037805100aa0184ac38071000d015e0008c8d00ae2e5a038c0010ce6172c03786ff13b2044c44c8c3b31923232030c00106f60084037805502a24fb403880a91d920004010806f00aa05441bd93ed00e202a402e806102da00d40518e6880e3000464683db183d01860008ed9015232341068c1e80bb05d42a6913280ab0004c3b858b1a0a0dec899405180020084037800300a20abc00880070cea276437f88a102264dfc3de8bad19ce00a4030405180021a542e5802100de01446538c3b0e2a13847f78bac80a31c3c015c0a500210096114870b04de22e40158724804300041bf834500420dac0128383255e22cc40188af0f7a080411f82ab07620e1c1c493a1063a0eac09c93ea804b00041bf8699000609140f28201047e0aac3b58f230e261c443e2838f06d21ee416983b1070e22e49d083aa804300841678386804300041bf8345065e045c34c8051004208041558247211e0decbdb40218596110a00ed1e133390066109801d054e090cc148311003200ac0008021010655749118547029201540b0950303c606340c5805d00e6122c2a480af017e009202ec0190c5d008600e802b0042058402ac2a51c69008600c8e74803b020caae804f29b6084c0108001003200acaae922301c210741ae834d019e0ff41ee801d073a017410d82bf2f32070c6b290a306f2501402a405d82b6020438d80b8804300040db821d2aba10740388c3c8033050cb34977b2cfa008400f801900061cf416d807900ba249492b8245209e0dbcac988951a8501760a180032ef61cf403c80f9289e00ac18a822b00ea11ac02e8ee680f30c440a681b70a8d01d6a27802b2ef603e418a80030e7a0b6c00c967d2cd2050c6a1822b0ade107444a922300ea362c811828d0699013e00182432aba013a02ec5b1022a1372029c46500f900f6041955d0006) (ReplayFast.packedGroup 6 0x3496d894716d10016001801300420004005841d146e07ec00b88a510060934a61816130ee084c03781ad005a060404c80190716001418e805a803b06041b24013804200040058013003a000c00992030002002400386730042002c0b08419008a60340178353011e0694601817d03f61694116849d00a50076038916c8027004c00ac1610155004e001841d2406002401080010016603400981d303ee00bcb6a82788027004c901800900420004005802f0362014a009c0030012004c02381fb0159004e00180090026089400a801d03f600841dc982900da06d4441401d800610741098be70526675404f40158006004c0d4800903a600541dc40138026000c0e9800904260a9c1dc401380060024901815f00260e8401080010016084c0a681770c1a541c0fd80951cb637546a890b08027000c72f8f1f2f320d0417640098006084c0fe85730011002e00182130ac2159c00381fd00130ac412182f9056e0b14144824b33ae027c02340018002002c00d8075002600740048167030205f4ac380ad0e2e014a004c00303e6089c00d807509ce00b41e5816101421c5c00f80090047008c04240098006030c16989eb0ae200241c0968b0121007e00181f30f1e0b4c620401d80060004010800b003601d400981ad003a00b41e580a12b4a568c80d905103ea0b7c173902f07da3c8200ec2a5000600840d690470002002c00d80750026139c050833b2b4a001cad18c412036414481781f505c63c840c381830559000600180210016006c03a801309ce06b400080ab02c20284c37824d0056007400f802500ce06f401f8a250299009605583cd00f607840e19357046e04d200fd6bd0f1e4d5c033807a803b058408294bd208d00060008021035a002c00d807507661d4c45888b30eda200c00e83530796000c0b080a908320ef42b09446803b00b41c5831d00cd004e00180270e1608a445c872503823e82005c003004200040d680ab30ee02840038013208e006483383d900c621e41e9986f00160a8413a40138042000420e80ab30ee3b9c00996bd02c200748d9801f005a10641e6856102f605fc0ed89c11eae395c857871105ce0984550401f800661dc77380a1000e05840be8181067a395c04e91b1011e10dc21984ed230a0ba48d1401d80063b9c05081610042018c016817d03020cec04e80250dde597c1f380528027043c8b4818100c600b2002c00300d600540368021000a089c00e80a50026007c014888320d604f48924029800601ac00a8005004201b4113801d000e004c2b8801f00520ee4032841d03120a9412681df035a2412014c02300fa00b2011c24d1469007e9ca800100de00b40c081670139007600181fd0e7e06ec1218413159601f41498f91003a034c454817f276d004e001800500ca01b4010832b047611640a5801303fa1cfc0dd82a500fa4eda009c0030e3a089c00f86f7277a008c2a7854900261742011c003004220a444182170aa2011a00fc0030e3a00841098c41003e20a44418479042e02c42ae401f8042107400f9503004618ac2a690a31c060cec15240238006085c1cd81f7058208c4caf401f91163cca002c00300d6008439588c30656052c0a09357000a0534441862b0a9a021c7014005800605040a582db014a01940368021000a020402c8353105207dc0844005815652140b0800503ee39d200ac0030426009c1348373061a03a2000c0150002000c114870b004e07ec0198725038259240ed40018006005400082290e1607ec316801f04de1c942a09649112e00e200fc003002a08a416d80a700ea006a00ac00300e60004030804101261c1400a8057075a0084057831f0dd6543a00ac0af00e60104382800100c2024ca8781f10fa5000600182f5003e001c0118213083a0054197816130ee28ac04b8043000200f402080af047e283c03981fb004e0f8c33081bf1f41005601180830042007c00a8055079601040118d053156020c010801f000e06b4818802900e61ebc0214015807a0052011c003004600841cc8023004201cc02180930082007c0038ce710be1f0433b80890f5e099c02a986f00b9008e001803b00ae012c00f8007284e01cc0fd84d90046014201dc04b003e001c03f808b009e014401d86930b96010c0208055318a1fc4acd404f800607ec011c1ff058608cc01196992f3d00ee03f801f05a622e4045401f8006029c03b80550ae6007c15e83250666010c03e8151013e50f43f8937f054a3ff4020804300e6024c64b881d23da13f4848401f8006029c01081ad00ee015402e801f2b0e65dc02081510d3a012a00fc003014e01dc0388021035a15cc00f86ef31524cfc03e8075009e04c402f803a803f000c02b805d014e01dc02a87310ae6010416796650fde1e640288227003e1c8c0fc803d00e901de00180a0803b104c00e8f90802f1bfc04d40139d0a006c00b80030fca004c43882c88027004c3f24001800201da00ac001002902be00080d48153000413b40a580020f52051c0010275028600082ae813b00045f140978002031a049c001012d022e000808a80bf000402f409180020f02047c00107090206000852880fb00041dd407b80020d2a03cc0012db501d6000859280e700041d2407180020dea030c00106ed0176000833880af000419a405580020cc2028c001064d))) (q (ReplayFast.packedGroup 3 0x3424e8f26801b000c17580ff077a0232005c003001200840028001003601d4273933f000e01b40358e0d0a8220f4441826f077201bc0168189120a065c0cc8305006203344408f6305ca2672004c003000a006c03a84e7267e1c5c00481b5247210a4aad806d027e1cac3788f35044e487403c8181005a008c1e540098006001400d807509ce4cfc38b800101be0c8400e8078800b02ac0008009000e00840059877000a0034024801711324754a50801125b62c644a38b4c801b0024003800b0092004439d80a3336200da002c00330ee004c004800700420004005841d298628dc0fd80171132475400288610322) (q (ReplayFast.packedGroup 1 0x1bc016803504de002c03483b90012001c0108001005a01340d68187329d002e001800500160bac000801b00ea139c99f80070ce600842b2835300ce) (ReplayFast.packedGroup 0 0x60004053800e800300540018005003601d400084e7267e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40651 : (runProg 6 (evenMask 217) (s40651,get4 s40651 0) p40651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4205 := (m.poolC true [22, 37] [1] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4207 := (m.poolC true [22, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6707 := (m.poolC false [46, 63] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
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
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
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
  intro h15 h31 h32 h42 h47 h64 h78 h86 h90 h96 h106 h109 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s40651 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3618,(R (R Z7376 u64 64) u128 128),(R u1 Z13 1)⟩,⟨Z954,Z4517,Z954,Z954⟩,⟨(R u68 Z1857 68),Z5498,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2649,Z6717,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z208 65),Z3829,Z7508,(R u65 Z208 65)⟩,⟨(R Z1154 u31 31),Z4732,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨Z2011,Z5707,Z2011,Z2011⟩,⟨(R u117 Z2785 117),Z6912,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z436,(R Z4174 u86 86),(R Z7682 u47 47),Z436⟩,⟨Z1368,(R Z5176 u86 86),Z1368,Z1368⟩,⟨(R u42 Z2157 42),Z6050,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u57 Z2953 57),(R (R Z7036 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4316,(R (R Z7807 u64 64) u128 128),(R u78 Z694 78)⟩,⟨(R u32 Z1618 32),(R Z5338 u90 90),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u109 Z2429 109),Z6406,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3373,Z7197,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,Z7428,(R u65 Z32 65)⟩,⟨(R u4 Z986 4),Z4600,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 (R u109 Z1914 109) 117),Z5537,(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2699,(R (R Z6792 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R u15 Z290 15),Z3877,Z7542,(R u15 Z290 15)⟩,⟨Z1178,(R (R Z5079 u86 86) u90 90),Z1178,Z1178⟩,⟨Z2033,Z5797,Z2033,Z2033⟩,⟨(R u117 Z2835 117),Z6940,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z541 u79 79),Z4206,(R (R Z7722 u64 64) u128 128),(R Z541 u79 79)⟩,⟨(R u32 Z1399 32),(R Z5207 u90 90),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2228,Z6126,Z2228,Z2228⟩,⟨(R u124 Z3098 124),(R (R Z7081 u64 64) u128 128),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4364,(R Z7834 u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨Z1712,(R Z5388 u90 90),Z1712,Z1712⟩,⟨(R Z2476 u47 47),Z6474,(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3441,(R (R Z7247 u64 64) u128 128),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3727,(R Z7456 u31 31),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1030 53),Z4668,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1951,Z5575,Z1951,Z1951⟩,⟨(R u53 Z2726 53),(R Z6839 u31 31),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3967,Z7593,(R u4 Z340 4)⟩,⟨(R (R Z1230 u86 86) u96 96),(R Z5101 u86 86),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2064,Z5843,Z2064,Z2064⟩,⟨Z2891,(R Z6979 u47 47),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z580 68),Z4248,Z7755,(R u68 Z580 68)⟩,⟨Z1479,Z5256,Z1479,Z1479⟩,⟨(R u124 Z2278 124),Z6226,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7132,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4404,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1777,Z5419,Z1777,Z1777⟩,⟨(R Z2503 u128 128),Z6550,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3534,Z7276,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3784,(R Z7476 u47 47),(R u68 Z166 68)⟩,⟨Z1093,Z4694,Z1093,Z1093⟩,⟨Z1974,Z5675,Z1974,Z1974⟩,⟨(R (R u117 Z2752 117) u125 125),Z6884,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4144 u86 86),(R Z7643 u31 31),(R u68 Z378 68)⟩,⟨Z1300,(R Z5136 u86 86),Z1300,Z1300⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5974,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2920 57),Z7012,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u109 (R u78 Z635 78) 109),(R Z4288 u90 90),(R Z7783 u31 31),(R u109 (R u78 Z635 78) 109)⟩,⟨(R u32 Z1511 32),Z5308,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2348,Z6330,Z2348,Z2348⟩,⟨Z3317,Z7178,Z3317,Z3317⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4490,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1817,Z5458,Z1817,Z1817⟩,⟨Z2599,(R (R Z6650 u64 64) u128 128),Z2599,Z2599⟩,⟨Z3575,Z7301,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R (R Z7387 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z964,Z4530,Z964,Z964⟩,⟨(R u68 Z1863 68),Z5505,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2663 u123 123),Z6734,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u65 Z218 65),Z3835,Z7520,(R u65 Z218 65)⟩,⟨Z1158,(R Z5061 u86 86),Z1158,Z1158⟩,⟨Z2018,Z5734,Z2018,Z2018⟩,⟨(R u53 Z2807 53),Z6920,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z467 78),(R Z4184 u86 86),(R Z7688 u31 31),(R u78 Z467 78)⟩,⟨Z1373,(R Z5181 u86 86),Z1373,Z1373⟩,⟨(R u42 Z2162 42),(R Z6066 u31 31),(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7047,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u78 Z698 78),Z4342,(R (R Z7814 u64 64) u128 128),(R u78 Z698 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R Z5356 u90 90),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2435,Z6425,Z2435,Z2435⟩,⟨Z3382,(R (R Z7201 u64 64) u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3692,(R (R Z7433 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z999 68),Z4613,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1929,Z5552,Z1929,Z1929⟩,⟨Z2704,Z6798,Z2704,Z2704⟩⟩,⟨⟨(R u15 Z301 15),Z3881,(R (R Z7556 u64 64) u128 128),(R u15 Z301 15)⟩,⟨Z1182,(R (R Z5084 u86 86) u90 90),Z1182,Z1182⟩,⟨Z2044,Z5802,Z2044,Z2044⟩,⟨(R u117 Z2845 117),(R (R Z6945 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4220,(R (R Z7732 u64 64) u128 128),(R u4 Z548 4)⟩,⟨(R u124 Z1429 124),Z5224,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2238 u123 123),Z6146,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u124 (R Z3102 u123 123) 124),Z7087,(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨(R u15 Z765 15),Z4374,(R (R Z7839 u64 64) u128 128),(R u15 Z765 15)⟩,⟨Z1735,(R Z5399 u90 90),Z1735,Z1735⟩,⟨Z2481,(R (R Z6489 u64 64) u128 128),Z2481,Z2481⟩,⟨Z3491,(R (R Z7256 u64 64) u128 128),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3759,Z7461,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1041 53),Z4674,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1957,Z5580,Z1957,Z1957⟩,⟨(R u53 Z2735 53),(R (R (R Z6855 u31 31) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4124 u86 86),(R Z7599 u31 31),(R u4 Z347 4)⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5108 u86 86),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2068,Z5849,Z2068,Z2068⟩,⟨Z2898,(R Z6992 u31 31),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z587 68),(R Z4256 u90 90),(R (R Z7762 u64 64) u128 128),(R u68 Z587 68)⟩,⟨(R Z1495 u125 125),Z5266,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 Z2322 109),Z6270,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3209 u125 125),Z7146,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z859,Z4413,Z859,Z859⟩,⟨Z1788,Z5426,Z1788,Z1788⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6566 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3540,(R (R Z7282 u64 64) u128 128),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3791,Z7484,(R u68 Z170 68)⟩,⟨Z1099,Z4704,Z1099,Z1099⟩,⟨Z1984,Z5687,Z1984,Z1984⟩,⟨(R u53 Z2756 53),(R Z6892 u31 31),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4153 u86 86),(R (R Z7651 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1308,(R Z5142 u86 86),Z1308,Z1308⟩,⟨(R u121 Z2123 121),Z5998,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2928 57),Z7018,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4292 u90 90),(R (R (R Z7790 u31 31) u64 64) u128 128),(R u78 Z682 78)⟩,⟨(R u78 Z1536 78),(R Z5318 u90 90),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u42 Z2365 42),(R (R Z6346 u64 64) u128 128),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3331,Z7183,Z3331,Z3331⟩⟩,⟨⟨Z926,Z4496,Z926,Z926⟩,⟨(R u4 Z1827 4),Z5474,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2606,(R (R Z6670 u64 64) u128 128),Z2606,Z2606⟩,⟨Z3586,(R (R Z7306 u64 64) u128 128),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3651,(R (R (R Z7396 u47 47) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z969,Z4538,Z969,Z969⟩,⟨(R u53 Z1874 53),Z5525,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2669,(R (R Z6747 u64 64) u128 128),Z2669,Z2669⟩⟩,⟨⟨(R Z249 u14 14),Z3854,Z7527,(R Z249 u14 14)⟩,⟨Z1164,(R Z5067 u86 86),Z1164,Z1164⟩,⟨Z2024,Z5742,Z2024,Z2024⟩,⟨(R u53 Z2817 53),Z6926,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4188 u86 86),(R Z7699 u31 31),(R u15 Z500 15)⟩,⟨Z1381,(R Z5188 u86 86),Z1381,Z1381⟩,⟨(R Z2212 u47 47),Z6078,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3011 57),(R (R Z7067 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z702 78),Z4350,(R (R Z7822 u64 64) u128 128),(R u78 Z702 78)⟩,⟨Z1659,(R Z5361 u90 90),Z1659,Z1659⟩,⟨Z2444,Z6453,Z2444,Z2444⟩,⟨Z3413,Z7220,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3710,(R Z7444 u31 31),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1008 68),Z4618,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1937,Z5558,Z1937,Z1937⟩,⟨(R u124 Z2709 124),Z6819,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R Z328 u79 79),Z3885,(R (R Z7563 u64 64) u128 128),(R Z328 u79 79)⟩,⟨(R u32 Z1191 32),(R Z5090 u86 86),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2055,Z5807,Z2055,Z2055⟩,⟨Z2857,(R Z6962 u31 31),Z2857,Z2857⟩⟩,⟨⟨(R u4 Z557 4),Z4233,(R Z7737 u31 31),(R u4 Z557 4)⟩,⟨(R Z1469 u31 31),Z5230,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2242,(R (R Z6166 u64 64) u128 128),Z2242,Z2242⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7094 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z797 78),Z4385,(R (R Z7845 u64 64) u128 128),(R u78 Z797 78)⟩,⟨(R Z1760 u106 106),(R Z5406 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2487,(R Z6498 u31 31),Z2487,Z2487⟩,⟨Z3500,(R Z7261 u31 31),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3763,(R (R Z7467 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),Z4680,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,Z5654,Z1965,Z1965⟩,⟨(R u117 Z2740 117),(R (R Z6868 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4129 u86 86),(R (R Z7617 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),(R Z5113 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2076,Z5862,Z2076,Z2076⟩,⟨(R Z2907 u128 128),(R Z7001 u31 31),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z599,(R Z4266 u90 90),(R (R (R Z7767 u47 47) u64 64) u128 128),Z599⟩,⟨(R Z1499 u125 125),Z5283,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2334 109),Z6298,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R Z7157 u64 64) u128 128),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z885,Z4418,Z885,Z885⟩,⟨Z1802,Z5445,Z1802,Z1802⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6590 u31 31) u47 47),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3550,(R (R Z7289 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3803,Z7490,(R u68 Z174 68)⟩,⟨Z1129,Z4713,Z1129,Z1129⟩,⟨(R Z2001 u47 47),Z5692,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2760 53),Z6902,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4164 u86 86),(R (R Z7657 u31 31) u47 47),(R u65 Z418 65)⟩,⟨Z1313,(R Z5159 u86 86),Z1313,Z1313⟩,⟨(R u42 Z2141 42),Z6014,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u121 Z2934 121),(R Z7024 u47 47),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4298 u90 90),(R (R (R Z7796 u31 31) u64 64) u128 128),(R u78 Z686 78)⟩,⟨Z1594,(R Z5326 u90 90),Z1594,Z1594⟩,⟨(R u109 Z2382 109),Z6362,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨Z3341,Z7188,Z3341,Z3341⟩⟩,⟨⟨Z938,Z4505,Z938,Z938⟩,⟨(R u4 Z1834 4),Z5488,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2610,(R (R Z6686 u64 64) u128 128),Z2610,Z2610⟩,⟨Z3594,(R Z7340 u47 47),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3677,Z7403,(R u65 Z28 65)⟩,⟨(R u4 Z978 4),Z4548,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1907 117),Z5530,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2693,Z6781,Z2693,Z2693⟩⟩,⟨⟨(R u78 Z269 78),Z3873,(R (R (R Z7538 u31 31) u64 64) u128 128),(R u78 Z269 78)⟩,⟨Z1172,(R (R Z5073 u86 86) u90 90),Z1172,Z1172⟩,⟨Z2028,Z5748,Z2028,Z2028⟩,⟨(R u53 Z2821 53),Z6934,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z517,Z4196,(R (R Z7711 u64 64) u128 128),Z517⟩,⟨(R Z1391 u123 123),(R Z5199 u90 90),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2220,(R (R Z6098 u64 64) u128 128),Z2220,Z2220⟩,⟨(R u57 Z3015 57),Z7075,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4355,(R Z7827 u47 47),(R u15 Z707 15)⟩,⟨(R u65 Z1694 65),(R Z5369 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2467,Z6463,Z2467,Z2467⟩,⟨Z3422,Z7234,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z88,Z3718,(R Z7450 u47 47),Z88⟩,⟨(R u68 Z1015 68),Z4656,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1943,Z5570,Z1943,Z1943⟩,⟨(R u53 Z2722 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z3910 u90 90),(R Z7579 u31 31),(R Z333 u79 79)⟩,⟨Z1205,(R Z5096 u86 86),Z1205,Z1205⟩,⟨Z2059,Z5838,Z2059,Z2059⟩,⟨(R Z2880 u64 64),(R Z6973 u31 31),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4238,Z7744,(R u4 Z564 4)⟩,⟨(R Z1473 u31 31),Z5247,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R Z2267 u60 60),Z6206,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3181 u64 64),(R (R Z7117 u64 64) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4397,(R (R Z7851 u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R Z1764 u106 106),(R Z5411 u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2495,(R (R Z6530 u64 64) u128 128),Z2495,Z2495⟩,⟨Z3528,Z7268,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3778,(R Z7471 u47 47),(R u68 Z162 68)⟩,⟨Z1084,Z4689,Z1084,Z1084⟩,⟨Z1969,Z5661,Z1969,Z1969⟩,⟨(R u117 Z2745 117),(R Z6878 u47 47),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4134 u86 86),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u121 Z1279 121),(R Z5131 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2080,Z5871,Z2080,Z2080⟩,⟨(R Z2911 u128 128),(R Z7005 u31 31),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4272 u90 90),(R (R (R Z7775 u31 31) u64 64) u128 128),(R u78 Z631 78)⟩,⟨(R u32 Z1504 32),Z5297,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z6314 u31 31),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z7167 u47 47),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z890,Z4479,Z890,Z890⟩,⟨Z1813,Z5450,Z1813,Z1813⟩,⟨Z2581,Z6630,Z2581,Z2581⟩,⟨Z3568,Z7295,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3823,Z7502,(R u1 Z182 1)⟩,⟨Z1141,Z4718,Z1141,Z1141⟩,⟨Z2005,Z5700,Z2005,Z2005⟩,⟨(R u117 Z2780 117),(R Z6908 u31 31),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4168 u86 86),(R (R Z7672 u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R Z1363 u31 31),(R Z5164 u86 86),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u42 Z2149 42),Z6034,(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R (R (R u121 Z2945 121) u123 123) u125 125),(R Z7031 u47 47),(R (R (R u121 Z2945 121) u123 123) u125 125),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4308 u90 90),Z7801,(R u78 Z690 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5333 u90 90),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u78 Z2389 78),Z6378,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3355,(R Z7193 u31 31),Z3355,Z3355⟩⟩,⟨⟨Z943,Z4509,Z943,Z943⟩,⟨(R u68 Z1848 68),Z5493,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2623,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2623,Z2623⟩,⟨Z3614,(R (R Z7361 u64 64) u128 128),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3619,(R Z7380 u47 47),(R u1 Z14 1)⟩,⟨Z956,Z4520,Z956,Z956⟩,⟨(R u68 Z1859 68),Z5499,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2660 u123 123),Z6723,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u65 Z212 65),Z3830,(R (R Z7511 u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R Z1155 u31 31),(R (R Z5057 u86 86) u90 90),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2012,Z5721,Z2012,Z2012⟩,⟨(R u117 Z2787 117),Z6913,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4176 u86 86),(R (R Z7684 u64 64) u128 128),(R u42 Z450 42)⟩,⟨Z1369,(R Z5177 u86 86),Z1369,Z1369⟩,⟨(R u42 Z2158 42),Z6054,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7037,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4322,(R Z7809 u47 47),(R u78 Z695 78)⟩,⟨(R u32 Z1620 32),(R Z5339 u90 90),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u109 Z2430 109),Z6410,(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3375,Z7198,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3686,Z7429,(R u65 Z33 65)⟩,⟨(R u4 Z987 4),Z4604,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5538,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u124 Z2700 124),Z6793,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u15 Z295 15),Z3878,Z7544,(R u15 Z295 15)⟩,⟨Z1179,(R (R Z5081 u86 86) u90 90),Z1179,Z1179⟩,⟨Z2035,Z5798,Z2035,Z2035⟩,⟨(R u117 Z2836 117),Z6941,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z543,Z4207,(R (R Z7726 u64 64) u128 128),Z543⟩,⟨(R u32 Z1405 32),Z5216,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2230,Z6130,Z2230,Z2230⟩,⟨(R (R u124 (R Z3099 u123 123) 124) u128 128),Z7082,(R (R u124 (R Z3099 u123 123) 124) u128 128),(R (R u124 (R Z3099 u123 123) 124) u128 128)⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4366,(R (R Z7836 u64 64) u128 128),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u42 Z1720 42),(R Z5389 u90 90),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6478,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3460,(R Z7248 u31 31),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3729,(R Z7457 u31 31),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 Z1032 53),Z4670,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1952,Z5576,Z1952,Z1952⟩,⟨(R u53 Z2729 53),Z6844,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3970,(R (R Z7596 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R Z1231 u86 86),(R Z5103 u86 86),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2065,Z5845,Z2065,Z2065⟩,⟨Z2892,(R (R Z6981 u64 64) u128 128),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z581 68),Z4250,(R (R Z7758 u64 64) u128 128),(R u68 Z581 68)⟩,⟨Z1484,Z5257,Z1484,Z1484⟩,⟨(R u124 Z2285 124),(R (R Z6230 u64 64) u128 128),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7133,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z849 65),Z4405,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1779,Z5420,Z1779,Z1779⟩,⟨(R Z2504 u128 128),(R Z6557 u47 47),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3536,(R (R Z7277 u64 64) u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3786,(R (R Z7478 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1095,Z4696,Z1095,Z1095⟩,⟨Z1975,Z5676,Z1975,Z1975⟩,⟨Z2753,Z6885,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z379 68),(R Z4145 u86 86),Z7644,(R u68 Z379 68)⟩,⟨Z1302,(R Z5137 u86 86),Z1302,Z1302⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5982,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u57 Z2921 57),(R Z7013 u47 47),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4289 u90 90),(R (R (R Z7786 u31 31) u64 64) u128 128),(R u78 Z679 78)⟩,⟨(R u32 Z1513 32),Z5309,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u42 Z2359 42),Z6334,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3319,(R Z7179 u31 31),Z3319,Z3319⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4491,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1818,Z5459,Z1818,Z1818⟩,⟨Z2601,Z6654,Z2601,Z2601⟩,⟨Z3577,Z7302,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R (R Z7391 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z966,Z4532,Z966,Z966⟩,⟨(R u68 Z1864 68),Z5508,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2665 u123 123),Z6740,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z219 65),Z3837,(R (R Z7521 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1160,(R Z5062 u86 86),Z1160,Z1160⟩,⟨Z2021,Z5736,Z2021,Z2021⟩,⟨(R u53 Z2808 53),Z6922,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z4185 u86 86),Z7691,(R (R Z490 u90 90) u106 106)⟩,⟨Z1375,(R Z5182 u86 86),Z1375,Z1375⟩,⟨Z2189,Z6074,Z2189,Z2189⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7048,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u78 Z699 78),Z4344,(R (R (R Z7816 u47 47) u64 64) u128 128),(R u78 Z699 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z5357 u90 90),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨(R u109 Z2438 109),Z6430,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3384,(R Z7206 u31 31),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3696,Z7438,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1002 68),Z4614,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1931,Z5554,Z1931,Z1931⟩,⟨Z2705,Z6800,Z2705,Z2705⟩⟩,⟨⟨Z304,Z3882,Z7557,Z304⟩,⟨(R u32 Z1184 32),(R (R Z5086 u86 86) u90 90),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2047,Z5803,Z2047,Z2047⟩,⟨(R u117 Z2846 117),Z6947,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z551 4),Z4226,(R Z7733 u31 31),(R u4 Z551 4)⟩,⟨(R u124 Z1430 124),Z5226,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2239 u123 123),Z6150,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),Z7088,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4376,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1741,(R Z5401 u90 90),Z1741,Z1741⟩,⟨Z2482,(R (R Z6490 u64 64) u128 128),Z2482,Z2482⟩,⟨Z3493,(R Z7257 u31 31),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3760,Z7462,(R u4 Z152 4)⟩,⟨(R u117 Z1062 117),Z4676,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1961,Z5582,Z1961,Z1961⟩,⟨(R u53 Z2736 53),Z6859,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4125 u86 86) u90 90),(R (R Z7602 u31 31) u47 47),(R u4 Z351 4)⟩,⟨Z1235,(R Z5109 u86 86),Z1235,Z1235⟩,⟨Z2070,Z5852,Z2070,Z2070⟩,⟨Z2901,Z6997,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z589 68),(R Z4258 u90 90),(R Z7763 u47 47),(R u68 Z589 68)⟩,⟨(R Z1496 u125 125),Z5278,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u109 Z2323 109),Z6286,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3211,Z7148,Z3211,Z3211⟩⟩,⟨⟨Z864,Z4414,Z864,Z864⟩,⟨Z1789,Z5427,Z1789,Z1789⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6567 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3542,(R Z7284 u47 47),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3792,(R (R Z7485 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1100,Z4705,Z1100,Z1100⟩,⟨Z1990,Z5688,Z1990,Z1990⟩,⟨(R u53 Z2757 53),Z6895,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4154 u86 86),(R Z7654 u31 31),(R u1 Z392 1)⟩,⟨Z1309,(R Z5144 u86 86),Z1309,Z1309⟩,⟨(R u121 Z2125 121),Z6002,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2929 57),(R Z7019 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4293 u90 90),(R (R Z7791 u31 31) u47 47),(R u78 Z683 78)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5320 u90 90),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u109 Z2376 109),Z6350,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3335,Z7184,Z3335,Z3335⟩⟩,⟨⟨Z930,Z4497,Z930,Z930⟩,⟨(R u4 Z1828 4),Z5475,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2607,Z6674,Z2607,Z2607⟩,⟨Z3589,(R (R Z7331 u64 64) u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,(R (R Z7397 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z970,Z4540,Z970,Z970⟩,⟨(R u117 Z1900 117),Z5526,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2670,Z6756,Z2670,Z2670⟩⟩,⟨⟨(R Z250 u14 14),Z3861,(R (R Z7530 u64 64) u128 128),(R Z250 u14 14)⟩,⟨Z1165,(R Z5069 u86 86),Z1165,Z1165⟩,⟨Z2025,Z5743,Z2025,Z2025⟩,⟨(R u53 Z2818 53),Z6927,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u15 Z505 15),(R Z4189 u90 90),(R Z7703 u31 31),(R u15 Z505 15)⟩,⟨Z1384,(R Z5189 u86 86),Z1384,Z1384⟩,⟨(R Z2215 u47 47),Z6082,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3012 57),Z7070,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z703 78),Z4352,Z7823,(R u78 Z703 78)⟩,⟨(R u1 Z1663 1),(R Z5362 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2452 u79 79),Z6454,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3415,(R (R Z7226 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3712,Z7445,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1010 68),Z4620,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1939,Z5566,Z1939,Z1939⟩,⟨(R u124 Z2710 124),Z6821,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R Z329 u79 79),Z3886,(R (R (R Z7565 u47 47) u64 64) u128 128),(R Z329 u79 79)⟩,⟨(R u32 Z1196 32),(R Z5091 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2056,Z5812,Z2056,Z2056⟩,⟨Z2859,Z6965,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z560 4),Z4234,(R (R Z7738 u31 31) u47 47),(R u4 Z560 4)⟩,⟨(R Z1470 u31 31),Z5231,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u42 Z2243 42),Z6170,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3158,Z7108,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z799 78),Z4388,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u78 Z799 78)⟩,⟨Z1761,(R Z5407 u90 90),Z1761,Z1761⟩,⟨Z2489,Z6509,Z2489,Z2489⟩,⟨Z3505,(R (R Z7262 u31 31) u47 47),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3764,Z7468,(R u68 Z159 68)⟩,⟨(R u117 Z1069 117),Z4685,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,Z5656,Z1966,Z1966⟩,⟨(R u117 Z2741 117),(R Z6871 u47 47),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4130 u86 86),Z7619,(R u68 Z365 68)⟩,⟨(R u121 Z1274 121),(R Z5114 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2077,Z5864,Z2077,Z2077⟩,⟨Z2908,(R Z7002 u31 31),Z2908,Z2908⟩⟩,⟨⟨(R u15 Z611 15),(R Z4267 u90 90),(R (R Z7768 u64 64) u128 128),(R u15 Z611 15)⟩,⟨Z1500,Z5293,Z1500,Z1500⟩,⟨(R u109 Z2336 109),Z6302,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z7160 u47 47),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z887,Z4420,Z887,Z887⟩,⟨Z1803,Z5447,Z1803,Z1803⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R (R Z6598 u31 31) u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3563,(R Z7290 u47 47),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z175,Z3806,(R Z7492 u31 31),Z175⟩,⟨Z1130,Z4714,Z1130,Z1130⟩,⟨(R Z2002 u47 47),Z5694,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2761 53),Z6904,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4165 u86 86),(R (R (R Z7659 u31 31) u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1314,(R Z5160 u86 86),Z1314,Z1314⟩,⟨(R u42 Z2143 42),(R Z6018 u47 47),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u121 Z2942 121),(R (R Z7026 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4300 u90 90),Z7797,(R u78 Z687 78)⟩,⟨Z1597,(R Z5328 u90 90),Z1597,Z1597⟩,⟨(R u109 (R u78 Z2383 78) 109),(R Z6366 u31 31),(R u109 (R u78 Z2383 78) 109),(R u109 (R u78 Z2383 78) 109)⟩,⟨Z3351,Z7190,Z3351,Z3351⟩⟩,⟨⟨Z940,Z4506,Z940,Z940⟩,⟨(R u4 Z1836 4),Z5489,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2611,(R Z6690 u47 47),Z2611,Z2611⟩,⟨Z3595,(R (R Z7342 u64 64) u128 128),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3680,(R (R Z7410 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z980 4),Z4552,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),Z5531,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u124 Z2694 124),Z6787,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z277 u86 86),Z3874,Z7539,(R Z277 u86 86)⟩,⟨Z1175,(R (R Z5074 u86 86) u90 90),Z1175,Z1175⟩,⟨Z2029,Z5749,Z2029,Z2029⟩,⟨(R u53 Z2822 53),Z6936,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z529,Z4198,(R Z7715 u47 47),Z529⟩,⟨(R Z1393 u123 123),(R Z5201 u90 90),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2222,Z6110,Z2222,Z2222⟩,⟨(R u124 Z3092 124),Z7076,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u15 Z710 15),Z4356,(R (R Z7829 u64 64) u128 128),(R u15 Z710 15)⟩,⟨(R u65 Z1698 65),(R Z5371 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2469,Z6469,Z2469,Z2469⟩,⟨Z3424,(R Z7235 u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3719,(R (R Z7452 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1016 68),Z4658,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1945,Z5571,Z1945,Z1945⟩,⟨(R u53 Z2723 53),Z6833,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z334,Z3954,Z7580,Z334⟩,⟨Z1215,(R Z5097 u86 86),Z1215,Z1215⟩,⟨Z2060,Z5839,Z2060,Z2060⟩,⟨(R Z2881 u64 64),Z6975,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4240,(R Z7745 u47 47),(R u4 Z566 4)⟩,⟨Z1474,Z5249,Z1474,Z1474⟩,⟨Z2273,Z6214,Z2273,Z2273⟩,⟨(R Z3182 u64 64),(R (R Z7127 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u1 Z823 1),Z4398,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u1 Z823 1)⟩,⟨Z1765,(R Z5413 u90 90),Z1765,Z1765⟩,⟨Z2498,(R Z6534 u31 31),Z2498,Z2498⟩,⟨Z3530,(R (R Z7271 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3780,(R (R Z7473 u64 64) u128 128),(R u68 Z163 68)⟩,⟨Z1087,Z4690,Z1087,Z1087⟩,⟨Z1971,Z5662,Z1971,Z1971⟩,⟨(R u117 Z2747 117),(R (R Z6880 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4136 u86 86),(R Z7634 u31 31),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),(R Z5132 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2081,Z5954,Z2081,Z2081⟩,⟨(R u57 Z2914 57),(R (R Z7006 u31 31) u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u109 (R u78 Z632 78) 109),(R Z4277 u90 90),(R (R Z7779 u31 31) u47 47),(R u109 (R u78 Z632 78) 109)⟩,⟨Z1505,Z5299,Z1505,Z1505⟩,⟨(R (R u109 Z2345 109) u125 125),Z6318,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z7169 u64 64) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4480,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1814,Z5452,Z1814,Z1814⟩,⟨Z2582,Z6634,Z2582,Z2582⟩,⟨Z3570,Z7297,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3826,(R Z7503 u31 31),(R u65 Z202 65)⟩,⟨(R Z1150 u31 31),Z4720,(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨Z2007,Z5701,Z2007,Z2007⟩,⟨(R u117 Z2781 117),Z6909,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4169 u86 86),(R (R Z7677 u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R Z1364 u31 31),(R Z5172 u86 86),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u42 Z2151 42),Z6038,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z2946,(R (R Z7033 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z691 78),(R Z4309 u90 90),(R (R Z7802 u64 64) u128 128),(R u78 Z691 78)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5334 u90 90),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u78 Z2390 78),Z6386,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3357,Z7194,Z3357,Z3357⟩⟩,⟨⟨Z945,Z4510,Z945,Z945⟩,⟨(R u68 Z1851 68),Z5494,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2634,(R (R (R Z6707 u47 47) u64 64) u128 128),Z2634,Z2634⟩,⟨Z3615,(R Z7366 u31 31),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R (R Z7382 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z958,Z4528,Z958,Z958⟩,⟨(R u68 Z1860 68),Z5502,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2661 u123 123),Z6725,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u65 Z213 65),Z3832,(R Z7513 u31 31),(R u65 Z213 65)⟩,⟨Z1156,(R Z5058 u86 86),Z1156,Z1156⟩,⟨Z2013,Z5732,Z2013,Z2013⟩,⟨(R Z2805 u86 86),(R Z6914 u47 47),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4181 u86 86),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u42 Z456 42)⟩,⟨Z1370,(R Z5178 u86 86),Z1370,Z1370⟩,⟨(R u42 Z2160 42),Z6058,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z2955 57),Z7038,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4328,(R (R Z7811 u64 64) u128 128),(R u78 Z696 78)⟩,⟨(R u32 Z1623 32),(R Z5352 u90 90),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2432,(R Z6414 u31 31),Z2432,Z2432⟩,⟨Z3376,(R Z7199 u47 47),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,Z7430,(R u65 Z34 65)⟩,⟨(R u4 Z989 4),Z4605,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1924,Z5540,Z1924,Z1924⟩,⟨(R u124 Z2701 124),Z6794,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u15 Z296 15),Z3879,(R (R Z7545 u64 64) u128 128),(R u15 Z296 15)⟩,⟨Z1180,(R (R Z5082 u86 86) u90 90),Z1180,Z1180⟩,⟨Z2038,Z5800,Z2038,Z2038⟩,⟨(R u117 Z2843 117),Z6942,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z544 u79 79),Z4210,(R (R Z7729 u64 64) u128 128),(R Z544 u79 79)⟩,⟨(R u32 Z1406 32),Z5218,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2233,Z6142,Z2233,Z2233⟩,⟨(R (R u124 (R Z3100 u123 123) 124) u128 128),Z7083,(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R u124 (R Z3100 u123 123) 124) u128 128)⟩⟩,⟨⟨Z758,Z4368,(R Z7837 u47 47),Z758⟩,⟨(R u42 Z1726 42),(R Z5397 u90 90),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6482 u47 47),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3462,Z7253,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3756,(R (R Z7458 u31 31) u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1033 53),Z4672,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1954,Z5577,Z1954,Z1954⟩,⟨(R u53 Z2732 53),(R (R Z6847 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4121 u86 86),(R Z7597 u31 31),(R u4 Z345 4)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5104 u86 86),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2066,Z5846,Z2066,Z2066⟩,⟨Z2895,(R Z6989 u47 47),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z583 68),Z4252,Z7759,(R u68 Z583 68)⟩,⟨Z1485,Z5261,Z1485,Z1485⟩,⟨(R u124 Z2287 124),Z6234,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7136 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z851 65),Z4406,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1782,Z5424,Z1782,Z1782⟩,⟨(R Z2505 u128 128),Z6562,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3538,Z7279,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3787,Z7479,(R u68 Z168 68)⟩,⟨Z1097,Z4701,Z1097,Z1097⟩,⟨Z1976,Z5678,Z1976,Z1976⟩,⟨(R u53 Z2754 53),Z6886,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z384,(R Z4146 u86 86),Z7646,Z384⟩,⟨Z1303,(R Z5139 u86 86),Z1303,Z1303⟩,⟨(R u57 Z2097 57),Z5990,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2922 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4290 u90 90),(R Z7787 u31 31),(R u78 Z680 78)⟩,⟨(R u32 Z1515 32),Z5312,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u42 Z2360 42),(R Z6338 u47 47),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3321,Z7180,Z3321,Z3321⟩⟩,⟨⟨Z917,Z4492,Z917,Z917⟩,⟨(R u4 Z1822 4),Z5460,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2602,Z6658,Z2602,Z2602⟩,⟨Z3579,Z7303,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R (R Z7394 u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z967,Z4536,Z967,Z967⟩,⟨Z1865,Z5521,Z1865,Z1865⟩,⟨Z2666,Z6742,Z2666,Z2666⟩⟩,⟨⟨Z225,Z3839,(R Z7522 u31 31),Z225⟩,⟨Z1161,(R Z5064 u86 86),Z1161,Z1161⟩,⟨Z2022,Z5737,Z2022,Z2022⟩,⟨(R u53 Z2809 53),(R Z6923 u31 31),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z493,(R Z4186 u86 86),Z7695,Z493⟩,⟨Z1378,(R Z5183 u86 86),Z1378,Z1378⟩,⟨Z2198,Z6075,Z2198,Z2198⟩,⟨(R u121 Z2977 121),(R (R Z7052 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z700 78),Z4346,(R (R Z7817 u64 64) u128 128),(R u78 Z700 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z5358 u90 90),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R u109 Z2439 109),Z6442,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3385,(R (R Z7214 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3707,Z7439,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1004 68),Z4616,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1933,Z5555,Z1933,Z1933⟩,⟨(R u124 Z2706 124),(R (R Z6805 u64 64) u128 128),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z317,Z3883,Z7559,Z317⟩,⟨Z1186,(R (R Z5087 u86 86) u90 90),Z1186,Z1186⟩,⟨Z2052,Z5805,Z2052,Z2052⟩,⟨(R u117 Z2847 117),Z6953,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z554 4),Z4228,(R Z7735 u31 31),(R u4 Z554 4)⟩,⟨(R (R Z1441 u90 90) u96 96),Z5228,(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R Z2240 u123 123),Z6154,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7091,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4377,(R (R Z7842 u64 64) u128 128),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1744,(R Z5402 u90 90),Z1744,Z1744⟩,⟨Z2484,(R (R Z6491 u64 64) u128 128),Z2484,Z2484⟩,⟨Z3495,(R Z7258 u31 31),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3761,Z7464,(R u4 Z153 4)⟩,⟨(R u117 Z1064 117),Z4677,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1963,Z5583,Z1963,Z1963⟩,⟨(R u117 Z2737 117),(R Z6860 u47 47),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4126 u86 86) u90 90),(R (R (R Z7604 u31 31) u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u57 Z1239 57),(R Z5110 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2071,Z5856,Z2071,Z2071⟩,⟨Z2904,(R Z6998 u47 47),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z590 68),(R Z4260 u90 90),Z7764,(R u68 Z590 68)⟩,⟨(R Z1497 u125 125),Z5279,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u109 Z2325 109),(R (R Z6290 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7151 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z879,Z4416,Z879,Z879⟩,⟨Z1790,Z5430,Z1790,Z1790⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6577 u31 31),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3543,(R (R Z7286 u64 64) u128 128),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3799,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1101,Z4706,Z1101,Z1101⟩,⟨(R Z1998 u47 47),Z5689,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2758 53),(R Z6898 u47 47),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4156 u86 86),(R Z7655 u31 31),(R u1 Z398 1)⟩,⟨Z1310,(R Z5147 u86 86),Z1310,Z1310⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6006,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2932 121),(R (R Z7021 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4294 u90 90),(R (R (R Z7793 u31 31) u64 64) u128 128),(R u78 Z684 78)⟩,⟨Z1590,(R Z5323 u90 90),Z1590,Z1590⟩,⟨(R u109 Z2377 109),Z6354,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3337,(R Z7185 u47 47),Z3337,Z3337⟩⟩,⟨⟨Z932,Z4498,Z932,Z932⟩,⟨(R u4 Z1831 4),Z5477,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2608,(R Z6678 u47 47),Z2608,Z2608⟩,⟨Z3591,(R Z7334 u31 31),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3674,Z7399,(R u65 Z26 65)⟩,⟨(R u4 Z973 4),Z4545,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1903 117),Z5527,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2690 u60 60),(R (R Z6763 u64 64) u128 128),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z254 u14 14),Z3866,(R Z7531 u31 31),(R Z254 u14 14)⟩,⟨Z1166,(R Z5071 u86 86),Z1166,Z1166⟩,⟨Z2026,Z5745,Z2026,Z2026⟩,⟨(R u53 Z2819 53),Z6928,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4190 u90 90),(R (R (R Z7704 u31 31) u64 64) u128 128),(R u15 Z506 15)⟩,⟨(R Z1389 u123 123),(R Z5192 u86 86),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2216,(R Z6090 u47 47),Z2216,Z2216⟩,⟨(R u57 Z3013 57),Z7071,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z704 78),Z4353,(R Z7824 u47 47),(R u78 Z704 78)⟩,⟨(R u65 Z1689 65),(R Z5364 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2454,(R Z6458 u31 31),Z2454,Z2454⟩,⟨Z3417,(R Z7229 u31 31),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3713,Z7447,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1012 68),Z4650,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1941,Z5567,Z1941,Z1941⟩,⟨Z2715,Z6823,Z2715,Z2715⟩⟩,⟨⟨Z330,(R Z3902 u86 86),Z7574,Z330⟩,⟨(R u32 Z1197 32),(R Z5093 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2057,Z5813,Z2057,Z2057⟩,⟨Z2875,(R Z6968 u47 47),Z2875,Z2875⟩⟩,⟨⟨(R u4 Z561 4),Z4236,(R (R (R Z7740 u31 31) u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R Z1471 u31 31),Z5233,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u42 Z2253 42),Z6174,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R Z3179 u64 64),(R Z7109 u31 31),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4394,(R (R Z7848 u64 64) u128 128),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1762 u106 106),(R Z5408 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2491,Z6518,Z2491,Z2491⟩,⟨Z3506,(R (R (R Z7264 u31 31) u64 64) u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3775,Z7469,(R u68 Z160 68)⟩,⟨(R Z1070 u86 86),Z4686,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1967,Z5657,Z1967,Z1967⟩,⟨(R u117 Z2742 117),(R (R Z6873 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4132 u86 86),(R (R Z7622 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u121 Z1276 121),(R Z5127 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2078,Z5865,Z2078,Z2078⟩,⟨(R Z2909 u128 128),(R Z7003 u31 31),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4268 u90 90),(R Z7772 u31 31),(R u15 Z613 15)⟩,⟨(R u32 Z1501 32),Z5294,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u109 Z2339 109),Z6306,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R (R Z3237 u31 31) u47 47),(R (R Z7162 u64 64) u128 128),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨Z888,Z4472,Z888,Z888⟩,⟨Z1805,Z5448,Z1805,Z1805⟩,⟨Z2560,Z6602,Z2560,Z2560⟩,⟨Z3564,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3808,Z7493,(R u1 Z176 1)⟩,⟨Z1132,Z4716,Z1132,Z1132⟩,⟨(R Z2003 u47 47),Z5696,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2762 53),Z6905,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4166 u86 86),Z7663,(R u65 Z422 65)⟩,⟨Z1341,(R Z5161 u86 86),Z1341,Z1341⟩,⟨(R u42 Z2145 42),Z6022,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u121 Z2943 121),(R Z7028 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z688 78),(R Z4305 u90 90),Z7799,(R u78 Z688 78)⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5329 u90 90),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u109 (R u78 Z2384 78) 109),Z6370,(R u109 (R u78 Z2384 78) 109),(R u109 (R u78 Z2384 78) 109)⟩,⟨Z3352,Z7191,Z3352,Z3352⟩⟩,⟨⟨Z941,Z4507,Z941,Z941⟩,⟨(R u4 Z1837 4),Z5490,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2613,Z6694,Z2613,Z2613⟩,⟨Z3596,(R (R Z7352 u64 64) u128 128),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3682,(R (R Z7422 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u4 Z982 4),Z4594,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5533,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u124 Z2697 124),Z6789,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨Z281,Z3875,Z7540,Z281⟩,⟨Z1176,(R (R Z5076 u86 86) u90 90),Z1176,Z1176⟩,⟨Z2030,Z5752,Z2030,Z2030⟩,⟨(R u117 Z2833 117),(R Z6937 u31 31),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z535,Z4200,(R (R Z7717 u64 64) u128 128),Z535⟩,⟨Z1394,(R Z5204 u90 90),Z1394,Z1394⟩,⟨Z2224,Z6114,Z2224,Z2224⟩,⟨(R u124 Z3093 124),Z7077,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u15 Z716 15),Z4361,(R (R (R Z7831 u47 47) u64 64) u128 128),(R u15 Z716 15)⟩,⟨(R u65 Z1700 65),(R Z5372 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z6470,Z2472,Z2472⟩,⟨Z3427,(R (R Z7237 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3721,(R Z7453 u31 31),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1023,Z4660,Z1023,Z1023⟩,⟨Z1947,Z5572,Z1947,Z1947⟩,⟨(R u53 Z2724 53),(R Z6836 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3958,Z7586,(R u4 Z335 4)⟩,⟨Z1218,(R Z5098 u86 86),Z1218,Z1218⟩,⟨Z2061,Z5841,Z2061,Z2061⟩,⟨Z2882,Z6976,Z2882,Z2882⟩⟩,⟨⟨(R u68 Z574 68),Z4245,(R (R Z7747 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1475,Z5251,Z1475,Z1475⟩,⟨(R u124 Z2274 124),Z6218,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3183,(R Z7128 u31 31),Z3183,Z3183⟩⟩,⟨⟨(R u65 Z840 65),Z4400,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1771,(R Z5414 u90 90),Z1771,Z1771⟩,⟨(R Z2501 u128 128),Z6538,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3531,Z7274,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3782,Z7474,(R u68 Z164 68)⟩,⟨Z1088,Z4692,Z1088,Z1088⟩,⟨Z1972,Z5673,Z1972,Z1972⟩,⟨(R u117 Z2748 117),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4141 u86 86),Z7637,(R u68 Z373 68)⟩,⟨(R Z1282 u90 90),(R Z5133 u86 86),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2082,Z5958,Z2082,Z2082⟩,⟨(R u57 Z2917 57),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4280 u90 90),(R (R (R Z7781 u31 31) u64 64) u128 128),(R u78 Z633 78)⟩,⟨Z1507,Z5302,Z1507,Z1507⟩,⟨(R (R u109 Z2346 109) u125 125),Z6322,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z7171 u47 47) u64 64) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R Z913 u86 86),Z4488,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1815,Z5453,Z1815,Z1815⟩,⟨Z2584,Z6638,Z2584,Z2584⟩,⟨Z3572,(R Z7298 u31 31),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3827,Z7504,(R u65 Z206 65)⟩,⟨(R Z1151 u31 31),Z4729,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2008,Z5703,Z2008,Z2008⟩,⟨(R u117 Z2782 117),Z6910,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4170 u86 86),(R Z7679 u47 47),(R u65 Z430 65)⟩,⟨(R Z1366 u31 31),(R Z5173 u86 86),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u42 Z2154 42),Z6042,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u57 Z2951 57),(R Z7034 u47 47),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4310 u90 90),Z7804,(R u78 Z692 78)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5335 u90 90),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u78 Z2394 78),Z6394,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3359,Z7195,Z3359,Z3359⟩⟩,⟨⟨Z950,Z4511,Z950,Z950⟩,⟨(R u68 Z1853 68),Z5495,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2635,(R (R Z6710 u64 64) u128 128),Z2635,Z2635⟩,⟨Z3616,(R (R Z7367 u31 31) u47 47),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3633,(R Z7385 u47 47),(R u1 Z18 1)⟩,⟨Z961,Z4529,Z961,Z961⟩,⟨(R u68 Z1862 68),Z5504,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2662,(R (R Z6730 u64 64) u128 128),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z214 65),Z3833,Z7514,(R u65 Z214 65)⟩,⟨Z1157,(R Z5059 u86 86),Z1157,Z1157⟩,⟨Z2014,Z5733,Z2014,Z2014⟩,⟨Z2806,(R (R Z6916 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R Z461 u14 14),(R Z4182 u86 86),(R (R Z7687 u64 64) u128 128),(R Z461 u14 14)⟩,⟨Z1372,(R Z5179 u86 86),Z1372,Z1372⟩,⟨(R u42 Z2161 42),Z6062,(R u42 Z2161 42),(R u42 Z2161 42)⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7042,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z697 78),Z4336,(R Z7812 u47 47),(R u78 Z697 78)⟩,⟨(R u32 (R Z1627 u31 31) 32),(R Z5354 u90 90),(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2433,Z6422,Z2433,Z2433⟩,⟨Z3380,Z7200,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z35,Z3691,(R Z7431 u47 47),Z35⟩,⟨(R u4 Z990 4),Z4608,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1928,Z5541,Z1928,Z1928⟩,⟨(R u124 Z2703 124),(R Z6797 u31 31),(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨Z297,Z3880,(R (R Z7551 u64 64) u128 128),Z297⟩,⟨Z1181,(R (R Z5083 u86 86) u90 90),Z1181,Z1181⟩,⟨Z2039,Z5801,Z2039,Z2039⟩,⟨(R u117 Z2844 117),(R Z6943 u47 47),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z545 u79 79),Z4212,(R (R (R Z7731 u47 47) u64 64) u128 128),(R Z545 u79 79)⟩,⟨(R Z1418 u60 60),Z5223,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2236 u123 123),Z6145,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R (R u124 (R Z3101 u123 123) 124) u128 128),Z7084,(R (R u124 (R Z3101 u123 123) 124) u128 128),(R (R u124 (R Z3101 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4373,Z7838,(R u32 (R u15 Z764 15) 32)⟩,⟨(R u42 Z1729 42),(R Z5398 u90 90),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6486,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3465,(R Z7254 u47 47),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3758,(R (R (R Z7460 u31 31) u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1038 53),Z4673,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1955,Z5579,Z1955,Z1955⟩,⟨(R u53 Z2734 53),(R Z6850 u31 31),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4122 u86 86),(R Z7598 u31 31),(R u4 Z346 4)⟩,⟨(R Z1233 u96 96),(R Z5106 u86 86),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2067,Z5848,Z2067,Z2067⟩,⟨Z2897,(R (R Z6991 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z586 68),(R Z4254 u90 90),(R Z7760 u47 47),(R u68 Z586 68)⟩,⟨Z1487,Z5264,Z1487,Z1487⟩,⟨(R Z2290 u106 106),Z6254,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3208 u125 125) u128 128),(R (R (R Z7144 u31 31) u64 64) u128 128),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z854 65),Z4408,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1787,Z5425,Z1787,Z1787⟩,⟨(R Z2506 u128 128),(R (R Z6565 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3539,(R Z7280 u47 47),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3789,(R (R Z7482 u64 64) u128 128),(R u68 Z169 68)⟩,⟨Z1098,Z4702,Z1098,Z1098⟩,⟨Z1977,Z5679,Z1977,Z1977⟩,⟨(R u53 Z2755 53),Z6887,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z387,(R Z4148 u86 86),(R Z7649 u47 47),Z387⟩,⟨Z1305,(R Z5141 u86 86),Z1305,Z1305⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5994 u31 31),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z2927 57),Z7016,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4291 u90 90),(R (R Z7788 u31 31) u47 47),(R u78 Z681 78)⟩,⟨Z1518,(R Z5315 u90 90),Z1518,Z1518⟩,⟨Z2362,Z6342,Z2362,Z2362⟩,⟨Z3323,Z7182,Z3323,Z3323⟩⟩,⟨⟨Z924,Z4494,Z924,Z924⟩,⟨(R u4 Z1825 4),Z5462,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2605,(R Z6662 u47 47),Z2605,Z2605⟩,⟨Z3585,(R Z7304 u47 47),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3649,(R Z7395 u47 47),(R u65 Z23 65)⟩,⟨Z968,Z4537,Z968,Z968⟩,⟨Z1871,Z5523,Z1871,Z1871⟩,⟨Z2667,(R Z6745 u47 47),Z2667,Z2667⟩⟩,⟨⟨Z228,Z3841,Z7523,Z228⟩,⟨Z1163,(R Z5066 u86 86),Z1163,Z1163⟩,⟨Z2023,Z5739,Z2023,Z2023⟩,⟨(R u53 Z2810 53),Z6924,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u15 Z499 15),(R Z4187 u86 86),(R (R Z7696 u64 64) u128 128),(R u15 Z499 15)⟩,⟨Z1379,(R Z5186 u86 86),Z1379,Z1379⟩,⟨(R Z2210 u47 47),Z6077,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3010 57),Z7053,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z701 78),Z4349,Z7819,(R u78 Z701 78)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5359 u90 90),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u109 Z2441 109),(R (R Z6446 u64 64) u128 128),(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3412,(R Z7218 u31 31),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3708,(R (R Z7443 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1006 68),Z4617,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1935,Z5557,Z1935,Z1935⟩,⟨(R u124 Z2707 124),Z6812,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨Z323,Z3884,(R (R Z7560 u64 64) u128 128),Z323⟩,⟨(R u32 Z1187 32),(R Z5088 u86 86),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2053,Z5806,Z2053,Z2053⟩,⟨(R u117 Z2848 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z555 4),Z4230,(R Z7736 u31 31),(R u4 Z555 4)⟩,⟨Z1447,Z5229,Z1447,Z1447⟩,⟨(R Z2241 u123 123),Z6162,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7093,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u32 Z777 32),Z4380,(R Z7843 u47 47),(R u32 Z777 32)⟩,⟨Z1750,(R Z5404 u90 90),Z1750,Z1750⟩,⟨Z2485,Z6494,Z2485,Z2485⟩,⟨Z3498,(R Z7260 u31 31),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3762,(R Z7465 u47 47),(R u4 Z154 4)⟩,⟨(R u117 Z1065 117),Z4678,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1964,Z5586,Z1964,Z1964⟩,⟨(R u117 Z2738 117),(R (R Z6862 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4128 u86 86) u90 90),(R (R Z7611 u64 64) u128 128),(R u4 Z353 4)⟩,⟨(R u57 Z1242 57),(R Z5111 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2073,Z5859,Z2073,Z2073⟩,⟨(R Z2906 u128 128),(R (R Z7000 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4265 u90 90),(R (R Z7765 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R Z1498 u125 125),Z5281,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u109 Z2328 109),Z6294,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7155 u47 47),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z882,Z4417,Z882,Z882⟩,⟨Z1797,Z5443,Z1797,Z1797⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6578 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3547,Z7288,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3801,(R (R Z7488 u64 64) u128 128),(R u68 Z173 68)⟩,⟨Z1102,Z4708,Z1102,Z1102⟩,⟨Z2000,Z5691,Z2000,Z2000⟩,⟨(R u53 Z2759 53),(R (R Z6900 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4162 u86 86),(R Z7656 u31 31),(R u65 Z415 65)⟩,⟨Z1311,(R Z5158 u86 86),Z1311,Z1311⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6010,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2933 121),Z7023,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4296 u90 90),(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),(R u78 Z685 78)⟩,⟨Z1592,(R Z5325 u90 90),Z1592,Z1592⟩,⟨(R u109 (R u78 Z2378 78) 109),Z6358,(R u109 (R u78 Z2378 78) 109),(R u109 (R u78 Z2378 78) 109)⟩,⟨Z3339,(R (R Z7187 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z935,Z4500,Z935,Z935⟩,⟨(R u4 Z1833 4),Z5479,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2609,Z6682,Z2609,Z2609⟩,⟨Z3593,Z7339,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3675,(R Z7402 u31 31),(R u65 Z27 65)⟩,⟨(R u4 Z976 4),Z4546,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5528,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R Z2692 u60 60),Z6779,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u78 Z263 78),Z3868,(R Z7535 u31 31),(R u78 Z263 78)⟩,⟨Z1169,(R Z5072 u86 86),Z1169,Z1169⟩,⟨Z2027,Z5746,Z2027,Z2027⟩,⟨(R u53 Z2820 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4192 u90 90),Z7708,(R u15 Z512 15)⟩,⟨(R Z1390 u123 123),(R Z5196 u90 90),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2219,Z6094,Z2219,Z2219⟩,⟨(R u57 Z3014 57),(R Z7073 u31 31),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4354,(R (R Z7826 u64 64) u128 128),(R u15 Z706 15)⟩,⟨(R u65 Z1692 65),(R Z5366 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2465,Z6462,Z2465,Z2465⟩,⟨Z3418,Z7231,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3716,Z7449,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1013 68),Z4652,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1942,Z5568,Z1942,Z1942⟩,⟨(R u53 Z2721 53),Z6825,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z332 u79 79),Z3907,(R (R Z7577 u64 64) u128 128),(R Z332 u79 79)⟩,⟨(R u32 Z1202 32),(R Z5095 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2058,Z5816,Z2058,Z2058⟩,⟨Z2878,(R (R Z6970 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u4 Z563 4),Z4237,Z7743,(R u4 Z563 4)⟩,⟨Z1472,Z5234,Z1472,Z1472⟩,⟨(R u42 Z2255 42),Z6194,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R Z3180 u64 64),Z7112,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z811,Z4396,(R (R (R Z7850 u47 47) u64 64) u128 128),Z811⟩,⟨(R Z1763 u106 106),(R Z5410 u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2493,Z6526,Z2493,Z2493⟩,⟨Z3527,Z7266,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3776,Z7470,(R u68 Z161 68)⟩,⟨Z1079,Z4688,Z1079,Z1079⟩,⟨Z1968,Z5659,Z1968,Z1968⟩,⟨(R u117 Z2744 117),(R (R Z6877 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4133 u86 86),(R (R Z7626 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u121 Z1277 121),(R Z5129 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2079,Z5868,Z2079,Z2079⟩,⟨(R Z2910 u128 128),(R Z7004 u31 31),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R (R Z624 u14 14) u45 45),(R Z4270 u90 90),(R (R Z7773 u31 31) u47 47),(R (R Z624 u14 14) u45 45)⟩,⟨(R u32 Z1502 32),Z5296,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R u109 Z2342 109) u125 125),Z6310,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3257,(R (R Z7166 u64 64) u128 128),Z3257,Z3257⟩⟩,⟨⟨Z889,Z4477,Z889,Z889⟩,⟨Z1808,Z5449,Z1808,Z1808⟩,⟨Z2576,(R (R Z6626 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3566,(R (R Z7292 u64 64) u128 128),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3809,Z7499,(R u1 Z180 1)⟩,⟨Z1135,Z4717,Z1135,Z1135⟩,⟨Z2004,Z5697,Z2004,Z2004⟩,⟨(R u53 Z2763 53),Z6907,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4167 u86 86),(R (R Z7666 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1349,(R Z5163 u86 86),Z1349,Z1349⟩,⟨(R u42 Z2147 42),(R (R Z6026 u64 64) u128 128),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u121 Z2944 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4306 u90 90),(R Z7800 u47 47),(R u78 Z689 78)⟩,⟨(R Z1601 u96 96),(R Z5331 u90 90),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2388,Z6377,Z2388,Z2388⟩,⟨Z3353,Z7192,Z3353,Z3353⟩⟩,⟨⟨Z942,Z4508,Z942,Z942⟩,⟨(R u4 Z1838 4),Z5492,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2621,(R (R Z6698 u64 64) u128 128),Z2621,Z2621⟩,⟨Z3613,(R Z7353 u31 31),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3683,(R Z7425 u31 31),(R u65 Z31 65)⟩,⟨(R u4 Z984 4),Z4596,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1913 117),Z5535,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2698,(R Z6790 u47 47),Z2698,Z2698⟩⟩,⟨⟨(R u15 Z289 15),Z3876,Z7541,(R u15 Z289 15)⟩,⟨Z1177,(R (R Z5077 u86 86) u90 90),Z1177,Z1177⟩,⟨Z2032,Z5796,Z2032,Z2032⟩,⟨(R u117 Z2834 117),Z6938,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z540 u79 79),Z4205,(R Z7720 u47 47),(R Z540 u79 79)⟩,⟨(R u32 Z1395 32),(R Z5206 u90 90),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2226,Z6122,Z2226,Z2226⟩,⟨(R u124 Z3094 124),Z7078,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4362,(R (R Z7832 u64 64) u128 128),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨Z1706,(R Z5386 u90 90),Z1706,Z1706⟩,⟨(R (R Z2475 u47 47) u64 64),Z6471,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3430,Z7243,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3722,(R Z7455 u31 31),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1027 53),Z4666,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1949,Z5573,Z1949,Z1949⟩,⟨(R u53 Z2725 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3966,(R (R Z7587 u64 64) u128 128),(R u4 Z339 4)⟩,⟨(R (R Z1229 u86 86) u96 96),(R Z5100 u86 86),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2062,Z5842,Z2062,Z2062⟩,⟨(R Z2883 u64 64),Z6978,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4246,(R (R Z7753 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1476,Z5254,Z1476,Z1476⟩,⟨(R u124 Z2276 124),(R Z6222 u47 47),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3184 u64 64),Z7129,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u65 Z843 65),Z4402,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1773,(R Z5417 u90 90),Z1773,Z1773⟩,⟨Z2502,Z6546,Z2502,Z2502⟩,⟨Z3533,(R Z7275 u47 47),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3783,Z7475,(R u68 Z165 68)⟩,⟨Z1090,Z4693,Z1090,Z1090⟩,⟨Z1973,Z5674,Z1973,Z1973⟩,⟨(R u117 Z2751 117),(R (R Z6883 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4142 u86 86),(R (R Z7642 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1299,(R Z5134 u86 86),Z1299,Z1299⟩,⟨Z2083,Z5970,Z2083,Z2083⟩,⟨(R u57 Z2918 57),Z7010,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u109 (R u78 Z634 78) 109),(R Z4286 u90 90),(R Z7782 u31 31),(R u109 (R u78 Z634 78) 109)⟩,⟨Z1509,Z5303,Z1509,Z1509⟩,⟨(R (R u109 Z2347 109) u125 125),Z6326,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨(R (R Z3263 u123 123) u125 125),Z7176,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R Z914 u90 90),Z4489,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1816,Z5457,Z1816,Z1816⟩,⟨Z2585,(R Z6642 u47 47),Z2585,Z2585⟩,⟨Z3574,Z7299,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3828,Z7506,(R u65 Z207 65)⟩,⟨(R Z1153 u31 31),Z4730,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2010,Z5704,Z2010,Z2010⟩,⟨(R u117 Z2784 117),Z6911,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4172 u86 86),(R (R Z7681 u64 64) u128 128),(R u65 Z431 65)⟩,⟨(R Z1367 u31 31),(R Z5174 u86 86),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u42 Z2155 42),Z6046,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4312 u90 90),(R Z7805 u47 47),(R u78 Z693 78)⟩,⟨(R u32 Z1617 32),(R Z5336 u90 90),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u109 Z2428 109),(R (R Z6398 u64 64) u128 128),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3372,Z7196,Z3372,Z3372⟩⟩,⟨⟨Z952,Z4512,Z952,Z952⟩,⟨(R u68 Z1854 68),Z5497,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2639,Z6716,Z2639,Z2639⟩,⟨Z3617,(R (R (R Z7369 u31 31) u64 64) u128 128),Z3617,Z3617⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40651 ok40651)
