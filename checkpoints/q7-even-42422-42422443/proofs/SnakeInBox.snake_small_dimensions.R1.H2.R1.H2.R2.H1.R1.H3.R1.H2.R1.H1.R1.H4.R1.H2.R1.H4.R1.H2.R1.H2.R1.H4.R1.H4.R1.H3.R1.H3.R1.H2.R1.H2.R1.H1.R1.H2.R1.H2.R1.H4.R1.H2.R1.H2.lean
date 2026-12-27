import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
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
private def s31111 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408241) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 1080977167783411758) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 1022407284762116108) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718439) (lf 1153025968546758682) (lf 17114718439) (lf 17114718439))) (node (node (lf 1646737) (lf 100064618512438) (lf 1646737) (lf 1646737)) (node (lf 3691405331) (lf 9371972910223507357750) (lf 3691405331) (lf 3691405331)) (node (lf 14430134419) (lf 1022418281220735008) (lf 14430134419) (lf 14430134419)) (node (lf 17181884600) (lf 855780693203468336) (lf 17181884600) (lf 17181884600))) (node (node (lf 12013756563) (lf 1144026464598868044) (lf 12013756563) (lf 12013756563)) (node (lf 105016045559963) (lf 981896874993287244) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101255887) (lf 124807187071036) (lf 15101255887) (lf 15101255887)) (lf 3244303)) (node (node (lf 12684894357) (lf 1144037459110920197) (lf 12684894357) (lf 12684894357)) (node (lf 1026930679425286276) (lf 1026943867054456916) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243881) (lf 7674638246268285353998) (lf 62129454243881) (lf 62129454243881)) (lf 3522881))) (node (node (node (lf 1597575) (lf 3473789) (lf 1597575) (lf 1597575)) (node (lf 12416524453) (lf 1026943867054456878) (lf 12416524453) (lf 12416524453)) (node (lf 16040730831) (lf 1022408384407977998) (lf 16040730831) (lf 16040730831)) (node (lf 1085498367919390896) (lf 7674701306558673305632) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7453250302387237781643) (lf 918836587625283642) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12685090981) (lf 927843783457488954) (lf 12685090981) (lf 12685090981)) (node (lf 12618104419007622332438) (lf 1022425978070679588) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1153060609606910140) (lf 1153024871048380472) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14429642899) (lf 123154362794068) (lf 14429642899) (lf 14429642899)) (node (lf 4228341815) (lf 8486484170782192386124) (lf 4228341815) (lf 4228341815)) (node (lf 6510288929) (lf 140752723689542) (lf 6510288929) (lf 6510288929)) (lf 3195163)) (node (node (lf 12819112079) (lf 1080990361923141637) (lf 12819112079) (lf 12819112079)) (node (lf 8486466157489704943750) (lf 8486511197877514797142) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1007659) (lf 6493974571253223391252) (lf 1007659) (lf 1007659)) (lf 3440975))) (node (node (node (lf 1613957) (lf 100059182383109) (lf 1613957) (lf 1613957)) (node (lf 7315169293) (lf 9371783759039157452854) (lf 7315169293) (lf 7315169293)) (node (lf 53331750395921) (lf 1022418280415428628) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023635) (lf 1153024869706203172) (lf 2023635) (lf 2023635))) (node (node (lf 1187857) (lf 1080966174076698682) (lf 1187857) (lf 1187857)) (node (lf 34638307581975) (lf 8043744288718243676218) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603545) (lf 1022418282294476848) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249067249) (lf 7969876249829001691198) (lf 17249067249) (lf 17249067249))) (node (node (lf 12416393367) (lf 139647037456468) (lf 12416393367) (lf 12416393367)) (node (lf 4228325425) (lf 981897974504915022) (lf 4228325425) (lf 4228325425)) (node (lf 811075) (lf 7674566187574735667212) (lf 811075) (lf 811075)) (lf 3260711)) (node (node (lf 1297089471455625232) (lf 1144052852743716988) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14564270277) (lf 9371972930014716657754) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023323630321834) (lf 1153030366190682132) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3211609))) (node (node (node (lf 598033) (lf 125351036829701) (lf 598033) (lf 598033)) (node (lf 401455) (lf 1144014369366638646) (lf 401455) (lf 401455)) (node (lf 132506252353741) (lf 1022431474689376278) (lf 132506252353741) (lf 132506252353741)) (node (lf 7986667575) (lf 1153030367398641702) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456909) (lf 981896874993221639) (lf 11879456909) (lf 11879456909)) (node (lf 3825655849) (lf 9371954898024021098554) (lf 3825655849) (lf 3825655849)) (node (lf 12765696388194831515674) (lf 846777891659677752) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3547567)) (node (node (lf 1794203) (lf 1135026961187028997) (lf 1794203) (lf 1794203)) (node (lf 13624729795) (lf 9298185947122674466894) (lf 13624729795) (lf 13624729795)) (node (lf 129757741858980) (lf 1153029266142167052) (lf 129757741858980) (lf 129757741858980)) (lf 3522871)) (node (node (lf 15369314469) (lf 102260219002926) (lf 15369314469) (lf 15369314469)) (node (lf 14698537163) (lf 8855473108646722584676) (lf 14698537163) (lf 14698537163)) (node (lf 15906676941) (lf 7010609507207108591638) (lf 15906676941) (lf 15906676941)) (lf 3408231)))) (node (node (node (node (lf 286731) (lf 3359091) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 125351037141038) (lf 3825541159) (lf 3825541159)) (node (lf 1062963875027697804) (lf 846753702403866636) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13577312605488510992464) (lf 7010555469509138186272) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7379454317793767374980) (lf 1008906381149601846) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1532083) (lf 9372026953419035902006) (lf 1532083) (lf 1532083)) (node (lf 5704933445) (lf 1022424878290599968) (lf 5704933445) (lf 5704933445)) (node (lf 1024123) (lf 1153029268558086192) (lf 1024123) (lf 1024123))) (node (node (lf 1243006692703223812) (lf 1026933971449659397) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9224218816401005428890) (lf 1080976068271833164) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2089185) (lf 1022424880303865918) (lf 2089185) (lf 2089185)) (lf 3195157)) (node (node (lf 87971266199692) (lf 1035953267681312868) (lf 87971266199692) (lf 87971266199692)) (node (lf 47834058006599) (lf 1144037459110920276) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807456308923179341512744) (lf 7305757407988951777294) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195205))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 352291) (lf 1144037459110920238) (lf 352291) (lf 352291)) (node (lf 13893165199) (lf 1022424877082640398) (lf 13893165199) (lf 13893165199)) (node (lf 974965) (lf 891800694129475616) (lf 974965) (lf 974965))) (node (node (lf 9731940491) (lf 102260219002885) (lf 9731940491) (lf 9731940491)) (node (lf 103366442500260) (lf 8412643141396086767674) (lf 103366442500260) (lf 103366442500260)) (node (lf 16577667287) (lf 140752723410980) (lf 16577667287) (lf 16577667287)) (node (lf 1720444884832141422) (lf 7674728341350577111096) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1677910037) (lf 125353386082388) (lf 1677910037) (lf 1677910037)) (node (lf 8523341879) (lf 8412724216084984234060) (lf 8523341879) (lf 8523341879)) (node (lf 15101272273) (lf 124809066119256) (lf 15101272273) (lf 15101272273)) (lf 3211553)) (node (node (lf 1269911) (lf 1135033558256893959) (lf 1269911) (lf 1269911)) (node (lf 5973286983) (lf 8486529212276024311894) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 6936768486617095995412) (lf 1941731) (lf 1941731)) (lf 3211601))) (node (node (node (lf 319495) (lf 102263507337262) (lf 319495) (lf 319495)) (node (lf 11068532865974057385996) (lf 8265060179407863906358) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 101553310987325458780586000) (lf 1022431474555158548) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1859763) (lf 792724800862027814) (lf 1859763) (lf 1859763))) (node (node (lf 5435957263) (lf 1135009369000722439) (lf 5435957263) (lf 5435957263)) (node (lf 105015777091735) (lf 8855401027962940342330) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691760790363645214744) (lf 1022421580829409328) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17248952545) (lf 1153040264614051902) (lf 17248952545) (lf 17248952545))) (node (node (lf 14563877013) (lf 1135024762768031830) (lf 14563877013) (lf 14563877013)) (node (lf 4094107681) (lf 1135020364117213262) (lf 4094107681) (lf 4094107681)) (node (lf 1859779) (lf 6789194529629104635916) (lf 1859779) (lf 1859779)) (lf 3440941)) (node (node (lf 15100813457) (lf 918834384642424878) (lf 15100813457) (lf 15100813457)) (node (lf 5302231115) (lf 9372026973210245202010) (lf 5302231115) (lf 5302231115)) (node (lf 7584194637) (lf 7969714098252183502870) (lf 7584194637) (lf 7584194637)) (lf 3342681))) (node (node (node (lf 79791760605869320014184452) (lf 131950321729582) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 7583703087) (lf 8265123229802647207990) (lf 7583703087) (lf 7583703087)) (node (lf 132506252353681) (lf 1022407285701640218) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023607) (lf 828759095439196208) (lf 2023607) (lf 2023607))) (node (node (lf 14027202705) (lf 1026932871938015237) (lf 14027202705) (lf 14027202705)) (node (lf 12416639145) (lf 9298194943326812946490) (lf 12416639145) (lf 12416639145)) (node (lf 6510305365) (lf 1022431476971077688) (lf 6510305365) (lf 6510305365)) (lf 3227913)) (node (node (lf 12550627475) (lf 1144034160575987717) (lf 12550627475) (lf 12550627475)) (node (lf 55530505183301) (lf 9372081009808703979598) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273252903) (lf 6493929531958414721038) (lf 57731273252903) (lf 57731273252903)) (lf 3277113)) (node (node (lf 56628003282983) (lf 1080966172666970158) (lf 56628003282983) (lf 56628003282983)) (node (lf 5436448843) (lf 9372026978707803340900) (lf 5436448843) (lf 5436448843)) (node (lf 8523751535) (lf 1153030366324899862) (lf 8523751535) (lf 8523751535)) (lf 3178857)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046766629) (lf 1035945568885194798) (lf 7046766629) (lf 7046766629)) (node (lf 44535523139599) (lf 1022431474018287628) (lf 44535523139599) (lf 44535523139599)) (node (lf 141303419363505) (lf 1153018272367902752) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 5033271307) (lf 1080963975053443126) (lf 5033271307) (lf 5033271307)) (node (lf 12282388643) (lf 7896125300132025040954) (lf 12282388643) (lf 12282388643)) (node (lf 48933972254741) (lf 124805308022816) (lf 48933972254741) (lf 48933972254741)) (node (lf 2072827) (lf 7969930285327948841008) (lf 2072827) (lf 2072827))) (node (node (lf 1253525) (lf 1080977169327194190) (lf 1253525) (lf 1253525)) (node (lf 8389107771) (lf 8265105227498765598796) (lf 8389107771) (lf 8389107771)) (node (lf 2089179) (lf 1022425980218163268) (lf 2089179) (lf 2089179)) (lf 3326229)) (node (node (lf 103364831641740) (lf 1135032458745249797) (lf 103364831641740) (lf 103364831641740)) (node (lf 98530627489893313900199942) (lf 1135033558256894036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909421) (lf 1153029266276384782) (lf 909421) (lf 909421)) (lf 3342661))) (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (node (lf 12550758563) (lf 1135039055815114798) (lf 12550758563) (lf 12550758563)) (node (lf 53331750412365) (lf 124804100063246) (lf 53331750412365) (lf 53331750412365)) (node (lf 974947) (lf 1153035864554209312) (lf 974947) (lf 974947))) (node (node (lf 1171471) (lf 963872583899070522) (lf 1171471) (lf 1171471)) (node (lf 103366442385556) (lf 963872580610719802) (lf 103366442385556) (lf 103366442385556)) (node (lf 14430134423) (lf 1022420480646676518) (lf 14430134423) (lf 14430134423)) (node (lf 14093884496544902529086) (lf 7969849227131725791292) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214797333) (lf 131950321729620) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705583) (lf 9371954907919625748556) (lf 69823216705583) (lf 69823216705583)) (node (lf 15101206689) (lf 7674485122781442850828) (lf 15101206689) (lf 15101206689)) (lf 3326241)) (node (node (lf 12819030159) (lf 1144040757645852679) (lf 12819030159) (lf 12819030159)) (node (lf 7047028805) (lf 9298239994716249522262) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 7969786154746709934100) (lf 1958115) (lf 1958115)) (lf 3424597))) (node (node (node (lf 1368199) (lf 8926167086) (lf 1368199) (lf 1368199)) (node (lf 26941189316623) (lf 9371864823832450269238) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573325) (lf 1022408384944848918) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389566549) (lf 7010609516003201613862) (lf 8389566549) (lf 8389566549))) (node (node (lf 3288604689) (lf 927853682484691020) (lf 3288604689) (lf 3288604689)) (node (lf 135801968320663) (lf 8486484160886587736122) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384969) (lf 1022431476434206768) (lf 14564384969) (lf 14564384969)) (node (lf 3195139) (lf 1153030369411907652) (lf 3195139) (lf 3195139))) (node (node (lf 1269787) (lf 1026940568519524357) (lf 1269787) (lf 1269787)) (node (lf 1441185969646010400) (lf 8265123242996786741326) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 57731139018789) (lf 7674638245168773726220) (lf 57731139018789) (lf 57731139018789)) (lf 3359023)) (node (node (lf 11208532131) (lf 981884780365135918) (lf 11208532131) (lf 11208532131)) (node (lf 5302214723) (lf 9298185957018279116896) (lf 5302214723) (lf 5302214723)) (node (lf 893029) (lf 6936768487716607623190) (lf 893029) (lf 893029)) (lf 3318163))) (node (node (node (lf 1384583) (lf 138547525812270) (lf 1384583) (lf 1384583)) (node (lf 16107577512) (lf 8412724203990356328502) (lf 16107577512) (lf 16107577512)) (node (lf 8855446076609906933904) (lf 1022421579353014298) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16577781975) (lf 7305757426680649449520) (lf 16577781975) (lf 16577781975))) (node (node (lf 1812127763) (lf 1035940073541779532) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 9372080998813587701818) (lf 1531963) (lf 1531963)) (node (lf 8389353557) (lf 882808887701962812) (lf 8389353557) (lf 8389353557)) (lf 3178765)) (node (node (lf 14698373275) (lf 1035951066443415557) (lf 14698373275) (lf 14698373275)) (node (lf 97926681079912863791333380) (lf 1135024762163740756) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805189808295) (lf 6493974567954688507918) (lf 135805189808295) (lf 135805189808295)) (lf 3440955)) (node (node (lf 88859811084653856798556166) (lf 963882476215304238) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436448837) (lf 9372081023002843512934) (lf 5436448837) (lf 5436448837)) (node (lf 7449927759) (lf 6936768489915630878746) (lf 7449927759) (lf 7449927759)) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 1026940568519524398) (lf 11342766245) (lf 11342766245)) (node (lf 12322920481182758551622) (lf 1022398488803180558) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507057660081) (lf 7674692299359418548256) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403029131) (lf 1135007170716205110) (lf 10403029131) (lf 10403029131)) (node (lf 12685090995) (lf 8486421110491804434490) (lf 12685090995) (lf 12685090995)) (node (lf 48934106488855) (lf 1022418281489170468) (lf 48934106488855) (lf 48934106488855)) (node (lf 2072701) (lf 7010609525898806263864) (lf 2072701) (lf 2072701))) (node (node (lf 84023517546404981246148614) (lf 1144027564110495822) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 16980091067) (lf 9298122895628379537484) (lf 16980091067) (lf 16980091067)) (node (lf 2089167) (lf 140752723673156) (lf 2089167) (lf 2089167)) (lf 3277079)) (node (node (lf 1319067) (lf 1144039658134208517) (lf 1319067) (lf 1319067)) (node (lf 7896134315035445444742) (lf 1144052852273938516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909411) (lf 140747018665998) (lf 909411) (lf 909411)) (lf 3260743))) (node (node (node (lf 565253) (lf 126452897726469) (lf 565253) (lf 565253)) (node (lf 4094042149) (lf 837769591886659638) (lf 4094042149) (lf 4094042149)) (node (lf 62128917192783) (lf 1022401787740766228) (lf 62128917192783) (lf 62128917192783)) (node (lf 679987) (lf 6936768495413189017636) (lf 679987) (lf 679987))) (node (node (lf 9961593105863866925062) (lf 1026922978548154426) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 34638441930791) (lf 1035930175722389562) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804116066455) (lf 1022431475763118118) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114718399) (lf 7969930291925018607676) (lf 17114718399) (lf 17114718399))) (node (node (lf 5972959257) (lf 138546787287047) (lf 5972959257) (lf 5972959257)) (node (lf 17114325175) (lf 9298194953222417596492) (lf 17114325175) (lf 17114325175)) (node (lf 141302345441441) (lf 6493920523659648335884) (lf 141302345441441) (lf 141302345441441)) (lf 3309861)) (node (node (lf 855771900466610318) (lf 1135039056553410672) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 13490512069) (lf 8855446081551400173658) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 1153024868632461332) (lf 1859787) (lf 1859787)) (lf 3424599))) (node (node (node (lf 204805) (lf 119855693643822) (lf 204805) (lf 204805)) (node (lf 91277957943850287122169894) (lf 1008906378532257846) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132506252353743) (lf 846759199962005526) (lf 132506252353743) (lf 132506252353743)) (node (lf 8523800663) (lf 7231979452087373643814) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715087) (lf 963882476215304197) (lf 10805715087) (lf 10805715087)) (node (lf 9076626847213796245654) (lf 8412724206189379584058) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008925627905540248) (lf 140749300326448) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3416479) (lf 936857581124190278) (lf 3416479) (lf 3416479))) (node (node (lf 1270064576834265098) (lf 1035947769988956250) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 97322144410151951708749891) (lf 8855446074954330406990) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076773038304280612) (lf 7674674273965792755724) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522863)) (node (node (lf 1351717) (lf 1135007169977434158) (lf 1351717) (lf 1351717)) (node (lf 13893214411) (lf 9371981940512506298464) (lf 13893214411) (lf 13893214411)) (node (lf 16175177957) (lf 792716004769005590) (lf 16175177957) (lf 16175177957)) (lf 3424613))) (node (node (node (lf 1384581) (lf 837769595309211702) (lf 1384581) (lf 1384581)) (node (lf 131953274978448) (lf 9371954895824997842998) (lf 131953274978448) (lf 131953274978448)) (node (lf 6107603027) (lf 124804905369626) (lf 6107603027) (lf 6107603027)) (node (lf 17249001657) (lf 1153024870511509552) (lf 17249001657) (lf 17249001657))) (node (node (lf 14161191059) (lf 1135019265209892940) (lf 14161191059) (lf 14161191059)) (node (lf 94905178124558541550665754) (lf 8265069198701746569292) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8389402701) (lf 936852083230507068) (lf 8389402701) (lf 8389402701)) (lf 3293453)) (node (node (lf 10403094669) (lf 1135030259721961477) (lf 10403094669) (lf 10403094669)) (node (lf 125907840311491) (lf 1035947767908483156) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108012517094375590) (lf 1153011674090078222) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3350935)) (node (node (lf 819747502366670982) (lf 981897974504865838) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100344827885064449117683724) (lf 1022398488668962828) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7449731119) (lf 792718203792261146) (lf 7449731119) (lf 7449731119)) (lf 3457387))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 1135020364117164078) (lf 1384489) (lf 1384489)) (node (lf 1062963875027697860) (lf 1022408384273760268) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16040911055) (lf 1153030366593335322) (lf 16040911055) (lf 16040911055))) (node (node (lf 1384601) (lf 981884783251111990) (lf 1384601) (lf 1384601)) (node (lf 3959840803) (lf 9298194941127789690934) (lf 3959840803) (lf 3959840803)) (node (lf 14698569923) (lf 846764697520144416) (lf 14698569923) (lf 14698569923)) (node (lf 140753998905528) (lf 1153025970023153712) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 14161240211) (lf 113258758045774) (lf 14161240211) (lf 14161240211)) (node (lf 9224227824150620029098) (lf 1008918473160163404) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843415) (lf 140750105632828) (lf 1843415) (lf 1843415)) (lf 3260687)) (node (node (lf 12684894349) (lf 1144037459580928096) (lf 12684894349) (lf 12684894349)) (node (lf 1026932878448541828) (lf 1035951066443415636) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129454227529) (lf 1153018271159943182) (lf 62129454227529) (lf 62129454227529)) (lf 3547567))) (node (node (node (lf 1204363) (lf 3506557) (lf 1204363) (lf 1204363)) (node (lf 12416589993) (lf 1035951066443415598) (lf 12416589993) (lf 12416589993)) (node (lf 14027448463) (lf 1022413881966198798) (lf 14027448463) (lf 14027448463)) (node (lf 9445818464107209818288) (lf 1153025968949411872) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1155085) (lf 927843783054671877) (lf 1155085) (lf 1155085)) (node (lf 12685090965) (lf 7896134307331279798330) (lf 12685090965) (lf 12685090965)) (node (lf 14564384979) (lf 1022431475628900388) (lf 14564384979) (lf 14564384979)) (node (lf 140754468946108) (lf 7674701319752812838968) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14429905047) (lf 125351037140997) (lf 14429905047) (lf 14429905047)) (node (lf 4228341807) (lf 8855419052257054507084) (lf 4228341807) (lf 4228341807)) (node (lf 6510223393) (lf 1022435876628267088) (lf 6510223393) (lf 6510223393)) (lf 3244315)) (node (node (lf 1319055) (lf 1080990363466727526) (lf 1319055) (lf 1319055)) (node (lf 1646665) (lf 8855446079352376918102) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 6789122476433113088020) (lf 614443) (lf 614443)) (lf 3457359))) (node (node (node (lf 1105927) (lf 100064484048942) (lf 1105927) (lf 1105927)) (node (lf 11068316686594471133196) (lf 918834385179476022) (lf 11068316686594471133196) (lf 11068316686594471133196)) (node (lf 62127843418129) (lf 846758100450377748) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023603) (lf 6789194543922755797030) (lf 2023603) (lf 2023603))) (node (node (lf 1140973581) (lf 1080966174210916410) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407855654) (lf 8265105217603160948794) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332287348809) (lf 846773493613166640) (lf 53332287348809) (lf 53332287348809)) (node (lf 17249067233) (lf 1153029269497610302) (lf 17249067233) (lf 17249067233))) (node (node (lf 14563877015) (lf 981902375571374166) (lf 14563877015) (lf 14563877015)) (node (lf 4228325409) (lf 1008919572671791182) (lf 4228325409) (lf 4228325409)) (node (lf 811043) (lf 7010501415318493364236) (lf 811043) (lf 811043)) (lf 3309863)) (node (node (lf 1319065) (lf 1144052852273938439) (lf 1319065) (lf 1319065)) (node (lf 14564335817) (lf 8855473103149164445786) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 6493974572352735019030) (lf 1941613) (lf 1941613)) (lf 3227993))) (node (node (node (lf 335897) (lf 125353251864622) (lf 335897) (lf 335897)) (node (lf 3288719377) (lf 8265105215404137693238) (lf 3288719377) (lf 3288719377)) (node (lf 123709085556881) (lf 1022435872735952918) (lf 123709085556881) (lf 123709085556881)) (node (lf 2089207) (lf 1153035864956862502) (lf 2089207) (lf 2089207))) (node (node (lf 14026940557) (lf 981896878013235276) (lf 14026940557) (lf 14026940557)) (node (lf 3825655833) (lf 9298185936127558189114) (lf 3825655833) (lf 3825655833)) (node (lf 14698569931) (lf 1022420481854636088) (lf 14698569931) (lf 14698569931)) (lf 3383707)) (node (node (lf 12550627475) (lf 1135026961791287386) (lf 12550627475) (lf 12550627475)) (node (lf 14161600707) (lf 8855473096552094679118) (lf 14161600707) (lf 14161600707)) (node (lf 125909249589412) (lf 1153035863212032012) (lf 125909249589412) (lf 125909249589412)) (lf 3178809)) (node (node (lf 1026913085091496068) (lf 963872580610506798) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14698504387) (lf 9298194966416557129828) (lf 14698504387) (lf 14698504387)) (node (lf 16980484301) (lf 7969840199041750106134) (lf 16980484301) (lf 16980484301)) (lf 3424615)))) (node (node (node (node (lf 548875) (lf 3391859) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 131948912214062) (lf 7046766631) (lf 7046766631)) (node (lf 1062962225558880396) (lf 1022421578413490188) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13577312605488510992432) (lf 7674638256163890004000) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1006739467) (lf 1026920779524898870) (lf 1006739467) (lf 1006739467)) (node (lf 1466531) (lf 9372080996614564446262) (lf 1466531) (lf 1466531)) (node (lf 5973385285) (lf 1022425977802244128) (lf 5973385285) (lf 5973385285)) (node (lf 1040507) (lf 7674737344151785357360) (lf 1040507) (lf 1040507))) (node (node (lf 10182981044251920580612) (lf 1026933973798649934) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227823600260169882) (lf 1135019264605585484) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14698602703) (lf 1022431477373730878) (lf 14698602703) (lf 14698602703)) (lf 3227925)) (node (node (lf 103364831690900) (lf 1080989262411497477) (lf 103364831690900) (lf 103364831690900)) (node (lf 56630687899719) (lf 1135032458745249876) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282128667113555558440) (lf 7969840194643703595022) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3227973))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 483371) (lf 1135032458745249838) (lf 483371) (lf 483371)) (node (lf 8781587041621250719886) (lf 1022425976594284558) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958563) (lf 1153030366995988512) (lf 958563) (lf 958563))) (node (node (lf 13758472331) (lf 102263507550266) (lf 13758472331) (lf 13758472331)) (node (lf 103366442500244) (lf 8486430117691059191866) (lf 103366442500244) (lf 103366442500244)) (node (lf 14564384919) (lf 1022413883576811558) (lf 14564384919) (lf 14564384919)) (node (lf 14093884496544902529086) (lf 7969930289725995352120) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 2214797335) (lf 126450682986501) (lf 2214797335) (lf 2214797335)) (node (lf 8523341871) (lf 8486511192379956658252) (lf 8523341871) (lf 8523341871)) (node (lf 17248821465) (lf 140752723837016) (lf 17248821465) (lf 17248821465)) (lf 3244321)) (node (node (lf 12819062927) (lf 1135033558995271782) (lf 12819062927) (lf 12819062927)) (node (lf 7047028807) (lf 9298185951520720978006) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 7010555462912068419604) (lf 2056429) (lf 2056429)) (lf 3244369))) (node (node (node (lf 581639) (lf 102263641554990) (lf 581639) (lf 581639)) (node (lf 11068532865973654683660) (lf 8412634131997808754742) (lf 11068532865973654683660) (lf 11068532865973654683660)) (node (lf 101553901283135817486237712) (lf 1022435872601735188) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1728691) (lf 1153018272770555942) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 1135009369739460666) (lf 2214731789) (lf 2214731789)) (node (lf 101717107859607) (lf 9298122885732774887482) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438467608) (lf 1022424879364341808) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1157564759124345056) (lf 140750239891518) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 12416458905) (lf 1135024762163740679) (lf 12416458905) (lf 12416458905)) (node (lf 4094042145) (lf 1144027563506171982) (lf 4094042145) (lf 4094042145)) (node (lf 1859747) (lf 6936768482219049484300) (lf 1859747) (lf 1859747)) (lf 3457325)) (node (node (lf 1335331) (lf 927841584031383598) (lf 1335331) (lf 1335331)) (node (lf 5167996995) (lf 9372081016405773746266) (lf 5167996995) (lf 5167996995)) (node (lf 925805) (lf 720658410730946582) (lf 925805) (lf 925805)) (lf 3391835))) (node (node (node (lf 1106053) (lf 131950455947310) (lf 1106053) (lf 1106053)) (node (lf 401425) (lf 8855419040162426601526) (lf 401425) (lf 401425)) (node (lf 8855446076609906966728) (lf 1022413882771505178) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114783975) (lf 1153022671488221232) (lf 17114783975) (lf 17114783975))) (node (node (lf 1204243) (lf 1026932874152804428) (lf 1204243) (lf 1204243)) (node (lf 12416639129) (lf 9371981919621785370682) (lf 12416639129) (lf 12416639129)) (node (lf 6510305357) (lf 124806918635576) (lf 6510305357) (lf 6510305357)) (lf 3260681)) (node (node (lf 14698111123) (lf 1144034160575987719) (lf 14698111123) (lf 14698111123)) (node (lf 55531042054213) (lf 981902372551442516) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 7305586271203111387150) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309881)) (node (node (lf 30239724199971) (lf 1135009369000722478) (lf 30239724199971) (lf 30239724199971)) (node (lf 44535388921869) (lf 9372081021903331885156) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211023) (lf 1153035863883120662) (lf 7584211023) (lf 7584211023)) (lf 3211625)))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 1138821) (lf 1138821)) (node (lf 3825606697) (lf 1080981565829988398) (lf 3825606697) (lf 3825606697)) (node (lf 44535523106831) (lf 1022435872064864268) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507191877809) (lf 7674674284960909033504) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812062219) (lf 1080963975187660854) (lf 1812062219) (lf 1812062219)) (node (lf 12282388627) (lf 8043699252721969889338) (lf 12282388627) (lf 12282388627)) (node (lf 5704818709) (lf 140752723378208) (lf 5704818709) (lf 5704818709)) (node (lf 2089211) (lf 1153035865627951152) (lf 2089211) (lf 2089211))) (node (node (lf 1237015) (lf 1135020364117164037) (lf 1237015) (lf 1237015)) (node (lf 8389107771) (lf 8412679180088710447180) (lf 8389107771) (lf 8389107771)) (node (lf 17114521807) (lf 1022431477776384068) (lf 17114521807) (lf 17114521807)) (lf 3162391)) (node (node (lf 10805797015) (lf 1135032459349426276) (lf 10805797015) (lf 10805797015)) (node (lf 98531217785703672605851654) (lf 1144040757645852756) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893027) (lf 1153030365788028942) (lf 893027) (lf 893027)) (lf 3162439))) (node (node (node (lf 106501) (lf 3539327) (lf 106501) (lf 106501)) (node (lf 12550758539) (lf 1144046255204073518) (lf 12550758539) (lf 12550758539)) (node (lf 62127843434573) (lf 140752723230734) (lf 62127843434573) (lf 62127843434573)) (node (lf 974931) (lf 140748226625568) (lf 974931) (lf 974931))) (node (node (lf 43433863553039) (lf 981886982408585274) (lf 43433863553039) (lf 43433863553039)) (node (lf 1499191) (lf 981886979388637242) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 1022421580158320678) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249067255) (lf 1153025970828460092) (lf 17249067255) (lf 17249067255))) (node (node (lf 3825410069) (lf 131950455947348) (lf 3825410069) (lf 3825410069)) (node (lf 69823216672815) (lf 8855464088253328293964) (lf 69823216672815) (lf 69823216672815)) (node (lf 17248821409) (lf 1152999579327774732) (lf 17248821409) (lf 17248821409)) (lf 3178789)) (node (node (lf 1237135) (lf 1144040758250029158) (lf 1237135) (lf 1237135)) (node (lf 5973352521) (lf 9372081014206750490710) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 792714905257377812) (lf 2056431) (lf 2056431)) (lf 3473749))) (node (node (node (lf 1630343) (lf 9060384814) (lf 1630343) (lf 1630343)) (node (lf 34637904994319) (lf 8855364996966898057270) (lf 34637904994319) (lf 34637904994319)) (node (lf 132505178595533) (lf 792716004433461270) (lf 132505178595533) (lf 132505178595533)) (node (lf 7852564565) (lf 7305757421183091310630) (lf 7852564565) (lf 7852564565))) (node (node (lf 5436088337) (lf 112155823800325) (lf 5436088337) (lf 5436088337)) (node (lf 7010591510958326464662) (lf 8855419042361449857082) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384921) (lf 936845487771353136) (lf 14564384921) (lf 14564384921)) (node (lf 3227907) (lf 936856481612562500) (lf 3227907) (lf 3227907))) (node (node (lf 1270046982567772170) (lf 1026940570734198874) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1441185969645944864) (lf 8855419053356566134862) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 64328745918533) (lf 1153018271025725452) (lf 64328745918533) (lf 64328745918533)) (lf 3408175)) (node (node (lf 11476967587) (lf 1008906378532012078) (lf 11476967587) (lf 11476967587)) (node (lf 6107553867) (lf 9371972933313251541088) (lf 6107553867) (lf 6107553867)) (node (lf 8389501005) (lf 7010555464011580047382) (lf 8389501005) (lf 8389501005)) (lf 3490145))) (node (node (node (lf 1646727) (lf 139646903238702) (lf 1646727) (lf 1646727)) (node (lf 131953274978448) (lf 8486511180285328752694) (lf 131953274978448) (lf 131953274978448)) (node (lf 8855446076609772716176) (lf 1022424877887946778) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16577781943) (lf 7674692308155511570480) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 1080976068271767557) (lf 10134659219) (lf 10134659219)) (node (lf 34638710399003) (lf 927853679062138956) (lf 34638710399003) (lf 34638710399003)) (node (lf 8389353549) (lf 1022424880169648188) (lf 8389353549) (lf 8389353549)) (lf 3195149)) (node (node (lf 10805797013) (lf 1035951068523839584) (lf 10805797013) (lf 10805797013)) (node (lf 97926681115941660810297348) (lf 1144031961552699476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1108016365720846534) (lf 7674566188674247294990) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3473723)) (node (node (lf 88859811120682653817520134) (lf 981896874993221678) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388872717) (lf 9372081028500401651824) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449927727) (lf 7010555466210603302938) (lf 7449927727) (lf 7449927727)) (lf 3342697)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 11879653543) (lf 1080983764853276718) (lf 11879653543) (lf 11879653543)) (node (lf 12322920480632667160590) (lf 1022399588314824718) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 141303419117745) (lf 7969840204539308245024) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11476770955) (lf 1144014369836744758) (lf 11476770955) (lf 11476770955)) (node (lf 12416606373) (lf 8855355991966666555450) (lf 12416606373) (lf 12416606373)) (node (lf 12618104419557713788998) (lf 846766896543399972) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 14020088513050675347516) (lf 7305757431078695960632) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10256777044238889312262) (lf 117656804573268) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16980091067) (lf 9371909871923351961676) (lf 16980091067) (lf 16980091067)) (node (lf 1144037465285902542) (lf 1022431477910601798) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3293463)) (node (node (lf 10805764239) (lf 1144039658604183652) (lf 10805764239) (lf 10805764239)) (node (lf 8486430125394151096454) (lf 8265123247394833252438) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909387) (lf 5903633724897170210836) (lf 909387) (lf 909387)) (lf 3293511))) (node (node (node (lf 1155205) (lf 131950455947269) (lf 1155205) (lf 1155205)) (node (lf 3288637453) (lf 8043618185729653817398) (lf 3288637453) (lf 3288637453)) (node (lf 53331750412305) (lf 1022405086275698708) (lf 53331750412305) (lf 53331750412305)) (node (lf 111830139851395718072385586) (lf 7010555471708161441828) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13892722831) (lf 1026922978682372154) (lf 13892722831) (lf 13892722831)) (node (lf 34638441930775) (lf 1080966172667183162) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076770979996205891734) (lf 1022435873809694758) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445881521099734106302) (lf 1153035866433257532) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5973155865) (lf 138547525812308) (lf 5973155865) (lf 5973155865)) (node (lf 139650796044470) (lf 9298239989218691383372) (lf 139650796044470) (lf 139650796044470)) (node (lf 1153045214162190496) (lf 6493974566855176880140) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3162407)) (node (node (lf 1318945) (lf 1144046255673950320) (lf 1318945) (lf 1318945)) (node (lf 14027399367) (lf 9298167939321234718810) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 7231979442191768993812) (lf 1859755) (lf 1859755)) (lf 3473751))) (node (node (node (lf 335877) (lf 119855827861550) (lf 335877) (lf 335877)) (node (lf 91277957943850287122169870) (lf 1026920777310175286) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 123709085573265) (lf 1022420479572934678) (lf 123709085573265) (lf 123709085573265)) (node (lf 8523800631) (lf 1153025969352065062) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456911) (lf 963882476215304199) (lf 11879456911) (lf 11879456911)) (node (lf 9076653869361651826838) (lf 8486511182484352008250) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 140752723509296) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 1153035867104346182) (lf 3449251) (lf 3449251))) (node (node (lf 1269907) (lf 1035947770123173978) (lf 1269907) (lf 1269907)) (node (lf 13356277955) (lf 9298167932724164952142) (lf 13356277955) (lf 13356277955)) (node (lf 107598382910851810972958756) (lf 7010609501709550452748) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3408183)) (node (node (lf 6778298403) (lf 1144014369366392878) (lf 6778298403) (lf 6778298403)) (node (lf 13758980291) (lf 9298240000213807661152) (lf 13758980291) (lf 13758980291)) (node (lf 16980517101) (lf 1153018271696814102) (lf 16980517101) (lf 16980517101)) (lf 3457381))) (node (node (node (lf 1646725) (lf 918834388602028086) (lf 1646725) (lf 1646725)) (node (lf 1466419) (lf 8486529194683838267446) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 1022407286104293408) (lf 6107619411) (lf 6107619411)) (node (lf 16577667257) (lf 7231979457584931782704) (lf 16577667257) (lf 16577667257))) (node (node (lf 10403111059) (lf 1135019264605519879) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550600218) (lf 9298086866831360507980) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389304397) (lf 972880880249536572) (lf 8389304397) (lf 8389304397)) (lf 3326221)) (node (node (lf 12684845205) (lf 1135030260326170720) (lf 12684845205) (lf 12684845205)) (node (lf 125907840344261) (lf 1080983764853276756) (lf 125907840344261) (lf 125907840344261)) (node (lf 9076870067985174806694) (lf 6936723447322287325198) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375425)) (node (node (lf 1035920284480454790) (lf 1008919572671741998) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724082829) (lf 1022399588180606988) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175194343) (lf 1153018271965249562) (lf 16175194343) (lf 16175194343)) (lf 3539307))))) (node (node (node (node (node (lf 548871) (lf 3482023) (lf 548871) (lf 548871)) (node (lf 2751782949) (lf 119852807913518) (lf 2751782949) (lf 2751782949)) (node (lf 936861435992506508) (lf 1022413881831981068) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1974385) (lf 6493992592248802672672) (lf 1974385) (lf 1974385))) (node (node (lf 1646745) (lf 981884783385329718) (lf 1646745) (lf 1646745)) (node (lf 3959840787) (lf 9371981917422762115126) (lf 3959840787) (lf 3959840787)) (node (lf 14698569875) (lf 1022420480244023328) (lf 14698569875) (lf 14698569875)) (node (lf 16510550200) (lf 7674728336952530599984) (lf 16510550200) (lf 16510550200))) (node (node (lf 7748434236364146507923) (lf 981897977524863054) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 1026932871938080844) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 17114603727) (lf 140752723607612) (lf 17114603727) (lf 17114603727)) (lf 3326223)) (node (node (lf 12684796045) (lf 1144037459715145824) (lf 12684796045) (lf 12684796045)) (node (lf 1026932878649892996) (lf 1080987063388209236) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454227497) (lf 1153022669206519822) (lf 62129454227497) (lf 62129454227497)) (lf 3457347))) (node (node (node (lf 1335435) (lf 3539325) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1080987063388209198) (lf 1400875) (lf 1400875)) (node (lf 13893198023) (lf 1022418280012775438) (lf 13893198023) (lf 13893198023)) (node (lf 1153054011731607728) (lf 7674728328156437577760) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 5167489035) (lf 927843783054671879) (lf 5167489035) (lf 5167489035)) (node (lf 12416491669) (lf 8043708259921224646714) (lf 12416491669) (lf 12416491669)) (node (lf 119311441748119) (lf 1022435873675477028) (lf 119311441748119) (lf 119311441748119)) (node (lf 139105000063164) (lf 855785091249979448) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 7896026202252887867526) (lf 125353251864660) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341883) (lf 9298140910026889052236) (lf 8523341883) (lf 8523341883)) (node (lf 53332287299617) (lf 124808529248336) (lf 53332287299617) (lf 53332287299617)) (lf 3277083)) (node (node (lf 1564833) (lf 1135033558256893957) (lf 1564833) (lf 1564833)) (node (lf 4899528773) (lf 9298167937122211463254) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 7674566191972782178324) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3490127))) (node (node (node (lf 122887) (lf 100059182383111) (lf 122887) (lf 122887)) (node (lf 11068532865974057386020) (lf 7896125297933001785398) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 62128917192777) (lf 1022421578950361108) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056419) (lf 6936768496512700645414) (lf 2056419) (lf 2056419))) (node (node (lf 2214731791) (lf 1135009369000722437) (lf 2214731791) (lf 2214731791)) (node (lf 93696104730988573316399126) (lf 8412679170193105797178) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332287332425) (lf 1022420481317765168) (lf 53332287332425) (lf 53332287332425)) (node (lf 17249050865) (lf 1153030369009254462) (lf 17249050865) (lf 17249050865))) (node (node (lf 10805780629) (lf 1008923973335646294) (lf 10805780629) (lf 10805780629)) (node (lf 4228259873) (lf 1035941170838667342) (lf 4228259873) (lf 4228259873)) (node (lf 1876195) (lf 1153011673955860492) (lf 1876195) (lf 1876195)) (lf 3375405)) (node (node (lf 1319057) (lf 1144052852877934716) (lf 1319057) (lf 1319057)) (node (lf 972891882211819716) (lf 9298194960918998990938) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7584194661) (lf 6789122477532624715798) (lf 7584194661) (lf 7584194661)) (lf 3277145))) (node (node (node (lf 598041) (lf 126452763508782) (lf 598041) (lf 598041)) (node (lf 7583703087) (lf 8486466144289054965814) (lf 7583703087) (lf 7583703087)) (node (lf 132505178579089) (lf 140752723296278) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023655) (lf 6936804530807277813808) (lf 2023655) (lf 2023655))) (node (node (lf 11879587985) (lf 1008918473160097799) (lf 11879587985) (lf 11879587985)) (node (lf 1405154423445192728) (lf 9371972912422530613306) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14698569883) (lf 1022424879901212728) (lf 14698569883) (lf 14698569883)) (lf 3178761)) (node (node (lf 12550627467) (lf 1135026961187028999) (lf 12550627467) (lf 12550627467)) (node (lf 8338874188302428700867) (lf 9298194954321929224270) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062975421309026468) (lf 1153002877996924942) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3211577)) (node (node (lf 1368103) (lf 981886979388424238) (lf 1368103) (lf 1368103)) (node (lf 14698504331) (lf 9371981942711529554020) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 1153024868766679062) (lf 1957999) (lf 1957999)) (lf 3457383)))) (node (node (node (node (lf 286739) (lf 3424627) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 138546787287086) (lf 3288670245) (lf 3288670245)) (node (lf 1062963875027648652) (lf 1022424876948422668) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 13577312605488510795824) (lf 7969786161343779700768) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812045835) (lf 1035927978779656246) (lf 1812045835) (lf 1812045835)) (node (lf 1466515) (lf 7600977394952135344186) (lf 1466515) (lf 1466515)) (node (lf 7852466261) (lf 1022431475360464928) (lf 7852466261) (lf 7852466261)) (node (lf 1007707) (lf 7969885249331675054128) (lf 1007707) (lf 1007707))) (node (node (lf 1243039678253408260) (lf 1035941173053407310) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 1548349) (lf 1144026463994544204) (lf 1548349) (lf 1548349)) (node (lf 1794263) (lf 1022435875420307518) (lf 1794263) (lf 1794263)) (lf 3277077)) (node (node (lf 103364831690892) (lf 1080989263820882020) (lf 103364831690892) (lf 103364831690892)) (node (lf 56630687883331) (lf 1144039658134208596) (lf 56630687883331) (lf 56630687883331)) (node (lf 13282160193960348811304) (lf 1153024868229808142) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3260741))) (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (node (lf 352267) (lf 1144039658134208558) (lf 352267) (lf 352267)) (node (lf 1712209) (lf 1022431474152505358) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 7969930276531855818784) (lf 958547) (lf 958547))) (node (node (lf 13758505101) (lf 102260219002887) (lf 13758505101) (lf 13758505101)) (node (lf 101167016476820) (lf 8855364999165921312826) (lf 101167016476820) (lf 101167016476820)) (node (lf 119311441649815) (lf 1022418281623388198) (lf 119311441649815) (lf 119311441649815)) (node (lf 1720444884832141374) (lf 1153035866164822072) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 3825410071) (lf 126452897726548) (lf 3825410071) (lf 3825410071)) (node (lf 34638576148527) (lf 8855446073854818779212) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101272225) (lf 17181728872) (lf 15101272225) (lf 15101272225)) (lf 3277089)) (node (node (lf 1269903) (lf 1144040757645852677) (lf 1269903) (lf 1269903)) (node (lf 5436416069) (lf 8855473100950141190230) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 7231916391796985692180) (lf 1941707) (lf 1941707)) (lf 3260753))) (node (node (node (lf 1171591) (lf 112159112134702) (lf 1171591) (lf 1171591)) (node (lf 11068532865974057336844) (lf 8855355989767643299894) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 101553901350691461298454544) (lf 124804502716436) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1126035161941164210) (lf 6936804525309719674918) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 3288473613) (lf 1144016568860000314) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 8265123232001670463546) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691792317210304249880) (lf 1022425978875985968) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3162371) (lf 7674737355146901635140) (lf 3162371) (lf 3162371))) (node (node (lf 14563942553) (lf 1135024762902249558) (lf 14563942553) (lf 14563942553)) (node (lf 3825606689) (lf 8855401038958056620110) (lf 3825606689) (lf 3825606689)) (node (lf 1876069) (lf 7010555458514021908492) (lf 1876069) (lf 1876069)) (lf 3506477)) (node (node (lf 2617548835) (lf 100061195714606) (lf 2617548835) (lf 2617548835)) (node (lf 6107537483) (lf 8486529217773582450784) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 6936723451720333836310) (lf 8389501029) (lf 8389501029)) (lf 3490139))) (node (node (node (lf 1187975) (lf 138546786975749) (lf 1187975) (lf 1187975)) (node (lf 925745) (lf 9298140897932261146678) (lf 925745) (lf 925745)) (node (lf 8265082710607389065360) (lf 1022418280818081818) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114783959) (lf 7010609521500759752752) (lf 17114783959) (lf 17114783959))) (node (node (lf 1543675923) (lf 1026932871938015239) (lf 1543675923) (lf 1543675923)) (node (lf 1515689) (lf 9298239979323086733370) (lf 1515689) (lf 1515689)) (node (lf 8389402715) (lf 855787289937690684) (lf 8389402715) (lf 8389402715)) (lf 3293449)) (node (node (lf 12550627467) (lf 1144034161180262490) (lf 12550627467) (lf 12550627467)) (node (lf 55531042086981) (lf 1008923970718318676) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 1153003977508569102) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359035)) (node (node (lf 56628540203047) (lf 1144016568389681198) (lf 56628540203047) (lf 56628540203047)) (node (lf 42336231399437) (lf 9298240003512342544486) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584210991) (lf 6936696432321592819738) (lf 7584210991) (lf 7584210991)) (lf 3228009)))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 1204357) (lf 1204357)) (node (lf 7046832169) (lf 1135024762163740718) (lf 7046832169) (lf 7046832169)) (node (lf 61028331806735) (lf 124803965845516) (lf 61028331806735) (lf 61028331806735)) (node (lf 141303419347153) (lf 7969822190140798730272) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5033287691) (lf 1135007169977434117) (lf 5033287691) (lf 5033287691)) (node (lf 12550824099) (lf 8265060181606887161914) (lf 12550824099) (lf 12550824099)) (node (lf 102762974708232082422267924) (lf 1022408385884373028) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056411) (lf 1153040263674527792) (lf 2056411) (lf 2056411))) (node (node (lf 10256632912558071889926) (lf 1135020364721520718) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1024061) (lf 8486466156383682871372) (lf 1024061) (lf 1024061)) (node (lf 1761487) (lf 1022435875822960708) (lf 1761487) (lf 1761487)) (lf 3211543)) (node (node (lf 10805797007) (lf 1135032458745249799) (lf 10805797007) (lf 10805797007)) (node (lf 98531217821732469624815622) (lf 1135039055815114836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1007725) (lf 1153035863346249742) (lf 1007725) (lf 1007725)) (lf 3211591))) (node (node (node (lf 172037) (lf 100064618266629) (lf 172037) (lf 172037)) (node (lf 102266058326154) (lf 1144052852273938478) (lf 102266058326154) (lf 102266058326154)) (node (lf 53331750412361) (lf 140754333843470) (lf 53331750412361) (lf 53331750412361)) (node (lf 974899) (lf 7010510435711887654948) (lf 974899) (lf 974899))) (node (node (lf 9961448974183116652550) (lf 1008908580172857402) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 31339772796967) (lf 1008908577555513402) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430036119) (lf 1022424878693253158) (lf 14430036119) (lf 14430036119)) (node (lf 17249067247) (lf 1153029269363392572) (lf 17249067247) (lf 17249067247))) (node (node (lf 5972893717) (lf 138546787287045) (lf 5972893717) (lf 5972893717)) (node (lf 12819325111) (lf 9298185946023162839116) (lf 12819325111) (lf 12819325111)) (node (lf 141302345441489) (lf 5903624713299868942348) (lf 141302345441489) (lf 141302345441489)) (lf 3195173)) (node (node (lf 1564823) (lf 1135039055815114757) (lf 1564823) (lf 1564823)) (node (lf 7047094345) (lf 8412724223781565628506) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 1153018271562596372) (lf 1958091) (lf 1958091)) (lf 3490133))) (node (node (node (lf 139271) (lf 117656804573230) (lf 139271) (lf 139271)) (node (lf 25841409253391) (lf 9298086854736732602422) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858316945) (lf 1022413882503069718) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023543) (lf 7969840207837843128358) (lf 2023543) (lf 2023543))) (node (node (lf 5436219409) (lf 112155823800327) (lf 5436219409) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 9298140900131284402234) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272265) (lf 1022435874480783408) (lf 15101272265) (lf 15101272265)) (node (lf 3260675) (lf 1153035866970128452) (lf 3260675) (lf 3260675))) (node (node (lf 1270064574753816586) (lf 1026940570868416602) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1597507) (lf 9298140911126400680014) (lf 1597507) (lf 1597507)) (node (lf 64328208785445) (lf 6936804511016068513804) (lf 64328208785445) (lf 64328208785445)) (lf 3440943)) (node (node (lf 11476983971) (lf 1026920777309929518) (lf 11476983971) (lf 11476983971)) (node (lf 5302214667) (lf 8855473106447699329120) (lf 5302214667) (lf 5302214667)) (node (lf 1024109) (lf 7305703369191469744150) (lf 1024109) (lf 1024109)) (lf 3514795))) (node (node (node (lf 1187973) (lf 139647037456430) (lf 1187973) (lf 1187973)) (node (lf 16107577488) (lf 8855446061760190873654) (lf 16107577488) (lf 16107577488)) (node (lf 1728595) (lf 1022425977399590938) (lf 1728595) (lf 1728595)) (node (lf 16577650871) (lf 7969840213335401267248) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 1080976069815566412) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 7896134317226884448332) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510256205) (lf 891816086956720188) (lf 6510256205) (lf 6510256205)) (lf 3244301)) (node (node (lf 10805797005) (lf 1035951068658057312) (lf 10805797005) (lf 10805797005)) (node (lf 97926681115943860034904068) (lf 1008926169741606996) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1108016365720846502) (lf 1153009475066789902) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506491)) (node (node (lf 88859811120685952419553286) (lf 1135019264605519918) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436448781) (lf 138001326563388) (lf 5436448781) (lf 5436448781)) (node (lf 8523735119) (lf 7674638252865355120666) (lf 8523735119) (lf 8523735119)) (lf 3359083)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 1135026961187029038) (lf 12416524455) (lf 12416524455)) (node (lf 14027448519) (lf 1022405085873045518) (lf 14027448519) (lf 14027448519)) (node (lf 1153054011731837136) (lf 846764697855688736) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 13624254603) (lf 1144014369970962486) (lf 13624254603) (lf 13624254603)) (node (lf 12416606357) (lf 9298077849736501100602) (lf 12416606357) (lf 12416606357)) (node (lf 12618104419557713788950) (lf 1022420480512458788) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141304224653501) (lf 7969840217733447778360) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10256777044238822162438) (lf 119852807913477) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2072765) (lf 8265123241897275113548) (lf 2072765) (lf 2072765)) (node (lf 1843297) (lf 1022435875957178438) (lf 1843297) (lf 1843297)) (lf 3326231)) (node (node (lf 12819112087) (lf 1144039658134208519) (lf 12819112087) (lf 12819112087)) (node (lf 8486466154191170060422) (lf 8855419057754612645974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 6789077440436839301140) (lf 909355) (lf 909355)) (lf 3342663))) (node (node (node (lf 1220741) (lf 138547525812229) (lf 1220741) (lf 1220741)) (node (lf 4094042125) (lf 8412553067204515938358) (lf 4094042125) (lf 4094042125)) (node (lf 62127843434513) (lf 1022407285298987028) (lf 62127843434513) (lf 62127843434513)) (node (lf 2056439) (lf 1153018272636338212) (lf 2056439) (lf 2056439))) (node (node (lf 13892706443) (lf 1035930177802911802) (lf 13892706443) (lf 13892706443)) (node (lf 31339772698647) (lf 1135009369000935482) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 124805710676006) (lf 1777753) (lf 1777753)) (node (lf 17249067261) (lf 1153040264479834172) (lf 17249067261) (lf 17249067261))) (node (node (lf 10268893333) (lf 139646433132549) (lf 10268893333) (lf 10268893333)) (node (lf 4228358193) (lf 9372026965513663807564) (lf 4228358193) (lf 4228358193)) (node (lf 827491) (lf 6789122472035066576908) (lf 827491) (lf 827491)) (lf 3211559)) (node (node (lf 6509830169) (lf 1144046255808168048) (lf 6509830169) (lf 6509830169)) (node (lf 14564270279) (lf 9371954915616207143002) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 7969849205141493235732) (lf 2056395) (lf 2056395)) (lf 3490135))) (node (node (node (lf 204817) (lf 123154228576302) (lf 204817) (lf 204817)) (node (lf 91277957943850287122137102) (lf 1080963973643927606) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 132505178595473) (lf 1022424877619511318) (lf 132505178595473) (lf 132505178595473)) (node (lf 7986798679) (lf 7305793449980110340134) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940559) (lf 963882479503720524) (lf 14026940559) (lf 14026940559)) (node (lf 9076653868811560468630) (lf 8855446063959214129210) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6107586587) (lf 140749300523056) (lf 6107586587) (lf 6107586587)) (node (lf 3482023) (lf 1153040265150922822) (lf 3482023) (lf 3482023))) (node (node (lf 1269899) (lf 1080983764853276677) (lf 1269899) (lf 1269899)) (node (lf 13624713411) (lf 9371954909019137376334) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 1153024868095590412) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424567)) (node (node (lf 10773348921001831055364) (lf 918836583665713198) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698520779) (lf 9372026976508780085344) (lf 14698520779) (lf 14698520779)) (node (lf 16175177933) (lf 6936804516513626652694) (lf 16175177933) (lf 16175177933)) (lf 3506533))) (node (node (node (lf 1253521) (lf 927841587856785462) (lf 1253521) (lf 1253521)) (node (lf 3959873587) (lf 8855464076158700388406) (lf 3959873587) (lf 3959873587)) (node (lf 14698602707) (lf 1022408385615937568) (lf 14698602707) (lf 14698602707)) (node (lf 17248755897) (lf 7674701315354766327856) (lf 17248755897) (lf 17248755897))) (node (node (lf 12013723795) (lf 1135019265344110668) (lf 12013723795) (lf 12013723795)) (node (lf 94905178115550791936065562) (lf 9371873843126332932172) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101288655) (lf 1022435875286089788) (lf 15101288655) (lf 15101288655)) (lf 3162383)) (node (node (lf 12684845197) (lf 1135030259721961479) (lf 12684845197) (lf 12684845197)) (node (lf 918844288368394372) (lf 1135026961187029076) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243941) (lf 1153012773601722382) (lf 62129454243941) (lf 62129454243941)) (lf 3408193)) (node (node (lf 8486322021408760414342) (lf 1026933971449659438) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 114912724033677) (lf 1022401787203895308) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114734831) (lf 6936804518712649908250) (lf 17114734831) (lf 17114734831)) (lf 3285391))))) (node (node (node (node (node (lf 155659) (lf 3539313) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 123151745450030) (lf 3288670247) (lf 3288670247)) (node (lf 8707800064226900869260) (lf 1022418279878557708) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454063665) (lf 6936768493214165762080) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1646761) (lf 1008906381015384118) (lf 1646761) (lf 1646761)) (node (lf 1499315) (lf 9298239977124063477814) (lf 1499315) (lf 1499315)) (node (lf 981902380672499858) (lf 1022421579755667488) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17181638840) (lf 7969876242132420296752) (lf 17181638840) (lf 17181638840))) (node (node (lf 1220629) (lf 1008919575289135182) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 1035940071327039564) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843407) (lf 140754334220348) (lf 1843407) (lf 1843407)) (lf 3178773)) (node (node (lf 846764701211852940) (lf 1035953267547095140) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1630279) (lf 1135030259721961556) (lf 1630279) (lf 1630279)) (node (lf 13282160193960349040680) (lf 7010609502809062080526) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3178821))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 385067) (lf 1135030259721961518) (lf 385067) (lf 385067)) (node (lf 16040714439) (lf 846754801915494414) (lf 16040714439) (lf 16040714439)) (node (lf 1153054011597390000) (lf 882793494874718240) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 9887797105876965343236) (lf 927843786880041018) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12684927125) (lf 8265069188806141919290) (lf 12684927125) (lf 12684927125)) (node (lf 14564384967) (lf 124805576458276) (lf 14564384967) (lf 14564384967)) (node (lf 2089087) (lf 1153025970560024632) (lf 2089087) (lf 2089087))) (node (node (lf 1253401) (lf 125351037140999) (lf 1253401) (lf 1253401)) (node (lf 4228309039) (lf 9371927886321861476428) (lf 4228309039) (lf 4228309039)) (node (lf 1585320401054597152) (lf 140752723771472) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3178785)) (node (node (lf 10403111055) (lf 1135033558861054054) (lf 10403111055) (lf 10403111055)) (node (lf 5436416071) (lf 9371954913417183887446) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 720657311219318804) (lf 1958125) (lf 1958125)) (lf 3178833))) (node (node (node (lf 188423) (lf 100064618266670) (lf 188423) (lf 188423)) (node (lf 11068532859376584917004) (lf 8043699250522946633782) (lf 11068532859376584917004) (lf 11068532859376584917004)) (node (lf 62128917192721) (lf 1022424877485293588) (lf 62128917192721) (lf 62128917192721)) (node (lf 1859795) (lf 7674638259462424887334) (lf 1859795) (lf 1859795))) (node (node (lf 3288473615) (lf 1135009369605242938) (lf 3288473615) (lf 3288473615)) (node (lf 101717107957927) (lf 8486466146488078221370) (lf 101717107957927) (lf 101717107957927)) (node (lf 103971162662587912732344344) (lf 1130506872374657072) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17249050849) (lf 1153035866567475262) (lf 17249050849) (lf 17249050849))) (node (node (lf 12416393365) (lf 1135024762163740677) (lf 12416393365) (lf 12416393365)) (node (lf 4094107697) (lf 1080977167783460942) (lf 4094107697) (lf 4094107697)) (node (lf 1892579) (lf 6936723446222775697420) (lf 1892579) (lf 1892579)) (lf 3391789)) (node (node (lf 1843361) (lf 837769590141796398) (lf 1843361) (lf 1843361)) (node (lf 1663051) (lf 9298239996915272777818) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 6936696430122569564182) (lf 8389533805) (lf 8389533805)) (lf 3293529))) (node (node (node (lf 598057) (lf 126452897726510) (lf 598057) (lf 598057)) (node (lf 3288719377) (lf 9298122883533751631926) (lf 3288719377) (lf 3288719377)) (node (lf 132506252353737) (lf 1022405086678351898) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023639) (lf 7674674293757002055728) (lf 2023639) (lf 2023639))) (node (node (lf 14027071633) (lf 1008918475777507404) (lf 14027071633) (lf 14027071633)) (node (lf 1515703) (lf 8855473085556978401338) (lf 1515703) (lf 1515703)) (node (lf 1126020317460381850) (lf 1022425979412856888) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211529)) (node (node (lf 14698373275) (lf 1135026961925505114) (lf 14698373275) (lf 14698373275)) (node (lf 1613893) (lf 9298239990318203011150) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 6124994650483552600078) (lf 1892455) (lf 1892455)) (lf 3227961)) (node (node (lf 30239724216359) (lf 1008908577555300398) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 9298240002412830916708) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 1153025968278323222) (lf 7584211047) (lf 7584211047)) (lf 3539303)))) (node (node (node (node (lf 548883) (lf 3539315) (lf 548883) (lf 548883)) (node (lf 3825541157) (lf 139646433132590) (lf 3825541157) (lf 3825541157)) (node (lf 1695823) (lf 1022425976460066828) (lf 1695823) (lf 1695823)) (node (lf 141303419363537) (lf 792721502327144480) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2885787659) (lf 1035927978913873974) (lf 2885787659) (lf 2885787659)) (node (lf 12550856883) (lf 918836584202731578) (lf 12550856883) (lf 12550856883)) (node (lf 5973385237) (lf 1022435873407041568) (lf 5973385237) (lf 5973385237)) (node (lf 1007675) (lf 1153030368069730352) (lf 1007675) (lf 1007675))) (node (node (lf 1220755) (lf 1080977169192976462) (lf 1220755) (lf 1220755)) (node (lf 499771) (lf 8043744298613848326220) (lf 499771) (lf 499771)) (node (lf 1794255) (lf 140752723623998) (lf 1794255) (lf 1794255)) (lf 3293461)) (node (node (lf 103364428988556) (lf 1080989263955099748) (lf 103364428988556) (lf 103364428988556)) (node (lf 56630687948871) (lf 1080990361923141716) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282160193960214593576) (lf 1153025967741452302) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3293509))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959808043) (lf 1135033558256893998) (lf 3959808043) (lf 3959808043)) (node (lf 44535523156041) (lf 1022435872199081998) (lf 44535523156041) (lf 44535523156041)) (node (lf 958515) (lf 936836690403262496) (lf 958515) (lf 958515))) (node (node (lf 918813498284261508) (lf 102263641767994) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103366039732372) (lf 9298086856935755857978) (lf 103366039732372) (lf 103366039732372)) (node (lf 135804250415255) (lf 846767996055027750) (lf 135804250415255) (lf 135804250415255)) (node (lf 1720444884832075838) (lf 7674701321951836094524) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 5972893719) (lf 131948912214021) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705591) (lf 9298167931624653324364) (lf 69823216705591) (lf 69823216705591)) (node (lf 17248821457) (lf 5903597691702104670220) (lf 17248821457) (lf 17248821457)) (lf 3293473)) (node (node (lf 1564827) (lf 1144040758115811430) (lf 1564827) (lf 1564827)) (node (lf 5973286981) (lf 9298194958719975735382) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 7674638249566820237332) (lf 1941675) (lf 1941675)) (lf 3342673))) (node (node (node (lf 1237127) (lf 113258757996590) (lf 1237127) (lf 1237127)) (node (lf 34637904994343) (lf 9298077847537477845046) (lf 34637904994343) (lf 34637904994343)) (node (lf 101553901350691461164236816) (lf 1022405086409916438) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8389566565) (lf 828753597881057318) (lf 8389566565) (lf 8389566565))) (node (node (lf 5435957261) (lf 1144016568994218042) (lf 5435957261) (lf 5435957261)) (node (lf 100617327796375) (lf 8412697184591615311930) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272279) (lf 936845486160740400) (lf 15101272279) (lf 15101272279)) (node (lf 3187075) (lf 891820485338775620) (lf 3187075) (lf 3187075))) (node (node (lf 14564139161) (lf 1008926172358901850) (lf 14564139161) (lf 14564139161)) (node (lf 1441185969646010416) (lf 9298122896727891165262) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 64328477483045) (lf 7231916387398939181068) (lf 64328477483045) (lf 64328477483045)) (lf 3522861)) (node (node (lf 3422871587) (lf 963870381587218478) (lf 3422871587) (lf 3422871587)) (node (lf 5167996939) (lf 8855464099248444571744) (lf 5167996939) (lf 5167996939)) (node (lf 7315693645) (lf 7305658333195195957270) (lf 7315693645) (lf 7315693645)) (lf 3539291))) (node (node (node (lf 1253511) (lf 138547391594542) (lf 1253511) (lf 1253511)) (node (lf 11879645328) (lf 9371927874227233570870) (lf 11879645328) (lf 11879645328)) (node (lf 8855446076609906966672) (lf 846761398985261082) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114783927) (lf 7231970450385677025328) (lf 17114783927) (lf 17114783927))) (node (node (lf 1812111379) (lf 1035940071326973957) (lf 1812111379) (lf 1812111379)) (node (lf 1515673) (lf 9372026955618059157562) (lf 1515673) (lf 1515673)) (node (lf 6107603021) (lf 1022421581634715708) (lf 6107603021) (lf 6107603021)) (lf 3326217)) (node (node (lf 14698111115) (lf 1026943869403299936) (lf 14698111115) (lf 14698111115)) (node (lf 97926090784102505085681668) (lf 1080981565829988436) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563297027211302) (lf 1153006176531857422) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391803)) (node (node (lf 88858040197222780681601030) (lf 112155823800366) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5167996941) (lf 9372026979807314968678) (lf 5167996941) (lf 5167996941)) (node (lf 8523735143) (lf 7969741122048971030554) (lf 8523735143) (lf 8523735143)) (lf 3260777)))) (node (node (node (node (lf 1335429) (lf 3219847) (lf 1335429) (lf 1335429)) (node (lf 7046897705) (lf 1008926169741606958) (lf 7046897705) (lf 7046897705)) (node (lf 43435743043599) (lf 140752723214348) (lf 43435743043599) (lf 43435743043599)) (node (lf 141303419347121) (lf 1153022670414479392) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9597722763) (lf 1135007170581987382) (lf 9597722763) (lf 9597722763)) (node (lf 12550824083) (lf 8412634134196832010298) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 1022413883442593828) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 140749300367408) (lf 2056379) (lf 2056379))) (node (node (lf 10256777027746147745798) (lf 1135020364855738446) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548475) (lf 8855401037858544992332) (lf 1548475) (lf 1548475)) (node (lf 2089175) (lf 124807723941956) (lf 2089175) (lf 2089175)) (lf 3227927)) (node (node (lf 12819112091) (lf 1135032459483644004) (lf 12819112091) (lf 12819112091)) (node (lf 127008023109831) (lf 1144046255204073556) (lf 127008023109831) (lf 127008023109831)) (node (lf 892971) (lf 1153040261392826382) (lf 892971) (lf 892971)) (lf 3227975))) (node (node (node (lf 303109) (lf 9060384773) (lf 303109) (lf 303109)) (node (lf 4093992973) (lf 7527109351664846848054) (lf 4093992973) (lf 4093992973)) (node (lf 62127843434569) (lf 1022399588717477908) (lf 62127843434569) (lf 62127843434569)) (node (lf 811059) (lf 7305658340891777351716) (lf 811059) (lf 811059))) (node (node (lf 9961593089371192508422) (lf 1026922976333217797) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 31339772796951) (lf 1026922976333430842) (lf 31339772796951) (lf 31339772796951)) (node (lf 16577650839) (lf 1022425978204897318) (lf 16577650839) (lf 16577650839)) (node (lf 17249067199) (lf 1153030368875036732) (lf 17249067199) (lf 17249067199))) (node (node (lf 3825475609) (lf 138547391594580) (lf 3825475609) (lf 3825475609)) (node (lf 17114325179) (lf 8855473095452583051340) (lf 17114325179) (lf 17114325179)) (node (lf 123709622460577) (lf 6051198665889813790732) (lf 123709622460577) (lf 123709622460577)) (lf 3227941)) (node (node (lf 1564815) (lf 1135039056419192944) (lf 1564815) (lf 1564815)) (node (lf 7047159881) (lf 8486511200076538052698) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 7010609506107596963860) (lf 1958059) (lf 1958059)) (lf 3408215))) (node (node (node (lf 204807) (lf 119852807602181) (lf 204807) (lf 204807)) (node (lf 34637770711055) (lf 981884780365381686) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178595529) (lf 1130504671606538262) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523800679) (lf 1153024869840420902) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731956877) (lf 112159246417996) (lf 9731956877) (lf 9731956877)) (node (lf 9076653869361651925142) (lf 9371927876426256826426) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272217) (lf 124806381764656) (lf 15101272217) (lf 15101272217)) (node (lf 3293443) (lf 140750642544708) (lf 3293443) (lf 3293443))) (node (node (lf 1270064576834265106) (lf 1035947767908483077) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 4765294659) (lf 8412724217184495861838) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 7231952416195958210572) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3457327)) (node (node (lf 12013854883) (lf 1035927976698888238) (lf 12013854883) (lf 12013854883)) (node (lf 6107521035) (lf 9298194964217533874272) (lf 6107521035) (lf 6107521035)) (node (lf 893005) (lf 7674638250666331865110) (lf 893005) (lf 893005)) (lf 3391845))) (node (node (node (lf 1253509) (lf 837769595174993974) (lf 1253509) (lf 1253509)) (node (lf 131953274978448) (lf 9298167919530025418806) (lf 131953274978448) (lf 131953274978448)) (node (lf 5839167571) (lf 1022435873004388378) (lf 5839167571) (lf 5839167571)) (node (lf 17249001689) (lf 846773493948710960) (lf 17249001689) (lf 17249001689))) (node (node (lf 12013707411) (lf 1135019264605519877) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550665770) (lf 8043708269816829296716) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389402709) (lf 1022425979681292348) (lf 8389402709) (lf 8389402709)) (lf 3260685)) (node (node (lf 12684894363) (lf 1080987064931844192) (lf 12684894363) (lf 12684894363)) (node (lf 112713432342723) (lf 1026940568519524436) (lf 112713432342723) (lf 112713432342723)) (node (lf 1071983720075411622) (lf 6125057700878335901710) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3522875)) (node (node (lf 127005875298467) (lf 1144026463994478638) (lf 127005875298467) (lf 127005875298467)) (node (lf 5167947789) (lf 1022395190134030348) (lf 5167947789) (lf 5167947789)) (node (lf 8523735087) (lf 7969786158045244817434) (lf 8523735087) (lf 8523735087)) (lf 3391851)))) (node (node (node (node (lf 1335431) (lf 3441021) (lf 1335431) (lf 1335431)) (node (lf 11879653541) (lf 1144034160575987758) (lf 11879653541) (lf 11879653541)) (node (lf 114912858267791) (lf 1022407284896333838) (lf 114912858267791) (lf 114912858267791)) (node (lf 1153054011731837104) (lf 1153024869437767712) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10403045515) (lf 918836587491065914) (lf 10403045515) (lf 10403045515)) (node (lf 12685041829) (lf 9371864826031473524794) (lf 12685041829) (lf 12685041829)) (node (lf 103367511405016791359471638) (lf 1022424878559035428) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 140754468946156) (lf 846777891995222072) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 10268893331) (lf 119855827861588) (lf 10268893331) (lf 10268893331)) (node (lf 1564735) (lf 8412697194487219961932) (lf 1564735) (lf 1564735)) (node (lf 6510288977) (lf 124807858159686) (lf 6510288977) (lf 6510288977)) (lf 3162395)) (node (node (lf 1319063) (lf 1144039658738401380) (lf 1319063) (lf 1319063)) (node (lf 8486466157489772093574) (lf 9298140915524447191126) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811051) (lf 6493947549655459119124) (lf 811051) (lf 811051)) (lf 3490125))) (node (node (node (lf 1351813) (lf 139647037456389) (lf 1351813) (lf 1351813)) (node (lf 4093943821) (lf 9297996782744185028662) (lf 4093943821) (lf 4093943821)) (node (lf 62128917192781) (lf 1022413882368851988) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023651) (lf 7010609514903689986084) (lf 2023651) (lf 2023651))) (node (node (lf 927820697673220230) (lf 1080966172666970117) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 30239992635415) (lf 1144016568389894202) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332287348821) (lf 140752723427366) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304359002353) (lf 140750105673788) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10805780631) (lf 139646433132551) (lf 10805780631) (lf 10805780631)) (node (lf 4228358177) (lf 9372081008709192351820) (lf 4228358177) (lf 4228358177)) (node (lf 843875) (lf 6936696424625011425292) (lf 843875) (lf 843875)) (lf 3227943)) (node (node (lf 6509830161) (lf 1144052852273938437) (lf 6509830161) (lf 6509830161)) (node (lf 14027399365) (lf 9298185953719744233562) (lf 14027399365) (lf 14027399365)) (node (lf 1663147) (lf 1153025968144105492) (lf 1663147) (lf 1663147)) (lf 3178841))) (node (node (node (lf 335889) (lf 123154362794030) (lf 335889) (lf 335889)) (node (lf 1450033) (lf 1135007169977679926) (lf 1450033) (lf 1450033)) (node (lf 132505178579145) (lf 1022425977131155478) (lf 132505178579145) (lf 132505178579145)) (node (lf 7986798647) (lf 1153029267886997542) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715085) (lf 981896874993221637) (lf 10805715085) (lf 10805715085)) (node (lf 1515577) (lf 9298167921729048674362) (lf 1515577) (lf 1515577)) (node (lf 6107521051) (lf 140754334122032) (lf 6107521051) (lf 6107521051)) (node (lf 3514795) (lf 140751447851088) (lf 3514795) (lf 3514795))) (node (node (lf 1532059) (lf 1080983766396960858) (lf 1532059) (lf 1532059)) (node (lf 14161584323) (lf 8855464089352839921742) (lf 14161584323) (lf 14161584323)) (node (lf 129757741859012) (lf 1153025967607234572) (lf 129757741859012) (lf 129757741859012)) (lf 3473719)) (node (node (lf 15369281699) (lf 927843783054671918) (lf 15369281699) (lf 15369281699)) (node (lf 13758980235) (lf 9372081019704308629600) (lf 13758980235) (lf 13758980235)) (node (lf 16980484325) (lf 7969822184643240591382) (lf 16980484325) (lf 16980484325)) (lf 3539301))) (node (node (node (lf 1384593) (lf 100064484294710) (lf 1384593) (lf 1384593)) (node (lf 3691405347) (lf 9298185933928534933558) (lf 3691405347) (lf 3691405347)) (node (lf 14430134467) (lf 1022413883174158368) (lf 14430134467) (lf 14430134467)) (node (lf 17181884632) (lf 7969849220534656024624) (lf 17181884632) (lf 17181884632))) (node (node (lf 14161207443) (lf 1144026464464650316) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124557991190806554) (lf 963882476215369804) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1843419) (lf 103361073143868) (lf 1843419) (lf 1843419)) (lf 3211535)) (node (node (lf 10805747853) (lf 1135030260460388448) (lf 10805747853) (lf 10805747853)) (node (lf 8412634141899923931268) (lf 1144034160575987796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243913) (lf 6936768483318561112078) (lf 62129454243913) (lf 62129454243913)) (lf 3473729)) (node (node (lf 1035927981128999046) (lf 1035941170838618158) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 130306155323533) (lf 1022405085738827788) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194319) (lf 1153024869035114522) (lf 16175194319) (lf 16175194319)) (lf 3375473))))))
set_option maxRecDepth 524288 in
private def p31111 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b8603d8019081e01ac2b3839b0cae089c2fa868b007600fc19981ed0dc23cb411c823b1a8d400632b886f0bea0c34800889703da1b6a800c68b0cd21a046bbc2df1dd51b8632b85f50d160ccc0f68d771c6e105c3704fff80ea01e413747db900a1f6a367c0450d9d1ba640886e900d11cc63d781c10ef21cc22acc64f0b9a14f415682ab03b20c342ac869b1ffb1f64409881e9ff705040444ff99fae132a7fbc2eb01113fd63df8713902a1c4a7f9c4d701113f0e0a58fc290172074405863a8dd71bac0344fd583823f5438b4ff19fd6042c7f7c7c10e13205c3844fed89e22ef27f5c3af09993fa67e686e69fc713b47f14fe789e613b44734fe596ea13ec58e4fe389e613c45814fe181da045a379c6f31fc22cbc2778b869fc313a42758b0a8de72eec59284f516f905660ac86f29fbf11a40444fdd86422a2a7edc6570cbe2a2a3aec8130eb92036409880d0c751f0e40887c29fb31c9c37ec8150df93f5e3e18fd590221caa7e9c325065228fa7e8c7e50ee515ae32e849b1e7e15aa7e7c4ef167d3f3640b86f29f970b640da82d49f9313a455e4fc782460b627e2c14d1f8703940444fc189d224ea7dfc8fd1f7b13bc49d4fbb878619fa4aac0e7011116ce31e85b30d01254e4aa895301111bae375810b0ffa1c32794c4cd00d23ca43e24fb980d2113c37488110f5516ce2d9861f0c3a03a47dbc22304dd1cde4088736933f266c4cf80889f6b03740444fb39dd20d3a7d8c14f01113ebe115831305f53eb6096813b09393eae23e836307313ea6349866b0c021aea357c68d0d5d1ee640987b88f4b1f543d24fa7829e088c7d2c0e901111dde3c187768fcb20143f247578b4a1d5c3b94f398d1e0cbc79c4fa384c2096a357c3250d5d0e5e1cb85728edb209c3b68fa18d161aac31a82f69f3f11bc40c4f9d8d1e0c8479c4f418a7e3d027cdc6570bde1aa27ccc5b90c8e139a7cbc38f0ad53e562be860a9f27114c2154f91862a3e3e13083529f1b0f642014f638d2e3b8c1848ee5052a0a5c7b1471f902a1c7a7c5cf2900d13b8e34b85bf046208cc77147678e5620443b3476b8fa21daa7c4c47b09393e1e2ee861c9f0b17a435447f98ff2169240dc6890cb21ab236cc6d910353e0e219860c8dc7193c37188190d353dd60af8f749f031a2c3574f7f8bea1aba7bec81b103a1df23e9c65b0d591b7e36f87d29ef717a47bcc65b0d513cee34b828f1e753dde25f849c9eeb1a5c1478335060909d6798875084e309d403f82709ee717dc345865b06661aaa7b8c7591edf1a2c32b85ef0d5515be29f856e9edb151c30183970ce215ea7b5c2190ac13da677786a88feb1b8c3fa85a48fef169412c87f7103a1d4a7b3c5470a9607ea3e6c6df0f993d4634b8f509ecb20743e54f6387ca0f8c0174f6187be0f6c0174f5f8b96209c37187ff1ebb09b43054f5b8fc620b27acc5490a9600ba7abc6590d5105a60b4816d005d3d5640d881d10011b3e36786fd016d3d4e77387fe9ea30c6c3524f4f8bd23d3634586aa9e9709b43064f498a8a177c2b04ef1816210aa3b7c67502460b5a3accf31104d1b8629f8ef08dbb1b843ac46db8d161b72358c68b0d6220b436d875d10561b643b7822f04fa3cb417b8f47868e0b0a7a2c7550fc7204c3f14f43845e0962799c2271e653bb677685a49e830e3c2b74f3f8fca20143dd4f3d81c209da36ec22706561b72796c6b11e5a09623abc8050ff11b76358882f0dba1d5c13082589e770cd41814f3984fa0bda79bc47709351aa634586a89e6b08bc799c26904b13cc641488189e5f20143ab4f2d8eae20144174f2b80a207e2794c7fd0dd53c9e1ad839a9e4b014410d81f89e471c240acc8170e51055e0ac800702ad03de07c80f70c993c8614483029e3f0a1c16b4f1d894612a43264f1b820613942434f19807a051c0444e2f83a2078a713c05306c20f641cc4e259c4a389c1d68e2e9c4b0ed41d88e24884b109478b839f073a10741ad84029e2f0ee41dd8402884b10947704e05842a08447024f1580a208740444f1387ba1702788c3bb083a11c2719ce330c0e38c2787c6b71c213c360bf8f0b83060aba39ac8170e693c2610c805103a207f2783c051043607fa3c9c8150f25202640c86e30eda202417b859f0c75164e2c985970c760bdc782c80d10261dc277ec07d09b105be23b84bf093505ae0b5816f005d11be414876c88d711ac040846e97df0a241574be18a8a157a5c7c71710221c025b1c1d904be091259bcb6317da2e3c27a8b3717870c747814b638baa2fbc5b186e310321a2c18a8efd0d352eb634a83dd09cd2d8e5f7882717c22fb45b184ed17852d8e345850d0a1e2eb45b186591e0d2f8618e8bef0d221fd47828bc302c21a947818b370bae1a4434585ad0b5e177c7728be10a1e2b9c29e8b63045617d41e485a49e0f17d43544f038d223c0a782c69109d62cdc781c5e30d493c0641983530f031b843c04eff878219fa77ec651171d3bde1bc802e9deb1a2c77b86e310323bd43b786d910561ab435786290b221a6a77ac2f90c5e3bd277dc82b1df320743b74ef78d161db441382f90c6a1ab277ac2fb0b2e1a6a779c68b0bee089c778c6ab1ddf16944158eed903a1fda775c2610bee0cac1a786ab1dd31dec773c829104d3b96273864b06113b8e2738483090a00ba770c3610741) (ReplayFast.packedGroup 6 0x1ac22c9c5950b251ff63458eea8abf15142af47fb8cba3e5a36dc5f70db5109602984248ff31a5c77247f3808e3f823f8c2231f851fbe3478fae8fdb17b479947d38d161f4a3ecc4a31e350bee34782fa8aaf14f42ab4109806a04220eec03703b90dc601c837086df00e41b7437380720dca053c033014d04660238118822f011c08b411d808e047208dc047023504560238114816b011405a40b7808a02da05cc045017107c602481f083e701240f941ef809207ba086c03502190dd601c837483eb01240fa410b806a042a1c9c04b07250e5602583948723012c1c846ad8d161ab23a3c81d0e8d1f5e40e87d680231ff4008478d8ffa1e323a0c7fd0e811bde3fe86f68fab1ff43f747038ffa1c0a3d6c7fd0f591e663fe87988da72044369479790221fb23c5c8110f151cfe408873e8e2f204438b470b90221c2a3c1c8110f2d1d863c187608e9f1e0c3a747bd8faa1ef23dac7d50f691e7e3ea879e8fa320143fc4359900a0d623e4c80510051ec640987b08f23204c3ec47798ef21e423d7c7790fe51e763bc87c88f131de43d747858ef21e723a1c7d10fe11cee3e887428e731f4439c46d1902e1b42390c8170f111bbe40b87208d9b205436646ed902a1cea31dc80f0c7516963fd85a486b31e141ac40698dde01a2373c6ed00d11b9637380688dab1b9403440118daa004236bc6d700211b4e36980108da31b44008503190663d323e5c82b103a1f2c2704f7f8d163dfa17bc68f05ed0bfe34782fe85f31a3c17c42fd8d1e0bf2270c68d09c1156e29e855a8abb14f42ae46e38d261b8a4a4c693129125662ee89588ad717742b54fab80a63eaa817c2191e553dae2a28f6a9e4f014c793502d8bea3d5a790c6971e4138be10c8e2e83f701440fd41fd80a207f2100c05104010e76029839c8743014c1d0439b80a60e6a1ccc05307310e7e029839e9dc3014c77046bb8d261aea0ffc05103fd078e01f81e286171a5c18544e78d2a139a351c6910d450d962a48364817f013405f457b8a8e15ea092c04f024902be01d80ae8ac315142b045638a8a158a2bcc5470af115de2a385768aeb151c2ba45738a8e15ca1bfc04106fd0df6020837c870701041c1438180820e021c2c04107090c0e34b8302860b1a5c18243078d2e0c1a184c697061115962a285648d4b1a4435246a18d221a8234fc6910d3d4036344900ca00f1a24803502b8bb22f827ccc6951f313d9e0288f669a8b08f411c8d448d9b1b3400850298a5a1362813c06902121c243735025857a376a811c26d04c228c2810c39d0a920d8c326501f8c9a041480d501d8b7608cc118864d090311fc240802ea03716ec80d4ed1826a00e4768501b8b7202847ac50199c8a399415e8dd0a02f387c750834d1cf140560c8818b013202ba809c63f0cfd4036346868f15a9401e346868b17953fce33385ff072f151c1cb4fd18a7a14fc5f14f458cae19645d74ed79b1e094472d4d0f85d6343a72fce5f1dad157e77f855e9cb314ec6bbc4d51fe5343e1748088935f19a4174868092e7013c02882dc92b317fc22986228adb14fc2f9865f0ad9221e19888868adb07b42b648878bee1db6344876c9107227c27d88aa90bb3d1412c482785be1a023a5c64f0b9a1a6e344869a8dc3151c37046e38cc62522355c8050e9515ae01d804108c210320fcc56b00822f842d981f9202218fc2a38f2d0d5625244d790071a1d1aae19d85110a1201ac03c8f670a8e32fc355885909da2172355c88303da25cc276895883f315ac0208be10b66221c6bb86a700d6005c03c90071e5a07e419d86e11cb61aac431884910ca173432783111ee11aae3558311117a07b443b46ab8bee1a2472c865b03da1aac4c388270b9a1b8a6bbc88700822f84035801700f23cb40fc86e11aee0ca419588429aef01ac03c801703f235dc43188650b9a193c805830d1ee135de344803d007e3f4444682892016196c156830d1aed3f46805830d1fa1402e01e803f17dd3f4672c81ed062e395a72cc88b0c9e403271ac64f0b9a0c547b84887a02201ac03c80171e5a07e4370804117c226bc3318949035e06948054883910613b444349af80d601e400b81f9007e010444d8873133626bc19d88cd064e14f42f9865f03da396471a8311045e15447ce8fd10ad9404601e803f2009403e7748350a01b222c44685cd1ee1402e01e803b031140261178f9c8dc319943704f318bf6187a3b6c69b1e621db23d1c8050f45401e195832510913fc64128781069d3dc63448f710d353b462488ff09cbf397c2b48ed0a00b0a2418b82aea00708ac1878f9c92f709844bd50018b6e188a7f4cf2f0ee53c16782863a9e5b00f401f8829850e3cb23a8c8290ea13cb617382ac8ad715ac01f8ca90ad601045f089931a3215446964e5d840a32f271bcfe900d1258e2ff84590c3925262fe86ba8dc317ec2ba456b80822f844c985b30dc2270433185fd0cfe1aec25e856a922b11bc3bd456b8a7a01ac00b8019007e010403c807b0a22145c28c833912c6252448a839910de07e444b847b0bf215cc4d3838f03da15ac71b85511cb925ee11382588dc31b8448a85ff0c3a116422988f912f613d449b46e180822f844c9807500f21b844d385fb04de187a370c5d10026103c0358075017e21bc00b80790ace07ec80086e1112e351e33482e70d01)) (q (ReplayFast.packedGroup 6 0x463e06a80c7185946361b68cf2a31708441058c94a31300e401b8c9ea30f0ed41d88d12a30b032c0698c10a3071c0405b5181806a00e4623517f80920114610517d812e02fa8bdd17b19ae081c65e517b842a082c6555161877a45828bcc0ef1da13fd608b8ff5098d45de0618f8aa2eb1f14266517382b207028b8c41f073545be2a88c88a2db04ac08b4c5f8096011c62f516b8c7e191c2a38549097610741cd5157a2d2455c64751698a46148469151679912124464751658a8a15241c0515fa2be31f28b1c7430dcd45862a38549094e0e728afc5691915457677c82f6a2b70efc1bf5159857a313a8abc51f191945561df838086eb01a43bc8374a2a70efc07183fd08e545462a28547171a2e5c2be8b92a29f33ac1a68cd6a29b32642a88ce4a29715142a3897512de15f44bb514981c611b28a1c63f1f7545061de867e986b086c0fd40fd808e03f46b644b9828612b409242cf86b60e020ebc78d0f8903f60248d7d0096364c61a8c3301fa050c25683bd03ae049401590f50ae20e720ebc2d105961a0207ec2cf1aea01246be804b1b2612e489e80491afa012c6c98c351866075c015802901fa07f425980870739075e09f80491afa012c6c98c3518660494259819d03ae363c0fe821b043a360c1a08d84897301248a18d7c859f012c6c98c3518660b3c25991410096364c024913d1af912ce25984b90c990b3e0248d7d2292012c6c982cf03ae44f40fe5149843608746c1834d1b09451e39491458e1204228a0c0491afa450c8a081410d0d450e16882cb0d05450609280290d0e44fe10e81fca27b15c433f513b84ae391289cc21b0af144de07080e9080d44d633c864c8c33186430985c0a26716343a1870ea263196c7a6512f835e0c2288ec6e11e6244bc10d911ca25f17ec30e512d8e061c92895c4e10f9a20c481651298baa189e81986a88c4b189c2d38624a24f1774230861c8ff714fc3fd44e58c961394771830aa24b40d47aa8f5c9c431af44024e139c1638841a08e12a24713947b150638cd21a5c83150318eee40c2890c1fb05a9447e2be85e71eb94476074826ea2373d342ce82f6a23309b41224f5d8b963d7288bc59f05ea202a88ac7f50e893bfe77f8384a22717a4192909ca2230c941159098922b24541a7510f850e1932886c26d069d442e0e88f2a9f1b11447c651098c860aa23ebc7d71001441e7738f4ca20b0a3408782aaa20715f42ab51018c821a1278fc66905ce3c7a87fcf530d5143f60a484d897ab11f45d64b37966e2f5287dc25703dd43e60a0867b0aea0b2c87bc12521eb03fc07e864ca1e71e1438250f1a1ce1b52206c5a70b6a101a202c40d0b5a1012398c0d30e621122877c29504620c22867c3a506ae042c867836ea1db034c875c72b038143a6160856903e5439e3898114a1cb00cc06786d4a1c71e1438e50e186560c8c1938a40a1bf0dbc3bc86faa1bb09c474950db81d211ca86cc0e308e1435e13b90d5810e020c26c400d822a00340f750d38dea029a868c5a70b6a1022867c7790e214336043807f08e11b3e04986cea197181413850c987561ba2863c28721250fee1fd83ff0b810b6e1078037008e04b47c542d385b6190c169508f81ae423a862c0dd083e02fa861c0ed02151bde37b810aa18303bc08550bf883a12d41cc50bd8e2a42ee384810aa173001c05350b781da42d6085870721671c4c3f950b183e642be3768732a15b1ce438750ab857a07340f950a9811642a2838c10920e2045a854c0b7214a1bfa853c0f102aa045c38b8722a14b3f3405350a38e3e1bc27d0cee708de3e82850c77d0ef63be47738fa0a13f192431f82d8a13b1a3c84d87d10ee620bc7d0509b8c6218dc84ccf4d212f3bec17b50958442078a849c66905a94246095908701e21c0438b8116a11f025c0574b79a11e2e0c2768b78a11f13dc2788bb6a11b18d417b508b81e20452844c0c7018a382a843c093016d35c606980c91ae142161d98d24a0f3088c83c4cbb9a3a32ec2b48d28a107123c085508181c23eda83fc6e70e86163a83ec5d50ca21a6a83dc22f04b51ac61dc86b0a0f3036c1375077808200ec2035075810209ba839c10920e31c2438a506f8bee3d32836c431162d41ae1088f8aa0d30c1418386430b6e1aea82bc5cf20ad1bde37b870ca0b719a482d50678cb21ab282ec2e720b9419655684311535418e147864c872f180c3388396a0c3168c17f505f8bee3e0282ec28705550a4614881faa0b70b9c3415059850e0b9c154505786da1572790c3171e41415618b904aa0a7407418450518bc22f82827c097005d41360f68258a0970a2418248038bf2200a824c6e90e013dde23b8f76a08f08740ff504584c20d3a821c289055541060b38f62a07f059c5d6503d861e08ac17d503b8512193281cc6651ed540de1af837ca06b175418a869a9fc31e0c3d54f6b8ae615e42d38f6b1fc23caa819c7590d353f860e885609f870d6c1cc42f98d363e7c17c4faf8cd619fc7cbc6010cd60ef42b94e2b9c6238ac2098d749e671e5439083709e370dbc775c77900d13b962ef869e86f717841bd8be0903b202c41548178bbe2f8240ac3170611204e36886fe902304643eec7130da91ed63da87dc901f178c35048058bc61a7a3d0c7a10f72126a401c2270fa11ac61ad839c8ab31a242ac45958662) (ReplayFast.packedGroup 6 0x2241dc91f11cdd047e90c807d1cea48746d48e07023e39cc29280eb091e3c8a859d173014d047e86280fb030e36a486292191cee01f473a83b7243a03e4075801d002a038c8598e6f092247440258e710776047a90cd0c5242706cc6bf80c5033e381a8fec3bb083e0e62862ce7700fa39d41db921d1b5203e4075802b1ba2011c8628e6f0922474485a8497093239c422dc45b077639cc06980c9243143166e88e7700fa39d41db921d1b5203ac86291cb891e42d28e2c7c509954316023803501f203ac0158497093239c41dc839908b6103c20e86e923a239cc3d584bf23fa0f9c22447858f0a01a2859c02b20530efc1fe837c8b0f42cc36a446387ce029a22dc399083a46ec73980c91afd01f673b807d1ce60ed48148e0701a6471473883bd243a36a401a80f90056129c1cc840f08b6374407d8df1085235fc0229049210d116e069803501f203ac023902686d33e2c39681c080fb47147388023218a36a48148e07238a39c401583bd243a39dc01a80f901d6007400a8d7f008a031403e808909a60e6420783691cde0ec4813436986fa0f9c1fe90a91a9501f606283bd01d600ac03e851d08c63c8c1be84931cdd01f603e8dd101c6352c04580c5008a00ac1de803501f203ac22d840f07320e6c24b856722da1c6c38a87190e863f347c580a706d2161c1f3860508d5116e05b87010e2e3bf424b87f280fb01f41de802b095a116a8e2d21d1cee36a401a80f9243e39cc1e191cb1ba2050c8f680c121921cac8e291d8a39736a490f8e730786487407591cb24264832910c67721e9487e8148e0701a6472e02580f91cee0eac90e8da9006a3e2c38680eb0211471628e90291c0e48740e05029a43a39dc6d480f9003a00540a692151ce60ed490f8dd1008e40a473891c5239602246a580c101b243946bf86fd0826022c05b51c581d60f0473783f1238940a61de814d094e40a290fc14d003a005490f8e71077a12b404481c909b1487e07d8df11cee4854739814d243a36a401a80f9003a0054015921f1cde0f048e580891a96030404690c90dea029c1f3837ca43f03ec6f883f1238d48766d48129026a04cc6e88e75243a399290ac3c3242948766628cc7243719ec87a5219a406381a1b4c3e7074615341b4837f1cdd485e02591d0823f047c044445b8732116c26c5215829a039c8f652138566044c00e801500520304044814f1e564062908c49306e5481e8718394a3232e3c08a50bb829a472a264c4c921761f020ebc1d7098d03e607c8203005239dc1059206a28f451c0e0429388061bca07cc669198e3314149864d056603e48c88da8a41f39d433e8e78a323018c8c88dd101d648368398114a417007400a83bf12a9481e7958e44a32339dc8c880ff198a331c10882171c723994332829aa323080c0148e770416085c72291911cc947f6248837d1cdd1b4e1ad83b906f9037e06f819f1ba1037e737814d0da636a406f8493025203b426c83c3077a39cc8fe8e708da705340bf81731a9637c404686d309b20f0c1de8e731ce2033c8ea92028da705fc6a581731be202340788e6f07ee00e424b84a71ce20e941ab9203008e030c05a80a70dea1e0c38b86d3072a04740e581eb0ace0acc1008e4481bf481c37a80ed0252041c24b87f30e2a1c24085848f092639d473780df2407068c6bf40df894e39c4296920301be37c40ba8d4b0186029c8ea80b707ce39cc20791e681bf480c2538e71078214b40a8818f01be482c0648e7307fa14548f3520ba3aa02dc739840f24130ff4236520781da04a438587170216045c2478493092e39d4737814d0a5a48161e084d8a407022c0498d4b02ea37c2900c0cf07e6029a8ffc17f02e6352c6f880cf07ea47ce04680a6a31704c48f94fd582563f5408b50bd825242f48c551fd87e2433a8fdc40f084635fc8fcc08b018602da8fbc5d90c3d1b8e36086e2a3eb0ef41cc51f381da3c8a8f8c3f106dd47be7e6872107ee0dbc00580a6a193012c86451ed802a007404451eb8026006c044429b853619328f4c3f7014d479e1e180e708d947961e1841d094e0e628f1c6670cca0e728f0c04b06ae3c6a8efc29d0c9947761ad86b1073243063018574813b04c4860409b813602742e051db81da1c2c08451d98786050c25584d8a3af095c05a51d5882602da8e9c07f010e02bc013837ca3a300d437551cf806a04d41d986eaa39b0d5c2b48392a39700ec06f8088a3930f0c29a84729fcb0c941158fa09fc70d7c1c146f39fc61bca4b1c5d912c51bce3798fe509ee13e45804fe39fc61bca8e3c0ef238b124c86751c38932045a126c0ef0211090e121859704993f5e290848f03823f5c26351c180920eac2b486e70e7607ca8dfc037025e011c1db906aa37b04ac0788fd502293fbe0858fef098d46ee21483989dfb020477e51b9840a07340ee50b7825242da8dbc47108da46d62ee840a9e470704791810aa3670ee42148fc2804b07ec01280bea36300e41d78f8aa35f024c05a51ad868a0cfc66251ab8aa22e028d4d1a9198a0d3467151a986920d2c66051a7813e3d628d2c0c52121468e0278051213d46860368276a33f05747ac519d818a30b28cdc6071919466661d8135191d465e0998108a32b04a48c5c0ed0229461e8c38d17075a349272ed18b1cba329a8c9c1390262312a8c8c2cb03f9))) (q (q (ReplayFast.packedGroup 6 0x1d7a92bd257064a0c845305257957e0ca451c485d8be609a442e50e98bda43a2926c10f031521760f6885d24994956188822f0e963e7c7ce525386221a6c40c846f064a196c7ce859d206548fe40c859d247d3e561348f94a4a317dc1348f011f0144561328227222a0922927c74f104940ce8198f4c9fbf119c7ef524d8afa15b2920c0110e4a05528edc12923b5414e34b90529ddf1a2c77752278b8e490290fc131243d075e1d781d69faf04e47eb44c9826a13228f0c3a523c10476096811ca383082c8e051a180e24682791c1311e4543e62a390f8a03b1a5c80e502180a640822cac5f70b293ce632d8f38a3ff0edc91350f58b8e43d2874c5c721d13f961878fe49fab03c47ea51ef81e247fa3c6c0c90f19445e06591eea13704ac0e045a18b42445a2ccc5992135478e13e91e2a26317a4898522f825e48ba001c03f000525560278954a49704cc126520b8192482a8eac0c923a947361d891cca3bb0ee48ee51c3825e470a012c0db004942a606190a886b315041ac523981c248e291bc143246d492618e86a4a3b314a48ec51e78a6e479a863c2e7218d1fee2f887faa17f0eec85f5247843e078a844c0c9211135c606a8d708fe704a43f947d986be1f62922c2231e79490e363880481fb011407e42cf87720b3a8bec0d722f940c61e091649f870ee47e145b38b5616ca817c1d1205d3c9e1dc8f269c5f00fc7174f39865e40c479c51e384560cbc17b4eef8a7e3bbc7b7428d851a478a920d0332261165e2cb85cb17093fbe09a8fee838707140e18088a47f11bc17b523d8da615ca2cbc5d5170e1b142e88b810baa3b945c345918b22165c84c4fb184463ec291dc37f004e02ba91cc21f04f148de2578124a46b43bc795475b90161d6c161458786fa161c1c052338e421faa918c3bb083a0e7a917c49901e20462338c6710af1021604380851e5600a4092522d808e04bc374522b97c2078a83ac08720e948a63328572a10703bc09a9082a44f085c09d86e880070dec71740018002000c0aa52259f9a037a90fc4931e45486e12891aea4270d346ee411f81c6047a907c3e70da5480e0738472a3f70ff436951e3851600ba139c0e904e546ee211919181ba11b28b8c5ff07b217742e04955827e25520ebc1d706dd40ee34b903a82cb0594881c1631eb143d613690351eab3d5430650e984d2182a873c3bb0735431684380f12321430e2f6825aa17b0cd482a50918a7e179c3fa50198bbe1a92732c5af0d4939164198f809c7317148814da98bf615ca663c19909cd15c61e0840288b703b485e40f98252430a03ecfcd23e5008e2ec8560800b01f473880231ba20014043802b198a331c8f190f480fb01f41d58e7680fb008c6e880f31b5200d407c804b00fa03ec6f8824d0e1a484c7c5411f87fa02ba03ec0231ba203cc6d48cc5198e04d40998e7524363992011ccc5198e008c094812d025e36a4732811f1ce9008e03e8e75004619dc73c411d85ca439c3b14103a2c6162a011c1030046125c0028087010601f473a86810a561362081d20f00fb008c24b8005010e00ac24c8e710732109c1ce807d043a478c2ba410187ea037e0458e4480fb008c24c8e710056001404384970732107473983b301f2011c22d807d1be203d46d480351f161c640808103073a044c0758cc5198e045480c85710c9901f601184991ce200ac0028087092e0e6420e8e73076646ec6bf840f08b6011c08980f901d6421c38087170dd2045401b8e390442086480c402381be39d4097807d0046381c002807f010e03ac08e8da901ea05fc6f88d4b011a045c38a87191f9a1c0c29891fb08da0f9c7229202823b037c73a812f01d6123c08587070e26037c73a812f01d6045a06fc11d1cca04b40118e0700fa14dc0028083010e03ac0ad84d9022e1c5438c8fcd0e06068c6f885371afe024c28a91e707ce39146a583fd01bd391606180a6823b008c703811d034a39b208ec005043a39141108e39039a39dc03e808701f200ac160811d0e361cec0f990e921f6159c73891711afd0476075811c80fb39cc03e8129025a04bc6d48e651cea331c662811e8b0f17842b0407d8b0e36a4011807d1c0d161e01a804701f2487c2c390c51f15161e0648d7f0046068c7034023808e03e409580231be203d46d48035212239cc06990c50b0d487e38c87f2a123008c6f880f51b5204ac002808701d600ac8b687151f9a1c2408584931cde0df41f383fd1a96032c053808b035a35fa011d0911afe487c7398423000a01fc01180bea44707340f7521f81d6034c2918fd4a43b00e41d68f8aa1230314848840f012603ac8b687190e061c543908fcd02560014043802b214e3f5490e8e710732129c2908e74a43b1474049807f010e482c739846d07ce029c6a583fd1cde0d5c1d284e906dd47c638a8fcd23e148662079086a42f0ef4044520b812647528ffc08d0066034c09580470daa3e2c372871f0e5a3f340aa81c123e313ac05350c5876a39da3c6c3f52151047e33d80f680fb03ac08b87151f9a47fa002c10f01f203ac00e80151b5239dc90e807d1cea0edc8629219023e04fc0028e7301ce482c0448e6f0776124490b8e70800b36a403e8e75091e431408f813f243239dc03e8e75076e48746d480f901d6007400a91d10216012c02280050e1a39c46bf878d01b2) (ReplayFast.packedGroup 6 0x2be2981c31320f94c062e287d0878b0e0c1e240258436009290dc0c724354bfe06281c09deb0c9477a466d8cda193297ecfe50e891afe2ed86bf0d3d1fbe7cf87eea5ef175c97b5271a59249c214fc29f0c994aee77c92bb1dd94136113826120994bee7738744a5f300fc01e82aea5ef17d41e4909c9bfb3df46fe52f5865641ba777c5ef1ddd4bce2fb8a16a47b17ec91e47f78a7e17cc0f687f6a47b48f45f052f184da098451252ef8bfe114c310459f8d16167a929c59124a5446e18d8f7493f7172c7a5463b8bee27ea2cfc5990c7620343bb882d223516662cf8598a5cb4b94570832b13cd4bb616f87fc93f717d44fd52eb9d7a3ad42488db8a5d3175418a9032a17b057c85e52e782b60412972c325064628a2971c21b04dd4a3629f83d325194b8622f8380a5bf059c77152dd867219bc35d49498cde0ce44a452db88ee164a83bc07b008200ec03a91b720ed4b662ee845324dd37f618a8dfca5af114c1ec8406870b0efc1c252d58a463a42969c6b703714836076812924190afe15f880ca5a3044c24e52cf8c0215ca93ac26924e94b361e08384a51f4a3c08b52cb84d217b430652c9808200fc2b25271a4e21582963c33725614b1613682711ce90d8e3648362a58701b401752c187ba102292ec5d5206a098411392891041440e29f85f107a61f425b1c5d90c422d8c2b050458cea3f1a6fec327208937b66f68df1069a37f20b6c63f051e0cd492e816d12e6440a95ec67520394aae38587aa901313ec2788b2686c713fc1b1459386221a24190827d0cc2164c404869a92d311bc95d436392d20d8c36184f1179138de3338289203a20524b4c4ff25560d8c3618969064638da955d2ab06c619444b4822b0622171c34d881908de147417d85c70d3620943c088210d5609b495e85a4a57f0a3432652bd84920d4c09b8914a577167c31b82f68df30b9437c80a6a5731b34378496989fe25a43618ad709e20d8a4b4d2b312d14ade33482e70d094ad62a88370a5670c7c958c15f20a94abe1da8368a1eb135c26781249c6f13c450f496b94de0c9c50f49698d8625a41b184f109fe2b5a4b4c52b06c61b0c95589690b8e19440b383150d36208441286ab1e5e1f243c08a33069e0d4c16f813712d617b412e87ed044e43a487a820904b609241da80d301be00cc71b496b93ee44045d64969a5560d8c361865109e225a240ac289102925a62e3896912d60c5413690350b4a208441286ab1e5e1f243c08353026e287c2f687ed044e43a487a820904b609241da80c91c6e037a956c3b50dd14aae27d8362a553089c88c52a782e249723b5c3b508911be63b586f88d9f1b3c3d3425d8092011412e52a58c861a12951c42d21e94a861a78353076a085c069813706d14a7e7cf9034a53b17e43e8529b83b209123a0c05100a615ea0f7c1ef0e821c6294cc26114354a5e19381ed0fd94a560e881faa4b70c5c82045a5a06a3df42d25147816e44367ec81c0922b023406590b28feb03bc09891468b4b0c5488643638d921b0c363836309fe2f2a1b1d29d0d864a6c94b86c704da0d8c94a822b137e270c1f38a3506461fd417b862f0b491fd62f683230456172c3b9846f0d563cbc3e4877b048a498c83d860d0c160d3c1a9820f0186037c1da81371c6d169694c85ed064608ac2e583e70d1e1474801929305ee2a2c31b89150b4a15840ec82450e8a1aac3a787f50efe201c1e9834f06a6183430587b3826e0ed439845a5838e4a8433481510bda172c5f585a5253e06222d2c5ed0b9611e4083818524f62da41e9880324b616943d9874f0d0a091425e855109294a860a885ed0b96063494fc4df0146445248ac6690bda172c2d385e117d6141c5b483d324b616942be86dd122a2fc294ec6c306c60c3c94a52878a7e4a1a94dc6c717e54a6619182df05ce1ce413e8a8aa52f1b1c94b4f058d1e09f480186611e094a5e3618b3f09fe1b0c2778bcaa52b1b1c5785293864608bc17d5291a1520922947c0110e3111f623e864ca51b17c43fa528b8ce615e270ec381080935661a3834d1c39355e6ac83f11aad4a263558248a4ff3cbc93f87eca50f19744064915a4fe096239cc22f04d2245417b46d78e721b5a942c6010cd615d2941c3c106f943b637490eca50309b41a9527f83ca15d293ec3eb0c1949ee228926f87b21022852d0a50dc93c4e2ee8f12a4cb0c9c1a943638d920d8a7e7c5d70fa10d8e36183629f0717ac7c14dbd892636f27c6c0a324c51d6e29f865f03da1d6a1b1d26f0d8e2fcc9328317051228d4113836305ce0aa4717885d866a431a1b1ca35138a27048208bcb05122fac545885d17e2151c332903b1f9e057c18490530b5e16dc2df8573059e3c5c1b18f8d073149e62d385b5080549de1e083809ccb399418452758bda182a937c317203249ba939c6650ae940560c880e120293bde2f08be11dee1582938c1df005d49be4e289c12082057c0e38bcb21de27144e0818b031a13bc59f80ab021e00bc1bc905086bb0d741be526d80d21e242244e7f8ac2158c1dc835b0bc20df26d5cdab091e39fa935c3b50205499636183170d8e4992934c57d17e128ce13682611465499e18d9018a4cb3dd492f52638b960922930c15f24b9497e545832714693bde0ef8ef6a4bb0a3c19a830aa4b73d7492cc7f50ffd1d7e16182591e5e)) (q (ReplayFast.packedGroup 6 0x3ed61e18fb4a60f3e6c7ad9306a7170cac1348e82a57b4e2c19a828f0cea25cc0af92bd06154e2e0af803b00820cd4147850d060a0c2c2d785bf0a060c6c7c9c40b0de522ee05f81b8915f07b442548a180e601bc26c466b8bfe014c02683d91f25182630488a70cd601bc039851509b1182645086090e83177c9244609881e19ac03680730c1211c43a088cb0d8a1d04465840f00e601b4335860908da11c42ee869e8c131824450c8cb0e8319ac35fc8b509ee22ba304c8bb0cd622d430488cf0c022a6435e86bf118610e42be8ede8c1322ec3a0866b0c1222d428688b309d222ba304c8b500a60144458902d0d8a19dc417857911861f2454c85c50c111d06335806f00e61364457850d116613bc450466b8cd613fc459466b8a564e2a300c6010cd61d029c5c8af09e213bc46588a1900a22827d1c3bd097212b401583989223089c7d1490f9222243c0175389902602da564c50d1591451e0459146a70f0d2c1a28eb2a42f014c90b47618bf209f4190866103da4e043f087e71df21b743b090091e8f3d1c7a151078be6441a830c3130edb08ac19885f70ed91dd632c87748b3b1d543f1856e85ff11ec3ba906105fe20ac2ce8f4ca70b0eec1ce53838c5e1a6a9c0c65d1e814afe34a85b907ca4afa9bfc4770cb2167a989c65f26254c0629e9300a51b0c8c74152878156102a17ac47b0d1e4a1c17a928c92d31a3c34d8821103225a49b2509784560c4c192876d8eda4dfc3179096a6ff3d34314876ca3c70c4c8f1537d9f5207ea9bdc5c70d350bf631782fca11b176c34f47cf8f9a20c43e787772119441e196900903da3fa412c4f91a05e3cac10e82a8852b0a54118830a9efb17dc7c88f7d0ef618a488347f7844e09843fb52d784762ffa7a0c5f11e8148fe04c802e88fb1a5423e4633845618b618782f68b2318e4319862d06220c942c892d7247e1a6a9bcc03f007a0ab29bbc15f10294dd6882810f212a2fba73fc66b0c0239fc9674f6b9ed639fe73f85749f0f17f47c34f8982263e227bed0351efa3e429b5c53d26d541260e9823484eb17b4824804504e94dce74485511c794dc606d92e2a6df0c441929032a6db0c44552532da65a2c2a9b5c5d110051f4e19487d2a11b0c9484653698bee0cac7c047598eb23e029b3c65925e942367c086ad0b3a42329b2c22f25394d8e230853aa6c305845d6535f819606f437c507381da04a4839535d8bd23e02949c265218509d6117831104d21d2c13a825aa09309a42f686890b8a14f41888323045e1d2c4108819104a3cbc3e487d108de1e047a1907b259649d4949834f06a6082c06484110b06421c09b9048a60709c418a8e788c1315f43044dfd9bfa40d23f7c7ef260549462fa86a88abf17f4331855ea2c7458c2c64fa7877a0e726f5c2691f052bae33386848abf17648fb867f0abe1874574cfa70d012b6e07282789573104c6f54aab9ea62b1a54ccab915d22aac56d8aeb24862a62575caeb26c138863638ee495d72aac27f8ada95cf176c9b14ac784da3e0a555caab09ea2ae2555ca9915564944573935d158e3b9c9868aeb1c422ba2928cae91532178c9b14aab95562a62568c32b24a12aae3ff8ae90bc62ae42748ad10a22143c5758aab0d3e17d43628ae7087227ea574cae926be2ae427f84f115a14d769ae850315b54d769ae850d15a14d8e362869ea6c313bc5684f4983b23d229afcadb09ee2ae29aec4e91571075610d81d51e55003638b873f00194d6e04580b4a6b30f04020804d01b63ec29abce951b6a12447445355868a3a9a375c13501de1baa9a9c3d908a6100a96fd2df0ff14d46008872502a54d3e22985ff1f0d4d0e07691d0a53f4a7c801528d8d1a4a3295ac3b125693c4e34a8f12a0ef1964995456b8ad641da82bc65320ad4c1e32b930682db16ec0b647f98636059c9a187f8a1e30124878534d82624742501ca15145e0e3c501531384fa4c4c8044757845e1d5c804534b89e213ec5915349878611b2967c66b259d4d1e21684089cff40bc73f5345863a1a8a24fc04b008e127a964c5df25914d0e2d686a4a68313d459f46098bd610e4304533f8126429a838c12901da41c299ec22f05ed3e0e2e48f82a6772f0c58b50619df23d9483053398bfe10aa99bc4390c194cd621f85c90c193fd60978ff4887b10f420c46d7806e1b5c8dc42c58092011c1625061a0c213823f5c7350fd54cce34785f7045e1f42947c12f251d4cc61db86e8a65f3d347b785f516c91dd63bb88330eea1f3423d8f4d0b361382996c43316914ca61159328a65717d47a653278bee4c9a929c27d065e494a994c5e91e714c9e2fa8a02a64b02b40c8532388c21892240c0ab02ba06321bcc5e117c20de42b081df1dee1204146810f02b60484082532181560f7c2044f618bc23d84990802e827b04f4092532186f2100a938c5d924e14b5e2c89032848f089c1328246a0a70a2482952278bd2489a83bc5dd008200ec96b9076a63f088c78c531d8b92099493e8246a63717a42fa8b58a633013c02681b8a62f2f843698f6aa62b08ac79c531383da1dc43ae82c2a6230f24779530f828204927cfc22b06264c0c7cf82f69f9f0f247e7530d8bd23d5a985ce2f05b1426619885f7045e426294ec3d325394c262fb910686cb0de41b253078bde15ba443c3130456175444353058812) (q (ReplayFast.packedGroup 6 0x31349d58cad091633f2656d3ab23da15543628cad189a0b548af861b23464efc11e93bd847e325a8d1c5bb0c9215140bc8309234615442458ca4a2bf16e42d4915f277a4efe2a28c010aa20c545f5515f8b7216a40518407047e457c18a8b3ea75747b42aa86c5195a327c67993ab0c364efc11f8c0ca77f16e42d493bd82f2100c9ddcf990de54eae6798c9f0472332a8f6c649197e0aba690c551194a124461e4cbf8a8a152c84a4cad8aaa1b248098c4d8cfa053c16a855502da18fc2d885a90a8e152c2a4861d0c3e1a847dd822301d207f48f691eb03f200bc90b89b30dd732fc2b48d2085ab34b433e8d1702da151c2a58d290dd607f465e8c4d05460b52626cd2d0aaa1bac65686c900f601cc9d586490a8a152c0f182af021e3d649d38bc1a50e1bca375c2210446329c66b8bc1043a32f4024822319ae088465382031a2e34a41d7803927763134248826b04761bac60a817d18f14eee1118cd70442329c0c2823b182932b69d593bb028e0a8c680803d0a9615140f18cad01120c544e24cad821e208c0548caca777152c2a3816d03fa32f46948d1705ab313424882d5141d4eae696939b8d8a15562a58545212a1552934c5450a8e49a22aac5a927564e6c2aa9395231b1a943654555a73616a435293ab231a19f42aa539ba756463418e86cb0cfa4e542aac5450a8e329c68b8d2909162e345c98b990aaa4e6a139c22304e5459e8b38c3aa31b4eac8c692c30d9546368c693aaa76334b468c855119514eae9d5854702da152c11181fd0a8a34b468c8ca9197e15445f28a8103da28b28b7d16f19214eae2a28d2d1a3232a466d855117d209a45165371a756335296bd17918d5450e2dd864922850b565c981ed14c105a60b685bb0c92152c2a4887313b621d419089ed02d20c2a0b6c2d502da1b149d652c38b5249228d1c30f15c9457e6518c0107e6327a8a6cc0d07ea344a7fbcc7f04723212656cc15194e08fc68042d585ce0b52636d3bb17fd208e2a5854900ea4b0a3d7cc6b18da0d3463342d58f5e208c65682d50c920ab48cd81851fee453466b514f90122c328a6c34d25ae31ea16accad0f5e0b546488d01069233aa16ad09f1046468c31f864926f20ab40bd810f030a406c9b881b105a932b62a3854b195a30d4656909f0c7e19240ce82d4a2430c3c5784cad8f5e208c8908cad19ad4486411864903020ab27fbccc1193208ec6034ce7841e084c64b4cad994e2f0611c8d009047208c0b685b10b5246043104823936232b441149b18c7e1a12411c16d0f5e324431f86810c36453a3d7c16d0c7e151c7fb82e70d0a1a0425e86c917824484216861b229a1ebc4d88bd9195a320463f83470e96208c36f8526995b00fc1e191a30c7e1924073814d011208649d882d4936318fc34287af078618fc32485451c5e0b5416c91c1033a457a3d7c1d90c7e1a141e1816d0d02186c32785cd0d9219249de82ab061a1d2c41087db0aba00e41d8816d0c0a18fc32485450a8e152c0f18e2f04060b648e08cad136216345ec87af037e06f40344cad995a0d346668569195532b6656856919cd4ef60dd82a72335453631f82e70d0a44840b686810c362f043249059055a06048a653bb98fe08ec63d514da06245348b7834d22c7325c2a88ccaa2432f040b6863f05ce1a142d885a90c42427c89091c1230240c48b153b98a46346a92ec31524b9458e2d885a902da188430285470a9630d48a69187213e0acc31f864905aa06748b151c18a8e1524256839ca24318fc17386850b6216a40b68621213e2f0430282b30a8e152c04383a307820ef48908c35033a46048a69163842e46248b78137192a01248e08ca31942034c2b49162a38315440e68d131a22034c8e04c95992a154465a51218c7e19242a3854b22414ede27b84f916192f067fb82e7234615140b6863f0d021b245e08bd2a76b151c2a58c34978315144cd8bc0a767059418553af877e45927f8cff10e95450e0b283089fef05b431f85b10b5227144e093af0c3a187c4d78681228603a47fb53af82da1b249d7509f8a8e152c61a909ea2df45bc63d53b1833a0b629d7cbdf138227149d38bcb09d22e62934d26917d52f0627693a717814a1e2dc85a9250d4e9e2a58549274d4eb62d4869e82db0b9c0b653ab987e124466553a98b52060c35253a59952336c11d8c16a737179c892515186c62e62577c08104f105b631f868115de05b49cd91a30c7e15142a585490d0a1b1c9d29151206209b41388c97199615444cd8bd309d22f049d3c16b1f314e961388a3319ad4e8e8a78c90a7430c6c54c539f8c0e336a9cdc63f0d021a1429586caa3531a0434284cf0d9505b62a2854b248e15142a581e30c9205b431f821905aa0b640ce919ba3523214640834718fd05b6577816d230209b466d51818a8a152c923416d863a05b259ecc91233631fa0b6c63f0d0a0a9c0b686cb09aa45948c086cb15de18fc32485451c5e0b5418f836317322e3455f8275141d05b601f816c95df2cf457782e7273a16a47a8939a967b0b9c59e939d063a4e6a9cec63f0d014e6e365918d86c62e5a59ec54517d20c3c173863f0d021a145cb83630d963c0c818918d16794e662dc85450b5215241df939788120e0a8d3c0fb234d4e561b19150a7270d8c3655391878611c29c7c5af0b6e187a9c6c0e51f6d) (ReplayFast.packedGroup 6 0x19f468a848f0a421332671cce30e1203e42479158913b2a14665889d02ee05d4679823d1819327e0bb8c88950b327c542489d913a303454290271996327e11180e904f2186c68c489d98e603bc6718709193e22746444ceb809233ac7dd8cb4993f3ee46658c9f01de45146714c9f950a00ec09a81291a2a31741e189550442327c0c1823919e53ee6542803b01de338c3848223021204d40948d1518ba0f0c4aa4c5b83660412542c107006a191c324854b0a9237f465a80491e163ee46658207150a322409883451a1241e41288c29009a4704934803b012e316c01752699f72332c8138c0ca3833ee46658dfd196a00d40248f0b040e2a146448131068a342483c8251035630a283cd1870dd21c041a5902719e630342dc85a9080605f48478c73235e30a2542cfb91996338c38485b90b52409c606817518e64ea42018f9921062a1437950278a8a152c11d90269f7342046069079191246047dc8c9ea0f341e46149081181a022c6718dfd196a3c2c02491871a263f3401a81312302327c06f82050dd21cac38080b708620702810c0ef11393ee67dc823f19e53ee66068ce31e163f340bb8c73229a47ca785cd130192033c6148981181937f610e8f6699c71c546718dfd1f75338e38a8107006a32d40248ce318ba04a47dc91c10dca408468980cf1e163032810cce318ba03b4810871507860eec9ad8d149e1719242a2854b01aa034c6658c89248e3c2a810cce318ba1c54076863f0c9219142a392691a2a45ac810935ba3863442934cce318ba1c540a787f323db125c29484d8a38331742a385490746345c1d58d11073a125c3f9517581864d6a671cd19196a338c6658207009200d468b8cb322ea1b9406880c7234732240cd8c28a2eb04d48acc67d1a29338e68c8223196a012401a8ce31a2e19f41058d15026a1b9406091591a26457e30d8276a2b319242a2854b01a6033c6448c0d212b491c786508581a60702813d095193d3ee61058d169e43327c8c08cca9bfb0b2c159919518b933be024820b0dc933ae0248047196a0b2c62e4ce39a2e32ce1d1855507562f968e08d10951303b48134a859a2a14e468c4a418ad2345a4e3c61b04e126062dc85a90806423a44ec131021115667dd81fd19ca0d3466542d58652271a100c5470a96095c1008cb482db03140688c2282d305b416a832705aa0c7c0b4416d82da276c0b6889b113a0b5418f85bb0c924ecc87042d585aa2f922abcc41069a30fa16ac16d1302151c542854515020b542be8a890d8a2a2c3648a7902da226c44e8cb285ab05b44c0855715160c7416a8ceb0c9234041a38dfd0551155e0b689810a8a2a042e6864f14820c343a588210fb6155c671816d0a8a2a0416a86490ab1338e1b3816d0b7216a40c28c1508160fdc5284a4182da260444d889d1a020c448a18a40996713b49d38a6e83fb151c2a5821b03f932c66588c8097cb0b549ce4a2d807a152c2a4809f01ea00ba4c0cbe5062e26046598a350a8a28b4327929f13d932ce18e8be498b706c40824be597ca33bc62d816d0675316e5f282d50c9216ec1848ce318b64de40b24c5b809e014462d4be5930221d432489810b762f941848cb3062227b2659c5a90d4a260451a4be58b522f943528a349963456463e4be585aa19249bc831102ca27b24c0c16d0a8e152c1008cb1067632cc4c08be5061e33ba5f2c5470a9605b41008cb1067632cc0f68be5063a2fc25f2c54702da152c1008cb1067632cc2a281ed17ca49544c04cb18b764dda62dcc5b057a32c26fed18119ad260654c81ed13d90b5616a8981197b18fc818867e930326040b68fbb197e397416a903122ca0e8c1df86c9272a32f46538d291a4a012401b851d0a66324409c80d31f160d8c8ba498193020b544cfc5450a922f0c1c1498185aa15142a4838302da3eec2a3899f17e20b5479083bf077232b46fe903119760e8c3028bdf138632fc72e863f0c8e0f9c5cc84bf176612ec4c0819f192932b66568d1a992b32546454f21a2ca0b526fecbf30d9649a4696499f85aa40c480982d50a8a0b3c4cf4d219a420edc1da8d229a434214694499f8d96267c690825f05be0c542a3854517ca05b454285bb1fe20c7c1908f211531348616a85b10b524ebc310499f8d960b540b68fbb1976267c69093af195934861d4804b0c0a05b47dd8cbf1cba0b542dc86490a8a16a42a4842d07060f9c20489811e1a32524c0c1390a4a034c4c08fb8995b34942b48cb8992b31f42b48c90989b0f9c1c1499f933e0b540209165077e346c28f93a7171b3fb45c4499f85aa1fae03991648dd71bac696461f8a9615140f142d58fd60a843f582a30c3e19f42a282d5171a32b42c6c48b0926312a2aac3b1076e345216ac61f05aa05b47dd8c950fd60a8c626899f0ad20eac2aa86052736151c5f8864f02da2a147dd8c951cba0b7c5c9867d0b1a34843f48c9f0dda07346fe81f09f77151c2a5913e995b311c2478d14989b155430f86c90c3e15549cd8053189a1bcc9d38983276e2702626c5b90b52151c2a484030776114c1cd499f9a221544650461f8b5215542d8861f2302187407482230c7e3eec2a29013029e4ec44cf47eb8c7e313433f91ed054a32b42aa86c505aa18140b685470a960bb40fe8e5d0fd60c545cc47eb99e6327465883b10aa246e43f5858e995b))))) (q (q (q (ReplayFast.packedGroup 6 0xbc3238649036629060ad810493fb32fc60646cf8a96152402680970d9d267e65e80248d9f00bc3238649033606540824165804a0594367802522ca0efc2a4854500e60e0c058802513fe010431f86470c9219140ad819f203e04140558f588d9f151c2078f271916104c5204165804a15140b286cf059e322a367c025275e1b3a0adc15b233d1b3e01289fd016216c42dc85bb0c9215142a381a10856347c4cf89c707ce05d40c193a918ea33dc1848aa90d9e2d941898a9895532d841898aa88d9f0ed4064857d0d9e112a4fec545059e346a0b2c02502ca29049d789fd13ff05fc4cf49fda75e34941d585b9070e16c4058842b0a8e31245a28d0b1852052c4fe80e5186a32b465c825713fd30d60208f1503fa0f0415982cb1a463184247845a93fb342c69285b10a8a16a42a3862119a2094c4fe89ff0afa2802614cd0b19d230a41a08cd09853192461c4b45989216e42d880b1085619242a3854b185230d46568b45187346041564b458a8e243462480410fe20f04691848f168930a66928045016233448c782152062348c2478b79033a3182606d03113612de6094934294834ebc646455985963eea0b2c387085a0e9c0648045004a16a42ac8165133e05d40bf8c39138e4c848b280410a8a152c2a48073010e0f0401781e318f231dc0758c69026a123c10891d0933f16e42a285a90a924e5a0b2cc6702ca032421685b90a8a16a42a4840917fe0dfc04583f5014e0f0437d8c8f0f12147c22441658b7216c4058842d085601042d4817d0d4a059448b815b1965059607a8c4f02f230ec2dc85b1016210b421580c90a9615244cf816b02ca13c427984ed01f24aac224499f8b7216c4058842b0a8e014464a890c82cb05f4642890502ca4db22acc5b9070e16c4058842d0856191c0a884e70ab2267c27684f71681267e32385b902a2139c1c385b1016210b42158a41133e2d52520c5590b720e1c2d880b1085a10ac274899f1691271e2a28549070515662a28549189a0e9c06484490f4e1bf490542938b9a193c7b842019a5a4e7c69341a18a8a0b3a07ac04f01f632ca012c02501ea14ac68c415d822e1c743ce84ca81eb009407a852f1a3103d668a80f5191204e4012851d0342311c68980d302ba31cc44e8179185230348a6917301bd057607a8c891a26034c0128d15027214742a3854903821c9c37e85030a0e0e84688920b185206cc62e84991fa903d60e380258342311c0ae80f3004a03d4100803d274e332a0aec02501ea080431f85b90c8e16a462e84bb02ba0a4c35286f308063c5c8b5429381ea34540d08c47004a08040ae82931912148424b817b030a31cc60680cb1fa9080631f8647009e014c25d40f5804a125c2a391610956344462f8c5d040201340288c29196a1564644812b018a345c1d58569041620e436a80f50e2631cc07881168ab3068462385b90c8e05cc273829284030684623815d0526322467191611a2216e42d48547040225cc3798a41081633940c289c6840306846238025095631740ae829319122de467182010ab10a4e2dc85a90525332e01e85a91eb24a1c92486f296f300942558c5d02ba0684623803d0b52152c2a48b790d4a332a520cfbb148232d2671c5a9004a12ac62e82b316f21a940ae81a1188e00f42a5854919971bcc943810f005d2de601284970342311c0c0817b030a32246398c0d0256032c078808d022a46f48f890a692e72de45eb8b9109d22f12100c5a90cfa1a7a0aec1a1188e00f49d340258342311c01e85b90b76009402780f3033e06a40da81b31eb2322468480a1030a0cfc679402598ba03d40128c7281eb0684623803d0c7e192407a889d02ba06bc7ac8c291a1201444b98cb504020b04423402599c6068462385b90b520094149c17f0302102c516402582a2338c0d08c470b7216ec32485a9191233ac0c28cf306121a940128ccb05253c2e026904e99973c2c159812b0342311c2a392311a22332c0e0872b069233941528fbb231239748648d169e1746f4665c5210692345468c867d19c900962a380d301a203146898ccb185248c40db84231a2234240128d1705e632d42b48a9899d7322409580f102a230340c6808d019633ac08a91bd0e2a3f3437780a709d60552675c2b319d6156667282bd0ab232d2675c1a10546311a671c1611f31327e1e184d897cb186c86d4a8581e63d62516c6a50de5271e1a48cf2913b0134516439b8a8e15249c241a1834222746728213041e3c820d0c1a1113a3394099839b18ba03b40848f0b008e22746728133006a1c348c38f8a87370684689889d19ca04cc01a804f138e0e6c3868a8517ca30a402286e51f9a492c0848c7301d6327c659c54b0a9200ec91f4c9f981a453406f4be587361c3444e8ce52496069c6394a858192034c8d1439b83423c2c0d08d13138e22746728133006a3e2c0248cb50736021c7b3439b806a068468989c7113a33940998f8b008a30a40258d110a8e1524214839a938f0e8c1d983a717ca34520d0c89d19ca04cc0838649138e31cc07782ad021246043838ccb0dfa06846148545243638bc65a41a1913a041c32482ad2302332c672834d068232240d08d08938f227432481070556327c44e8ce5069a34644e38cca913b34645428ccb113a3224068813119d600d468b821519c631746598f8b0f8a) (ReplayFast.packedGroup 6 0x3b47f78b7109da2daa0fcc463019a07e420384c70736187c6668c5519aa126401283670b7216a42058bf894f7124422d461f8c3e101c0fc80c12026223e111915e8c3f07e44d844c78c7e191c30f84ba83f307e4203c463019e030c616816d034632320fcc463019a030c26381f90346308a0fcc4630186030420384c722c2223c53d93b504460f0c13b861b03f22d1253dc88f213e07f459e8a7b168b30c4615856918412cf63249378911f0f0c32493b5167a223c9bc8a7b809a0f0c31f8fc50d02186c21190cc911f427c01285450a8e306c6188c21184a0af44478a7b111a15447e2821f183d2cf611183c304ee186c61981f98b5201347d892c303f1131e1e1840708c60334061816d0182307463f842308e2186c649440788c6101c29480cf02da323429c8d26880f118c067816d0c7e191c20384bb0a022d1459e440788c605b45fb840717522fec2638531189d2fee2988c8e975300941b387bf8b7216a420544c78a3a03340b6805d00c200942a285470a6231fc64593b506ae126464a8395162a2ea43c9836d0f7e131a203cbf708c6033c01283670b7216a42038c611a36348c24c8d23004a2fe61fb848b15fd2fde23180cf02da0e6c59ec1c71919118e2318c0f02da2ffc8b081a317ee032460889818736187e1dd916a88c705b45ff846303462fda231c46317f200941ab8bfb00c2031c6028c150c3e15448c08c008c3f009424983730ef21c4407c446397f605b45ff81450c3e125c24c8c130a5a118c5fb80c9193e304230fc61f182203242318bf68c3f05b45ff803d004a0d5c5fd805d00c2118c5fb80c7180a30540b98bfd01e2045c38a87190e3a1c843cc879d072a15a4601805103fa086c80d909f242a0b7c609861f0996154495a84f506e5118e0b681a317fd05b60308025019603140b68463230a2fdc9da8c1518062e3c60783570ad226045fd81ad17fa03c459e8c35072a438c8b64c35971e303c24b8499182614a4614c3c321f92cf623180cb13022fec0309185018a2fdc0b693b5180630545c78c0f0ad22cf40128357009a03043248bf91852126460983c31f6230e2614d2070fe52cf601285450a8e00fc4c385511801260623180cb018a06cc5fb4463967a118c012836713012cf60628b3d185205b406089b10446457c6194c29818a2cf45d08c2b004a05b4618854b0a8a491c60f8551007603042a383c323b2306c6038c210ad226247d8909f184a0af453d4c0d80c2017c3a1858a980f01440fe8fb1213d2e8620e8b44971f107c5a242ff8cb609f417f4b458a8e15248734b3d812e02fe0608423017d07be1ab8390835707bc08a416d81a205b40d58b3d009a00ec04b8f59168a06dc6644b45a35a2d140c28c3e968b044c3238649020e4b9a59ec1b318a927fe1018215042227fa542c3a71f15027e1d58f8a804b0094818809e93ff15142a581e3192d27f65c79194938f080c2a2854b03c639724cfcd290422329203ec07d0dc91fae554855918bd187e60082a5180d0e0e0278a84813f00949d7809e835703440658c04834304e40958c62813f027c01291691a4227fc30f89c708c61fac0d58c2f183e068409c8037042201a43c48c2d13fe15142a4916501020ee41c183e7089e11243028279167906ae04f8025008215142d4854b0a9206ac09c91930256318c079804f005e4c841c141ab8fd6027c01289ff0c3e271c2318d2122d201044cf81ab1cba0844028815b18d106ae01289ff0c3e06ac022809f22d20da20d5c037035627f40bc8c688fd7027c4e38463004a27fc30f8d2122d230c46948ca7008a04e401b81c10e561fac3744b3d8c0e308c2098ccc9553012c0248cb6938f00944ff804d0082187c2dc86470c9216a42a58549138e1024990802f021e0abc0be8c5a938f271c01249ff810e45920d0c04b034230aa4fec037006630024cfc045013e00942a381c10e4e1cb437e9087081e3c9c3f58f8b006e328c9058ca08fd7080c7b38e5c8d9f44348d7446381a646720d5c035006e30f204fc025013e06ac8b2846302fe4e62231c04122ca1b3c9cc41ab813e00940d587eb008218fc32386490c8a056c2318183033e407a231c9c70082191c324818f01563d640cf810483574ebc4ff416581e23fd204fc99f02ca009460e93af192227f463d8211006e01340208c8d076a027c8188c8f035631fc59e80d508c648b462780f31eb2025c636446381aa1eac8188c8f0a8a152428f8c4d089d06ae818863f0d0a027c02685490a96010464681ab019e2ffc04b802f01e6313c8188c8f0a3e4ed406d889d0c7e191c2dd86490a8e088c78c83b91916325425d8499174214240db8169190e0c2c1928a98835727f463d93b518fa036c04f9031191e22746488c8d076a084401b804d008216ec324854b0a9206ac5ff8097005e03ac0798c4f025e43c416082b3057a321c6408223054609dc18486c1067506ae63e804918ce324464683b518f6084401b85450a9202340d586e51f9a118c1c141aba062323c09d8c81054608fc642409f992232341da8c3b15522ffc0678b45013e04cc09a8c8126b2323a04fc9fd18f64ed463e80491922084401b80410a8a15243728fcd013e319c62691f2813f4ed463e804d0a96152404f91a7005e313c07590f1058206ac6434b45955227f46364aa9809a15242a58041012e)) (q (ReplayFast.packedGroup 6 0x5c03c803d1172193c7f882df26f20a1c7958877098e23042f69125250a01ea263c079002e0b7c9bc82871e56004c37186c1036a4094725403d87da089c130803b062a005c03c803d098e1d2c4c68f2d1e56222c03a8986898f2064412846f0f020bdc1a7827b05be4de201ec22700760c542ea803d0b4a1a6c16f881926f211bc13d82f6807b0fb401d86510c9e2492009c013007e01044398261007a158c4cd403d802621cc80888cd064600ec188803d181e2cf201ec03b2022004c466887324aa226a01dc03d007e401401d88c7061e131c01d88c71e5a225c03c80171e5621bc00989c100ea4a144d344c780760984437407b917a15f445c40779cf2354c11f8e3c80eb08bc883403b8076198c35e801900ee01ec28b84d90cfd00ee0098019130621cc03a807b1ffe098418e8bc3098e12ec80588ff08e60cec87089bb087e39f2018c1ed27010066363934480273cb401d82f100322134134832b00ea01e401882770bee004c353803f00820cec71d8e7b10ca1ffc434856b125121a62e2855124e9219601d80190bee3f9201dc019109a09a4195807500f200c413b803b0bee004c353803f00822d147968981067621dc71d8e7b1ee615447af48518d8e1a8a426c031007621345a288c0909b00c400c85f71e5a22442b5c30f262904362e2832b0bee3e547a98f6e807700ec03a8079006209dc00c8013136e4e2c3538f2d20220cea01dc03b02190fb601f80410ac500ee0098031136e0064353807500f209dc365826907da24dc020803d1b5a00ec2458db087db004c01889b7003209a435386cb00ea01e413b8013126e00ec24783ec8acb3fe40e043ed8082124c743403b807600fc02085350ac610144c988f906da09061fa8e84821b004c01889b7003201d401e803b008201e413b82691a72353c24989368063004c00c832b044e17dc130856525ea20bc79782590ad609744888fff007a00ec018803f008212ec362830d1c7a36d47448d5319b21ff410782410186022c0998ef307da029c37a870b0e6e1ba4086836b237115ae0f286e11e5a269c0f688968acb004c32d85651e5a225a2b2c6570cb6176c362911d1e5a2232035c31b09750066009886f003201ac25dc5db0d8a1a82035c013063a21ba00cc06b002621bc43485e909760c644249315003112ee43485e900d600f401f84bb17de210c98a884880d700f401f830d17de0c3c424401380d6159400985e90076010495184048acb19443278565124901ae2b5832b00d6004c796828920164de418682df109a1944603887e909b1694009406b80d615ae42684fb10a101ae00985c720c2220a00ccf2d1085005636c937a802721942b5888700d60054009801924e123ae7968876915717ec9144887924a193c428831504c20cac4438ff111560b7c144937890cb24c42b5c8650ad6194479688430bee01e400b8f2b008240ac370888b111a173432b936f202221da44fc651206921962b58f2d112115ae2b588690bee0ccc32d88598ca24ba22b5c56b0ca201e400b82b31e561b8443285ef0cb60ca4974456b90b219440208f7310561b6427d902b113e0f742b5489f807a00fc4758c030e96227c1868bee930f010481586e1130d216632d8651065213c442c85f725d1303e16f8ff0980f0ca41368fb31ef5159601f80410bc21592601c65b0622494a600cfb31f012ff62f4860a97f717a47ae4b79808e2de25fcc5e91eba3d4c7bd4bf78cca19fa408c04710212e3e5c7840a97530fcc06f4ba18ca24b6a5c7c3d908e12d1618c900a967b0a1c9bc4a41871e3cda4c0c8b92592231a494c88b2592225a36bc1771e061b2a30fc675050e11f2263c31d09770a1c97c42dd80a2013c325864105b9101e019804522ed07f6856924a83f3032490e405582da191c32485450a9607e402a8c4f02fe05d408284c91836031c84a8c5480ab07e40b6840702fe015464680c9098d01560b681f9080e05fc2a585450c3e491c63d817918ce03c402a802506ce45bc25d8c1d01262e846458357192607f463e81cd0dad07f630d81fd04e6427a30fc1f9080e05b40bf8c7f018e131e60e84bb821e1322231cff718f5101e0fc803b02da101c0ba817d08c631fc0638c1d009a056a231c6490a8a152c92382ae880f101c0fc816d004a0d9c32386490a8a152c08284c908c6307406480c7191a31fc1e1924722de03040fc803b180e05b461d80250a8a124c494845b1f6232c2231c6470c92041420381f900ba15142a5814d2752118c06384c70a6e0f0c26c8497212a00946358c3f01e2124c85a4463804a053426485450a9630642498463248e308c8c785370786136424b90b688c7192478644078c9207e420384630976152c2a29094898f191c2dc84e7004a0d9c2d48403038e1bca25dc16d00ba00946478c3b183a124407680c90216323438384c707361c4c8e18c8a88c707e401d86470c92013452084c8880f05b42038c7f191e30ec06380d501da30746468b8f19161264231440783f216e4323864902ea4ea427381050992101c25d8c2f0932187a25dc4970192031c6688cd507361264666440780c212ec30f80c9018e334426384068c3f308c6158981231d12ee32380610c7e0e1c25d8407018e30640768463185d132601d854b0a923c2a231c061004a12442644407804a0d9c66a8c3f26e2) (ReplayFast.packedGroup 6 0x437a42bc0f102a920f62a2864c816b196432b92bd016a446c5d740b58cae196495e80b50c5240d440c8ee720be28420d5c73f230502d632c8657257a0cac508400d850e0aa2004c207001a1c0405a8007001206aa3edc1492409046e15d811a8f7b0cc483747a5843e0aa2367c7d70f7a1e941c786ce8faf20c435688311f0220c49ae84ed0fae17d42fb86590fb520ee1dd841f232120de253851a8faf20dc57388310fad20de41b883b15ce20c48338a1490772b9c4188f6f1fe628bc41bc83120bd1f7e25e849a8fb7280428a8a128faf4c9c7c047b5845617a413692fd24c51e7e191879e8f4318bc9bd479f862225a23c8c21925291d362ed86c522391d2608882ac8e73026c057455d87b244dc06d86b1085514161fe80ab18450bf62e587a08497092c28282fd0aba13c4491831518691576279855d0e721d343a4837b0d924d8c1ef87f10d0d1ce63a480230e721d3627888368e9313c4497473989aa135c364846107be449c10f90d1015a02222aec4f111a50bf641c84f305f9156e019803704da090a17ec4f111a620dc2e385e7006600dc18a87d704da248c12185e10e8a1aac3a78821100e1834216837b2642306c08782fd11520c5c0b19105000a1fc40c542fd88de171c344822b05fa137c8484505849613fc48e86510066497442b43f986461ce2125c8390aba1f6c573824b0f6a38844978033006e09b412187490e8a1d343c8879f0ab60fe477389090a0a266432b92f510c11ed692188d284972b9c921824b11e609b43da87db861a21423dac6c7248600cc01b803904861d243c88c391dca23a2125c4ef10a200cc01b830d04961ed482b87df0e9e090c136895d1076309445f47b58d8e1a7c2d78ee512a21fe445b424b861a175c3638033006e08ac12587490e9a1e443cf90571dca25444c583f911dd157641c883d0fb612f42678935128e197443689b50d9215744c889630abe244c4df838f1e6e1ef4418898c8abb24d401b80390ca617442ae87b5125521b626784bd126a251c41c865d112a244c1c7886d0e921ee479b486d8b9621b244ac5e70a0a26fc2e58f57105e1aac436c7a110d91f6e41c89a10fb624d23ebc55b0fae447a2adc5c50ab51f6e4d6882f0fb63cbc47b89b5187a4adc44a4c3da52e21b261cc6531c7123de01b86c912c617fc4c89057224e23da4d6c5051f3626fa4d2c3291edd268641c89130a06251c95b8895126a26844d289bf06c6198c33f49a5865241da4d0c65d105e1f947a081ed10d9263697a886c87f300cc01c83c90b9210cc1fc495786662632495c039006a12f4267849508ee251a477c4fd1211156e01b80390afa156a41cc83911de255c61c89a5184a2a6401b892b135a49242ed89a104560c3c46085e925f924ae61c89a5125625c635e86a2925730e418e89a491df30e44d2892b09d213bc4b8924311dd30e649583150baa00cc01b907d10421aac125822504564ddc54c4c358b9a1d2c7fe80370072193c2ae47a1806600dc12345f181e2054a20cc25311f1056e32e838f0be20f4c23d87a10831004e009815a8707004c1c14c3380263ed2618c013228530be00993a6985b004c95f41c38026070a615c013242d157e009855e984b004c96f437980260de2611c0131ec130860099052983f004c71b4c1d8026496a60dc0131ded30660099014982b004c7ef495580262552146c0130519304e0098fb0981f004c820416b802605aa272c01309c9300e009912297df004c80e4be58026407a5a2c0131cb12cf60098d0e95d3004c6bb4a8580263f123f8c0130fe127060098ee29377004c7b149b780263d624d3c0131e2900be009802e8113004c0444241934e0fdc12049a79aa20fc46a7498d83da26324cdce731ce2104c6bf49939aba08ec720466d8d2619b24c6d3811eb641da4c3c31705511d663ac937a9307004c1e18fa4930304b408a493787fa474a13ac32304e924c62fd8f6a91d717b447548b9809622e217ec5d505f900a6014937492531a349b2447fa06211fa0fcc04503f124961969312821304a408441ef874a07ba01ec3bd007923fe102922291f303148d745a38b464c72475c5cb222910f62f5843c919b1a3494e48c78bb248f2460c5cb223122f601c91e08b2b196c2ca410981da042245cc0d31509226e1f98862912f387c1a18ea0912322442768fc09123247c27b8966911b01b400d80ae9117169c2d6842a910f2614441c4f7128121fe24980ed0252433a17ec22b06260bf434d4877827214840e04873897a3e22367c5f508f60f4c24d851f083101f6019807c87230314367400b8e061e6405b800b072121be01980c30da921a615283c10cf6161c1af91de88ff05241e084d90cf6477c152847f0b0d0b5e0a6852d09b219ec25191de85a719a4342429185a60a4416b486587862f92431c0cb23e521361d683b51d9d212601a80331a69210e2e592a88683169471183411c2d16961a6935486df0ebc1b7456b806e41aa263c12f022d0fb621f8433154d0f7e364932280f3004c03c407b80262ba203ccfb10d0101060c0817b037100fe009804f1ff500f625684b900560e7201dc2bb2329005e01383df264245542054013807e010400980170ac6218a00bd0110026212479688430076193c94f4013a022004c191832711d5004e1f68fff04c200ec18a80132022))) (q (q (ReplayFast.packedGroup 6 0x181413b880504be053c26c8c2b1f2e0f0420686b9067226d4359c97304da15c66898e96881b198c93c86ba84bf000c4248805081a181477e90d504ee34bc63185710d66061412f46b38c0a3bf486a8277190e000c359826d1b6a38446fd85230fe915c633180030d7606e42d385b5028615c426c4c638cc6318c93c8c54881b2124001840d080a1f6c0c4440d8cc6318c2068c5497cb19243238be484bf181468d901704be332a68dce1f1a363c3a689ce4b0ad23a3a303c6071d95329e05681c50319321e6538c869093212400185110a121a8c3794cd1998a23f42758966998b239c4bf84f3129d32e612f8cd080f3038403c4cb58a460da2659c2a30d013226070888d00f12a268548d8291d34dcc74b42998c9a0a6434048498a12144418e86f28fb31a7c37946b399123a4a158cfe91e85081e7198e108007146400141339b6637644748e68801304b40044099813202ba07bd03112d1000e302852b1dfa4e4400180f702661f6c0bc840482671adc001852b0cfa03dc77e81990c0a435413c93911142081c0998cb4840f0ac488282ab1ab241441458504826714ac77e860521aa09e40018199035a35c435b81a91e3e1acc33e80f702664e44349817d080a40c47e187d9259e0a7c0ff8cc51a26081c4248cb31177148c95740f78a56000c35e81610de5000e29586051dfa4e4435986b70d26348c69d81490fb613644b480f711760494863800320b2061420248bb8fb63bf43029391080a02ac0bf88ba909332e44248a889a7714ac35b867d1a4634ec0c48efd0c0a4e443498d3d1a5e4b4a69ec14309b20f041bd89692442262c0924d3b9dfa181486a939118c612741bd840503060ac2691c52b0d7a346628886f292d316a42dc840285630aac4b482b0820b19243238104827b03cc09e4cf79a7e34ec1a38d3c80130af40044a8999ee34646918047151135660c88d558332063a63ec04718f934d64268d3506d1353e14582ac9a2b081c68a86e89a970f041af858681f7050c07d4d49873200b47954d17869a3552616d161185932c668b8e9f069639a2099ccb1026535161de839e9a83377474c82c11c9934d61d883ab1d9932d67098cb5069a0d1475142c7858e3d9c3264cb9997234d269cced9074a3b4a63ec04b18f904ce0998d9b025a368a659ccb3068a0d347524d37840607fc1034cb981a232e269accb901aa03346a04cc5806a00dc0198d36980b30149de8cc49a630f642154d2f8a3245f2337c66f0521041608289b69a4b04dc3984d239b86181c6e54d13808e344a426c0d303821cac39686e91172213268ac0471a29329e0688ca69a3334646d24c87990e329a68dc315204532c60988cb0990f03546434d199b42181c6d34d179ab20d2473b4375806e15441d883749a2b012c0248dce9a2701240228d66951b2a345944d1187e22ca2687c73503b93426028821b011133de2168e25076a0e9c8ee8e2899e706a46fd4ceb887e10e44684cad81a632b2099c133026204a46e24ce99a920d246a54baf809a2eba44dcdfb1aa6226c7444ce5a3d602ba671c051011133467088ccd9cf2332e1a48e6a99930af41724cbd9b0642a46a94cb99972032c0698d50997334ec0678e0a996f32dc65c80cf019234ba65ccd41018635ca65bc0cb01a603146984cb59cce0d0c73e4cb39cd20d0c7404cb1826e04ac6ce4cad818a3652653d0891ae23602651c52125a9325664a8e3c971f0efc5c74c9f8576483264ad1b91c95322e2918e9298eb39ac70883431d052e3e0718c748b7b2e3c23945ab8b5616f4204425f84be405c1a583471c2d3226756834d1c61321e0638d728773014c1dc808899030504165812498fb01146b54c7981da046263ad1eb023d027e025809e81f703ec0924c738bba4d4a635c3f30de931a601c8f1a98c705349024a3b98c628ec19989e498c70cbc19889d098c32b5c1908a6e98bf104c90590f303dd317606786d50dd21bf437a91f90862029a103cc5d18be08541038e4e98bf3174721820b1cd13176104821704263922248c2c9261d0fce10b92ac84a3032c025807c80130944004400f9ad2104c6ea40079da21244003800f07e5316e62d83f507e2358262dced507ee358a62ac1a50d7531366c184131d1d312635e8663034a1aec2d3869e96f3083c1098e3c9327124c5bc407780ee35144c94c4791562a6261ec313045617549c182f68abf1b042af4c398baa4182619c04d1865057607883b302b930d610b803502664322616c5b90b6210aa612c413241643cc1c94c2181c60efc904449d829a13621a8cfad06a204ac09c849c94cb196c32b865914c92ebe06d8088951b15f45954a1387da419456e43ed87da2a5421c8a8c9423069c0c349b583fe269c33291410ae50b0e32d82c2935b0c6c42849a185120c64732498da2fa06e24c5d0c7130f38bc41449698516078a4aec289130d254618d90ee928f08bc19882fa925f0f8c616480f8d7a203a495c1e30551248e0ec82df05512476795821d0d01244e2f4822b04da0c941878fe50f6a42743ff927c9213222c31148f78bae3d2a479c08d02a523be00682a905163caa474c0ed232d22fe01980cd1f151f76023922f07521f7245bc12f0752126426541d78a4204e40eb48958b921f2493e87d082bb04bc0ae486d8652403c3e948618cce30821f9d20107e6) (ReplayFast.packedGroup 6 0x13a45cc84e9064a1964356882b1df2400c95b8a5e9aef2e7c2748b708b270bfc27684f7156613dc2768b7f09ee13b46d08b6a8b233af4240c5211c3d0bfe6bb8591174a2b7c5ef832517760bfc0878b870de6120460d92b717a229dc329827d26fd16465c68d9b1b462e6c2c88b750ca2164c6d2d2b714d1368e2788b6d1b430c9440dc6af103536762788b889b372b342788ab49aef0c3c56f8acd09e235da17fd05d031629dc0a882fe9aef0c4455a4b418c1e2d02650cca109ee3682650cb3b09ea2e521bac02506ea22f465043fb87f6188a6abc32b201e4bd269dc60f24f1347e01283f707e230425e7c2611acd2d0630a85c095f30f0c312466f878219ba414c02507620e9468f40ad863a02b2269c92112de0db447343db89d213d45914379979e0db459640ad8a1a134405691650956358400986f30f7e4a1c0c28104815b143418b8af915ce358428b851515f202b426984d11a76186c30b86f326420de41ed80e102fa060c0c28089043e45f44148b409a7b1ddc7224d3b815a2be433384d11ac21bcc6bb80790bba434430e4c578bfe34c261ecc3914092d5e038826e96a301c4036826e96830cec6ab4af984e202b24c4c989172902b628b80ac930f0ce46d2481d89ee366a244c3291ee63dbc51140ad862e02b21b5c68b0cae20747cd40ad9b3a2b9c6ce80ad0a1a0dac1868489156a2e1c2cb87cf8eda281a244c6f31b4e12245a084ed1691122624484ed15661ec61928f7f0d5f20ac2d0cef90db230f2244c5f50cce0c3455e8b7d064a1abc4158ef90456400c17b8a5f04f618d41738fc703ca1b6c6b3436b97122dfc2768b98815b14346ce80ad06d61224379449595f20db45ab44899b4e2d6c2788b5086d71bcc6d384e909ee2d52056cd3d1b3a0dac37984d309a20c342ee8489129e2b3424a80ad176912565dd85cd0eda285a244c5dd09a61344186847907a635842788adf064a1f3c2708489015b008c0f080ac89132b7c23c8bd10ca612246e18bd689133dfc415882f0cae16842e88d3a86d71bcc6ce84d309a217741b5802303c23584056c08908ca02b4868862086d736742ee8d3d097a36cc33e84e909ee2b541928f7f105a20ac41887b11df21b7c1b5862124f217ec1b3849486d73be43d88d3d09ee2b545df8d61200e367426984d1097a10b42328527011206fc0de82031b8625cc32b84950ca614f44b28961092e12241b5880d1f1609ec13e82850ed229b440882e50246315c78e4495977e194c56a8667061a34e46d190090c7209ec53684951f8e041c4c34dc3894e22aa6d1cad5178a368c50e4db38bea0c3427484f71a722b541178f391a8e29b26d3c5dd25dd34f66d384f71a7936c62378dad86464cf26d3cfed17bd36960918f1e9b47195c84c4da189f22c226cecd9d063a14343794d9d9a5e143440282991b3a36844c48b849b4313c427b8bb89b3f0c9419589e89b3b2f6c5ca8d9b89d22f1a4c4c4ed16f51bae375898887b710241ed8e1c9aef199c03d42998c0a09c414c4d739dae093c1298d7c984b0e9c6124d7186ae0e941ca4d6b8fe6045c0788d9e80171fcc00587189ad31c9c39487131f9a42e408b4d6381e245b26acc26900e934fe61786f28eb317a43ac40178156005a434d03110d11fde09887f69a771a34881411b8256046a489c5c9122521be022886e997b08148554c7986563df2014c3170051258e0948c7886cb0f6c1b248658d92258a36bc53510c901ee1e1807a8b47071c36b459b8b36168a03ec0cb00f91fde06591468d670c9c3fb46078c0e3b1a338c50b0de50a6614c82a31a7d0a6633881a3053119c665e82991a7e053c268850d1a76025c06b80af134e201425386710d6534ee0d68188997b19f469f42999a7e0a640c1814f09a219f433d8cbd0a1a07144d3831d0de6358420290d1011215d411086b306b6161a65ecd3f0cfa13440c18605240635641f3840f19790a6614c8d3f029e1344286831d0de6358405685ab85da022214cc1891a7634fc33e867b0402058418e86f3080a16ac14c4d3b8c0a0f0c6b18d3a9acf34e46b34d3b8c0a145423583e7031206a469f867d04da354c6da8d831bb634ec06f4d67940e28342768a049ac7145486c4cbd84da32f26b0c891124225fc278894e9ab30f0c07384709aaf12ac0dc4d4b835e0d0263ace831bb60aec7354341868231d269fc6670d02181428b8d2e86030c0419d4d3d89d22f2a69dd1db0de9215e0498856886f10dc1b44d399a7213a427b8a1c9a73285c2788a269a6b148c8424d2f863a1b2a691c3b50b15346e195832513b934567a78f5317f9344e6ab83f507ee3aa2665c5e914ca318e87f860c936b061465c4993819203546c14849838e127214cc2a11a960a623ecc5c71eaa4dea12fcfe920f5000e12f800302f2212400181490a121f6c26c866f87861012001c509000510364c98c4e840f053c26c4133818a032c69940038c0a000c77e840c80071f6428c800304be06bc7d48d450cc61aec0d68511136a06a4302880524f209c41e08c87040e09b46da80350262322c0e087290e561c2486a84d912e6053c337813303fe15fc68a47d98cc6000c12f81af0d76169c28887d8936b066412fc50904bd213642683691a6a34e2243c35f090d1ae67ec920a84bf181477e825f081b14649c8425f8006144477e90d51092)) (q (ReplayFast.packedGroup 6 0x133c3414dcd8cce1a8405686829a8306d41a04303a25e0c0a15dc2bb1a82378415e8e5098bf317c749425b8bee096a62fce8f1b063a2462f8dfa9af716bc80042bb9a820aec15c8dcc849f093c6bd4d879d32361c7364de3a48a1a1220fc0dd083d35de09c8d76883f107c7804d8b9cea3a746f18d8b001239526c3cd871bc200247284d7b84a635ea16ac32505a93c2e292815c9e030eec2384efb866e1b8a77bd13b1afd3bc6134926494bb27345688a5c9dd30cac75c8ee920dd290632e8a409a7b34f457a843f169934f621c906c86630cc469e933c9dc727049534ed98d1617dc76bc2271ed13b562ec861c8f9711ec3e54ed386c62dfa768c32b06522742767c363141d3b3619385f320993b0613082270489102623085dd08113ae61958f8e9d5b033c93642498b96099411382489d573c7c25e92d094a33c14528436b8a7e0daa754d1130c1a028c1e393469d4b08bc198909c9d473f4c7ee4e9f850e0ab2743cfdb1e8a2fc2742c65914cd3a061178323252539ee0a090f685ab0cac16a4e778ee636b2738cf17073d39a619287c91e5e08bc13492cb266610448614e678ca2193c55b4e65843a352272ccd591705393e3019272928f0cc44a34e4d84c20cac97a81bb1e0137ae5038b031bd62d0a724c5d50d35391608984a09c87199434247cb87a61f2a71fc5b5080538e6064926c9c6f198413e880c97a71d2c5e94e338ca24dba718c8971d65251e8378efb128d38b61ee91b494c7196453140c7805a47d2004c0c7001116d62d685b50c3938a63208680847708ec73646078c0e3a0a712c0c32189262609980c31ae9207640e89889c4313942734e1d951e13e455e4d5b852207fa11dce3f0476356a0e9c1d3248d386e1df90369c3302340498d329c2f16b42da86209c273f0c71391b49c1b377449d8ddd09ea23f2705c4530bfe47dc8ad4ddf8cd2443a6eec4f709f2235a68bc5af0b6e188219fd3871cf20cfc7414ce999d20d2c68b4dd990ae44b48434dc985762602354d31b0d5137167ec90869b7b36f47604d77825e04ec6e24d2b826e04ac6ef4ccb88f60f4c895463d8c7a1a12651c5e3258130c66518e0b0a3e3832047c091011e1f425e8c5cb19952db69db934117311f360968dc885ff2d2417f8a0c8137170404d904885ff2dc452f8957172102ae0558c310f9a2db405585a90d4a0bfa5b6c0ab0b521a945b687cd004a0d9c5e88c730a352f4605585a90d4a1f343794b6d8d961dd23e6cc2f01551dd66958521192502ae05587cd16da1dd435285af0d22057c184818b0c86192c8ef92a48eeb1a9425d85e30eea2ef45c484ef16611dd65e8830f0eea05446bb818d01461ed26bbcbb9165a13bc5c24bd1959a2a542778ab48eeb0c9481e877710664d745d1877517712db660780ab02c21a942d685e32032139c320864b031a062c8478bd115830b9c82c8e2f1f951f3605587cd0d4a2aae2d793768f9b02ac3e68aab15822b5c55f84ef1e062a7a560caab15821a942f184e909d62a3a560c6a50976178c5604aab95562db435285e309d213ac5864b6d96fe13d47818b2695573c0c25d8aab16da35dc2778dd592262dba6bbc4e915fd2db6192865909d61ab44158ef9200613a495b8a4295572aac5b684f512262dea5b6cb01164612fc18792c495832b4c5608a930bd24c3421f8f5311ed2aae5ce8913161d1f363e68dd51e062afc27a8a9e8f9b3c0c6ea87cd152213d455847cd89762db4287846b14262aac25f8e2d0f9a35dc17681611e7a0632555cabb151e2a84555930c9bab3c0c25d830f16d9373e0b084e696db143c2358b6c9b970a1c17390590cd24c2a6e1c5c70bd2425a6d9c30f1579368e78b8faa9b4317bc6b3c5d5212d18ee28783250c761abe3578f808b570bbc2d540ab8156303c6b3446588ca117c0444d9d8c8219fa6b3c0ab0a1e05840c6818b22fa359a6bbc34b1945164e30785929acf4adc5e8c13d179f0cec0dc4b6d9b4614842918eb88faf3b242908e228f9b148429183491d55164e30a842b81c61ce2055c42b0f9a02ac365827125e239e2055c6f30b2610ac3e680ab16da2e6c5de86590fae175432892f30c4d2db605584f10b2610ac3e68d9d16da1f5e34b86590a3645c496c82250146165c6b382610fad1f3618a87cd0d9610ac5d28bdf17b617a47ab882f0f921bcc5ef8bfb0d0e19fc17682ef0cca2f5c2be8bd10bc20dec2b08089054a4c923e6c315015710ac3798ba517be19645dd847b200e1f345ad83d324a220bc4158f6509c205440c6818b0156043c5138c1b26d62f423e6cba50cb217fc1ec845318e61f3451346cf87a61f2c995442b8b261b3c2c886cb0856146c37984f709da1a5c8b892d9044a028c5b58b7f179e359c32c85d50faf0cac83792fb04911b3e18a842b9aee10ac3eb86cb178e287413486ce8faf1bcc2158bcb0cb2146c2ff83d908a631cc50e87cd86564bd42fb86db105e079479786e112221ac4778442b88561b2c81186cf84e238442908e94885713a45cc86f30b264acc144865908f613a43eb86ad0f9a20bc797842b16920f4c36784e11722054437090ef256e3e42215c5dd0bfe0f642298d670db617dc48881e501621b84212842a8b27164c17f8da11f922b526d0c2ff0b2635dc6d08bcb064a1964356882b1df2400c95b8a6c9b47386c28f8e189b43) (q (ReplayFast.packedGroup 6 0x3d62d480a9004a0d9c2dc80f5226e3eda07ac0a90026306206acd05182e08fc65440a9800e02a4009867d233502a6009826b1925004e0128367002606f40098007015203d405681691dfa435406a40f5800e14ac07a40f78256319207ac0130c7e32ca009c0a9000e02b401283670c7e16e42d4801301ee1efc89b80f50d02186c29a90d681eb0f0c10384612489004e00380ad0152004c77e90d5114234fc06acae704f1004e05480130d9209c2009c007015a05b42a38549000e02b47d380a901ea4604012863f0b6216a428e84d5002620a430e868101d237f4111803f1cba015406a840d1875035602a802500720da4098812b186d004e054800701aa06248d0801281ab135431f8c888153001c05680a901aa0f0c87e81a1000e03541e180a9015a228426c814304021b140828d3e8403001c05680a901aa0f0c26c814311423bf40d08105239106f60c287be8343068400380ad015230a406a41a1800e03541e180a9015a228426c81430342041601283670f7e05f494381048343001c05680a902db22842d4869f1a7d05a60bd93ba81ab02a400380ad02d219f406a93a30b5216c4310802506ce461c4b485470a923e9c2a590d502f61ebc9158c4f030a347c636816d0a464ee40de8251182105b62a28547151a2cb206ac00702d219f49d185a901aa00941b389690152151c2a480ad1f4e152c86a81a11a3e27fc9158c6d02da155c24988d506e9068600380ad015205a4012836712d205f47cc86f30d7a423c616851a82d316a42d88621004a0d9c4b480a90d3e080465081a1170902a6003863f015205a429a8681030a0a949d24169800e14ac2d485b10c4200941b38969015205ec7cc869f0402061468f8b0926962cea054c0070a56001c29485090c7e1a0415080a902fa4e92054c169192618fc34082ed004a0d9c4b4818901aa16c42d4862304020abc28e8b450152208c08280eb062e06d490f8d9f18890abe0128545126623d41b6898e815b133c05641a1804a15141bc416d826204dc620410f815a081a003c007136103d69da8aa8800f001c07a82a5055e043c0bd817920262ffc1cd888f06963012087c10f031a0a8c07a410f855e03d415281852026223c23185470a9603d40c29013000e0abc2d486a505ce44fc08784c9054a39741cd888f1f3200941b385bb0ab205b45e0838282db00941b3855502da45fc01c81a10dca0d2c39a8c971956458c8dc45bb804a15141a58c9719aa335c2a8848b17010e6e0128545190a33f464e8d01091614848d542af81ea001c01283670a8a16a4157817b12d2455c352839a855f03d4157830985460632157c0f5000e00941b385a912d23e640c28a2c81eb32fc003830901ea0abc01283670b7216a40be840b0b762b9c67480128b7705f401283670b7216a420585bb1c1a34fa2ddc0250a8a0e6a2acc5211a510e6e2698d3e84d70e6c66d40f5831603d43ba83091a3600941b385450b761b1415082730ab2323c61d8c6718f6324463f916f075e03bc702892704d647422acc02506ce15140b68521133e312c63b8d29194a124c07785550aa215622ddc0f50eea0c240128367113a16ec6478c3b18ce324463f83af210633dc38682a10faa09b48b7858e913b18fc30d8de3031116ee07a8f990612346c003802506ce152444886f30a420f9c9438c4b18ee471c08290bf1a391566493934c87370d2c6824121866e146a07ac3091a36001c2dd818901ea4eb4362863f1bc6227207acf9902da00941b385470de625cc6b09287020a26dc2ac89c701ea04841cd40f5804a00e43f580f51976122c794488f81d2223a44ed2f1187e00922ddcc5100490c26003802506ce25a48ab83090b76347c2c68b028b7700942a284d3185e16a40be8a2c8613001c012836712d23e6496186f281ab05b464680d518fd001e809852f000d03d670a8024800f26c4690851d0a8e152c07a82a50b76001c44e8cb705ce44fc3e28e5d22fe0c22003c007031a16ee07a8d210a3a151c2a582e7021e44fc26489c722fe16ec3e2c503027916ee02a830983421f1207ac0f5000e064207acd1b1a4214742a3854b061203d402a82e7227e271c6054309a0261b0c003851d0b7619241848a5c98a3323c61d917918cd0abe32482ae94bb0b9c52e4c3f99aa4b5c61f4007800e26c2627ccc119ce083464c40078546001a605cc510f8906860d08c4e8f8b009401c83691f16323c3e28300800f001c4d84a5d98e205a2180c48b1fd5001e01283670a761b0c28e918714ba0624173831702d2009418082d51a1a311468580071815297601283670a76461c16f85b90b52100c36186c90a3a18fc2a3854b1bc60b9c89f917b1a3605a41868d8714b931c619d82d518e1361e0b680250072423c8bf836894bb31ec4368a5c9a37464c8cc4c7b804a0d9c8b34c71804a3434622917918e12ffe63d8c85047e2ffa660cce71981313e647812f189d3146024804718a133de6fe917a99d301cc0368472979f45f45e742bb99d233da127cd870576093c16a89da93ef346c4fb8323153d3a6676385251d9139d625b813c9a9f41246a7823487f717f41fd4e6d81ce3c4272ac3a707263f842264e519d7a147c75d4e15874a0ebc68e4d778bba4b02695d2e11c591f366bb8d2b0f9a385214cc2990005093e1278ef6813f082c04f4de18cce) (ReplayFast.packedGroup 6 0x2e2436087af06221ed45c485fd0b2e248496e851114b22dd42af851917022d0c503853d07a617e42cf47b58f5e165c18887ce8f5f2b9c5c3479f862208bc3cf862b0c5e233473b47a1940e296473f8e588eeb0c54603475782e23b8a339c64f26f5167e3478756857f0afc555859e8a9f153c406459f9ea20afa24fc7f90b5e3d4215fc2bf093e1dd42cf831d09762c8c27480191659167e3ba831d0ce649243a085ad0bb60c3c13a84770cb22ccc329859f04f614f47828a4d0d5a20ac77c903d02a2139c3208ac08eeb0c7425d8b08893f0afc33982750cb23d3c417882b10661aac3e48ef90f021dd424f88d50dd5127e3398275093e19647a788330f0220ac77c882f0f921aac00c88e50dd5127e13a84770cb219cc7a788330f0220ac77c882d0f7220bc3e486ab097e127c375477584ea19643398f4f105e1f245fd46eb8bd2172c187822b03ae09b481e88c1069e18341a9820f076a04dc03e42bf84ea277432c831d10a212ec5478a95153611dc986882d0f723ddc089831d151e1a2c3a08a971b9614f432986db057e28da339c6a706520cac4fb831b1eea272213ac275163206fc363866d84ea4d1458c435f8cd21b24815883d0cfe0d7c94142758cda1a6413a466d8cda42f4522466d837e142458d83290cb627c42fb867325d106fe5888445163627c43368b19063a06fc5489377051242f42db8231148a3e4432d86db03da49cc58a46738ca22bfa326c5e904da172c192822b1fca42843ff846fa502148c30641bf837e1932222c445258e09d2222c6bd0ce506fe178827513e206fc5738b16837f06fc58d86bd0006416a0dfc2690cd206fc58886c708dd06fe15988db11b20c3c2e5832304d217b411790a106a606fc1a781371f421ffc93a860d042e11147c5876905c911be18785ed064608bc8508827069d09d654889f111b22c64188846f162617343b68b1b04ea19cc3608b1688df2c642378a9113e20b9c37547399df21b643d08dac8dd70b4c3758c3916351bae46e855f00062c5a237ca91062227c411788db11ba2364522827d1f3a1dcc3bb846f1e5e1f24419877b0dd62c4c7b98b1b0abe2c5c13485ed0b8e0fe46ac8ef11d0243a430682e1026e031493546eb948a27c492a8a908ce7237428c8af513e2144458786730dc625242af8337148a2c4c5489255163212ec11783d30d1a0c347ce936b0ee519ce28c8509162227c458b846b1a7a09a486e464d948a0cbc32d864d1632478c3bb88330d5919b627b8afe8c9b0c3c98a93290bde2c5c3a68b148c9320943c088210d560914491834e85a30b4473a4647864a2c9a2ded0e10b79191681788ee8c7f35cc74146218ce643022dec2d50b79187e09780ed2395186e79f8a408c3317dc1958c008b830ca419589cc8b7b276c19089ec8b7728149b38b6a85030a049a845b984da4a621fdc9cb139e0e5c4eb4007800e0fea2d8c0071cf516a60038dde8857001c2154593800e2d022c6c007221d159600391348137001c04d455d800e164a14fc007053d156600387388aaf001c33642d7800e0b5a2aac0070c3d11f6003847c8a97001c7894549800e45c22a3c0072075151600392208537001c14d4539800e477a29ac0070c3112ce00384b289a7001c83144c9800e1702231c0070c991156400860c881b034c936440b86ae0e521cdc5af0b6e18721c1c7d523890de697a8f7913b10dd67e7882086db0a1c16c434b94ca3d32198c5f71d490c9e2fb8330858f3b8473842afa5b2384a149ce0b0c4909ae193904c837b06f46e6425181462622100c3111de9035609680d4815317b405441d7861e1ed20dec6c71bc106860228c5c82db0874163416982721592082c4550ab903de09787dc81eb06ec65840d584123322054c3231e69015624581d6804b2c141498b06802703a41e18c12800f00941b385b90c8e16a400380a90026015429c80d50d4a03d42058cc701ed03d62d480d50d4a02a40098055000e14e407a40f7998a33447f384f911c5015600385b9015200941b3801300aa14dc08285a908161a7c07b41058026001c02a85370b521a7c05480f582ea03d202ac0d50b521a7c0038055020a05a40b98f991ac202a20b4cd55000d0416012836712d2223405440d5802602b405480731092001a009c0a9000e03540098175275203d67cc8d608027004c012836701aa404c054806d00e616e42d4840b0b7a1b1407b4013804a0d9c06a80a90b5225a407b80130d4903568098533000d004e00380a90302060c0098d1f11ad02a60828c2f000e035429b80a90b521a9401283670b7203d40bf8f9281eb02a407a8649055504164d880f581ea001c05485a90d4a32fc617802506ce19243798f0d0f7d03d606a8531000d03560548c2f004a0d9c4b485a90d4a015437940a9800e060c0bb81810c7e19140d1819f17c901560e380068027163401240078c92004c054800723020aa2003c0a9000e18fc33e814f044603d4152805501d237f403d8c2b01a903de01285451c1a134a06ac02506ce15142a393b10dd50156003867d00aa03dc003867d01ea0a9400980a90c7e0354003867d0b5216c430e80a904462bba07bcc930b6216a430e8d2d1a4e148c8a540d580f2035202ac0070cfa00941b380f5054a00e42a3854b0a9214742678fa70fd60b9c89f813d1cba324c02a80f71099)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21c06b86d523de01f437e8e9307ce47e4207846c821f384409581b51bb500f60bb8e111aa6088471e803700fe021c04189a71c9607341018e83007a360c08781b31bb5043e101807f010e020c4d382211c7a392c0e6803702ee38446a98e83007a360c0658e970256043c74a91bf0e3219140d68dfa821f021c06b810f067d00f60658e4b00923a5c045825723ae1c0439f90fb03e20acc16085670ae2376c01e8e9502724cc20bbc221094a05d40bb8076894b01fc0438083134e392c6fd84a50302060c6da8d53011a067c6ed81a3034a360c74180c30c8512960cf8ddb00fe021c04189a71c9612946da920d058212be0d28e82894b08840bf8076870b067c6ed80f101da0e146fd4491815a12720fcced112d5035e0fc80d71d2a04e40e38e1081af07e406b8ddb19be071c7088137026239ac6da84a503f2071c70881371cd6035c6ed81311b6a03cc24882a3067d1296257844f894a14e20fcc0d71bb633cc3db8e950a5207e21d6c6ef02ad07e60e38e110f6e3a5406b8ddb0a3a3a4c0698d3509561ca439687210f5a1eec20781b31b0631348fa8fc306aa3a241f881f9075a0dc422785851d2d1eee0e38e111d2634d439386fd01a6035c6ed90870f9d1ede0e38e110a3a035c6ed87b71b6a1f140d481b5036637ec7418d830722095c72582cb06811ede06b8ddb0a3a123c3db8e110fba3c8c0778cf28f6f035c0cf8dda8def032c0628d53211e360a06bc1c701ad137625e8db501da034c84d87271faa3c8c37e849709324d5c26e8e8e8c3f021c101839906aa31a22a9c1831cf113768d98fc31b06264c90c44238da63a221c2c1731b69059637b810081af384406b8529070a3a547448503109a05947478db50932187a06bc0d70a750e16708812b0a3a14a474a848b070a360c06281c10e561f0c7f543858a523a5470881ad084637ec413917d1aa50d760c2833e81af38440958e931a6a1ca47e6870901ae37ec0d68d830202354c0bc81091b69035e708812b1d26034c28e81510ede46f41ae8d5309be13741c280d71b050e160698fd5237a198424b80f1025634d439487210e4e1c7c37e84bd19ba336490580930722421c747849b02a617e4117840f077a3f0c1cc87bb0f6e09f474483550fa2202c1f883ad0aa60dc206bc113009a035c0db8e8318ea0b04725821d16890d76708812b0a523a4c69a87270e3e14746fd80d30ede354c396804710ae00046c1804d01ae1fac7c58203168905961df85211052354c1fe81791bf6213474783a90932059413a84fb09de40dc1ae838509ce3b945cf48298a4204e40658827038237ec393872b035a1bf43e18d8323f2103c7e188b71d1d209e09c85210196070439488271d121c2439387130066420c0468db51052376c0788fd52386125c747884d883a3f0a414ccdf0f8a20a425884b70b1920a6079813903821c9c37e872b036a3a0c0d980fd1b06475c7258c811cd647fc74b4827875e122c88b411b9d2a148408d81791b6a123c0d68d83018a209a08dcd531d2a04e429080cb03821ca47e687270e261bf40d481ad035e376c6c18e831052022c8fc8e6b23d2103c08d8e89092e12647e18e8e9053354c74a81390a42032c0e087290e1206a46ed81091b6a05ec1528076904f462c412c1a91bb51fe60d787f89047442c71e47f9878614a426c80ad067d1fae1d983a7075a3a547478e890852129c7e147dd818a1f3e0d98d828f7f337c07183fd077e15662ac85d924751ebe9c68624881313ec48f43df92022504277896c80f3071c1ef86c908c216d420480e116ae01e22b0c94d10e2271448b89ab12ae226203cc3df0d9211842da840901c214ec57489af07be1184364853b09aa16d420485dd08060384574821f0ac20e040158c13269e18742db8f8721ea4ddc03c8bcf02fa44223d0c0ad15d51dbe1fa89148d7701840e046a18e521c2408442f385e617c2339c30f11e5191607882c1022906860458045019600cc0d083688c870b044fe91d68b8735f415e8d6c899f133c00145c1843619122cfc283050a490224ac2a50ac111ae0768493021509162ea8e49249e091220ac5c1000b1af4772800484bf0c8c12f8dac800b0a2c35e88050cc63bfc33186bd100a144424a85170a323124187831d09761a84235827125e2169c2e1800519721aec24881b7035e105224aca9509de2b3220ac30f190e330c7038e6f1ce637446bf8df1092a04ac20884150722167c8de45c1866e057c18d86bd20d10a2e2cb8b8905164b1c55a4597940e17dc1458ab50b2e057c85e93770b822964112865b1e9a20bc3558f2f122219cc5ba86430ede26845c3476f84c213cc18a92908ce70a2c55a831702be24844dd464385162ad40af8a07217a296432d85c10bee3d344179377044a165c466862b13424ba45c34557a5360aa2145c76f14b20a2c5c4865b04fa1ebc5c28f7b105e3cbc3e48a07213202a418881e503da2e1c5c18bc31c9e37aa145c7a11702155c14586430ede29643d78b8520060c3c3bb88250ce62e1c35e891d140e4a1472c47a18ede1ebc3d08b848aaf1dbc52c827d0f5e2e142ab86630cfe1a1435e82df170e0c441fc8a068aaf1ebc5c280030946155a3d0c30f0f411dbe3d78b85050e1efc19c82e7256e1dbc00147bf8f5e2e146a386cb1712244c5e18b028f6b244c37547af8f6a) (ReplayFast.packedGroup 6 0x68c6c181a5008e000401681cb052a074471e8037013207dc7d38e8f0386024c1e183c11d263a249058357102502660d28e83000202640ff40f79d1e3a4c7448357184901560cc8dfb033e376c07881a51d06000409780550e32372408a8e6b05663cac823829501333ea42de4055807a125c0cf8ddb09323a3c74b812f033237ec07881a51d06068c6c1800101ae1c0c04c805507763a4c4c991bf1c7a074407b902e80ab03c40d2819900aa3cac07bc2b326fa045438a86ef0a36136c42b40999b06103c20e908713263a4a02ac02d052a0e747d481f70b7900f60cc8dfb033e376c07880551d2a131c38a803d1d2605740d18d830e321c0c0498993016e10c407b403d834a3a0c0d18d83013207bc028803c83df07bc149c001038507be0cf8ddb033237ec07880551d2a131c38c87990346360c0498047000207ba04cc19f1bb606646fd80f100aa3a5426387190f32068c6c18093008e000404c81ef87460efc1dd8e891d1e00e41ab840b0022159c2b88177839607ea04cc51501ce067c6ed81991bf603c402a8e95098e1c5406b846d07ce03da02ac19f1bb606640d28e830346360c0008cdf029a05dc02a80e70112338c72582570582215442384a90946163202ac199034605dc000805500a6070a02ac1a31d26264c0cf8ddb033237ec07881a51d06360c06b8cdf1d1e317c02a83a70132002c38c8db51b9211fc735417787860f041de8c5e81331c0c3cc91f9241607bc6a98e93021e3a2201ece4b04ae2152000c001033e00f2000c4a5000206bc6fd40838236384201ecddb000237ec01e82df032e05cc63a920d1b690006000807f010e035c04c83e702ee020c708819f1bb60a4c0bf8d53094e389c15787db080a46dc20f840f1511020e0bb803d05be035c0dd80828527035c6da90d50433125c8384177807a0b7c0bb8ddb033e35020bbc03d1d2a02641f382df02ee384410c8fcd0e12218c6a99083136a36d210cc03d01320f9c0bb8e1101e2011c09d82030e2a37244c08e83057a06dc7258d830432031474b8e3d076e00dc372417781e203dc38a836881ef3f3438481771aa6037c07b417782fe420c6da40998526354c01e80991c2204dc000807f010e035c0bb846d1d26322c3b74293807a0264708813700020b7c101808701ae05dc8a48e9301a634d4396829301fa487421141779c22103c20e84291d26360c6438dc51a69026604c80f78346360a04cc03d033e376c096838505be080c03f808701ae02646a981a51d0631d46e48e250e2a1c642078fcd080e11b406f842f1d2502660cf8ddb05be05fc6da920d034a31d2000c03d02ee37ec0008e11033e376c07883ff0e2a1bbc04c8d53034606946c18e830126060c1798e78813300cc01e8e8f000238440bb8dfb033e376c07883ff0e321c0c04c82df0406068c0d28d8318ea030c843920b01ee103c74991e71d290ffe0cf8ddb06d3372425740018002354c065803302ee00f409b8dfb01323a3c101807f010e035c1ff8d8306d23a4c236840f210e1c048648e9687ff00f41a18221836e3a0a000c0010442376a1b4c6b91a69088601e81bb07fd000601e813702ee37ec04c8e8f0002088425c4001807a04dc0bb8dfb01323a3c0258203010e035c26d850f22923a4c64583a701a634d41b487270e3e0002110c1130096080c03f80871dca48ec37b908f1d12360c01c83a5058e08847c584eb0e4a215a25cc0d70de505de0cc8176894b00f416f8340813302640cf803d07ff0b7c6a042c7809600e41d2836881333a3c04c803d05be0f9c6ed812d1c2205dc6fd82211b060a4e0db83408443376c10180d7018a08846b191a5267e3f5438a840f191613a47e688bd10c63a246108d528443376c06b84970932435474a4177807a0b7c6a54099813206646fd40998346360c6ed83e7007a03c404981a51d06372438a8fcd0dde037c17985531aa5020e86a80ad197101560d18c4c807b080c041807f010e39ac4d3822102ee384401e807d00aa026414985711d26034c71e80371c96012406b8cdf19160da409c81311d2a36d423f88e924f2158c2bb8bcc85273a4c069807d044238f401b807f010e020c4d38e4b0092080c06b8cdf19160da409c81311d2a36d423f8e8911d2158c68840999cd600f403e82211c7a00dc03f80870106269c725804902ee384402a8e9301a6080c04c80d706d2149474a84a7040d026603f8071010e04ac09c81311bb63a546da80f3167a12e202ace6b007a01f40bb8e11044238f401b807f010e020c4d38e4b0092080c06b810f1d1223a404c914921b20f9c1ff86051e6245f46c180c50526439c1638355092e0dc402a87211d2a1b94256812b1bb50a4e74b8e8f0ae20d5c2c4923306e102667358221007a043c4748e8900fa05dc7088e9700fe021c04189a71c96035c207809908e60f9c1498e8f06ae3ccc8e642939cd600f4087807f01ae05dc70880991e2107c60bc8dfa8133103c11088e900fa01fc74b82030c0a256404c86f7211e37ec6c190870e021e5c2c7410f81ae30848a985ff0f7d01f674b80d7076a0ec41d58e931d123a3c610915306b60a4a01ece6b02ee38441108e3d006e01fc0438083134e392c0248e971aa600f408781b5035e06dc6ed8dfb1b0601f41da83b707620eac7498e951d123a3c0e6c4a7109901f6065820300fe)) (q (ReplayFast.packedGroup 6 0x1446be809f1b310356028804f1ada170c06a810f02023592087c10f1a6600cc0298d93023235d4128811b0756366208dc0d500a2013c6be8d6d025a035c07883491ade05ec6c6411981aa014402785c31ada04b40c081731b1a35bc70c80f102321c5437782f3022b06946c7410f82fe06146ba83491b19035608a804f1ada01446be810f02361da406a411b80a6364c6ca83a700a2013c2e188351ada12646cb8d7d041204b407e88b91f1635d429688890876111c220887d1126315c43d4115809e014416f866906d9043e0298d93009e35b424c8d9700e601bc8f64101a0e6258a06bc209057a2042058d1530bfe4522041c4271f8501f60948d6b216e1c5427483ac807b3ea46a2403b886a3e2a008c71d0e261e7439386bb0995000601e8e110002004408d8dfa802300446c1807d1d2600f470880b11aa6032c01d86ef1f9a000474a80831bb604ac02380d701e20234431815307ce20ec74783a923861c640db91bb067e3a0c1df83211d2e3a2453d856b1b6a0a9c71e407d816200ec7e680011d2a020c6ed80111b0600f4708807d1bf6226c7858497093246cc74740b180023a5401e8e1101623a4c2928100816300446c180b1092e000474a80831bb6126474791b31d1200ec39080d7107647f41f3835509160dba080c0111b06000474a80831bb606dc0d68dfb007a38441ae84dc81ef103c8be40b181621c743ce80011d2a00f470880831bb604ac03e8dfb1e163a4c0878e89075e1484265407d800201f2058c0831bb600f407b8e108077020c6ed803d1c221c5401d80b101ef1fcc6b181f11b6902c60418ddb0076000474a80111b061264747842922f900ee01d803d016100ee01e8e111aa61c540418ddb0022360c0d681b71bf63a0c19f8055011a0c8415180f6800300f4708803b0002322a07bc5f103961c8a000c03d0022360c0008c33029e02c61a08011036e360a01dc0831bb600446c1800101623a4c6198149029e36d473580f70076088207bc0831bb636d40768e6b0e2a1c248cb40b18106376c01e8e1101a604ac02380111b0600040d681b70fd637ec741909b237a1cb415982c11c963a5c2b58822813b438c6b140838f9e00460088dfb035e00446fd8825010600446fd803d1c2204ac1a0833f029e05f43fc8d531d26026608081591a69020e0088dfb00fb00f40414011822a376c078803d1c2204ac0a880b1013a01f404980c5008a000406b811d0e461c9437787170e061ca46b18055016e070424b82b3013239ac0a382a5054638f401b80111c9648d40ff80f706763ebc26c4099881e0acc24b803d00020b7c15e8cb91c960a9c7958e3d005a0b6c1d183890131047601e81151bb603c4708812b01620c7c04e8093018a011442b815302aa070408e91a5210e4314330847b0e0209f40ae8e6b19720d2417082a703de38f208ec1151bb603c40498153013a0474735815d85460c3c73c411d80fa17e408a8ddb01e200f4058831f013a384416f834919720a9c5bc811d045e0af41588f9c82ab01f408a8ddb01e2024c0a9822f007a384409580b1063e027406280450e4e1cb437e8713016e358c02a85f904fa055433085f91cd61d7c1528011006e38f20aac05504fa02e41a48f431fd24cf208ac1b50163027403e8151016200f466f8e830372095c725834105a203cc08a409d80fa024c6da80ef013a376c0ae87070e3e054c0da928c813b36d43508db501de00f47088131012603140e081cb0e021c8c05b815302aa07ac38a8709013907ae03e822f0bf20544058803d022606e418f80ef1c2204c401a8093018a01146b180550cc209f4810870d00223d0c3af875306924572008c497081e079c0f58f8b00220e8c1c4835501330e64747407d807a384447c87010e1602646ed812b00fa09346da407d80fa39ac01e8e1111f21bfc1a48e79054e2de471e80991bb61c0438b8055056e358c3308151016206e418f80f102561bbc04980c5008a0e4442b815308f607be24b80d7006e08ac37482f709861dc474a87b90fb6126c1d28e8880fb00f470888f90132376c078812b0dfa1bfc37780c5008a0a941518e3d1cf200dc3398d531d2e01f410886d481ef00f47088e9523863a3c2928e93227a48c204cc1b501ee026401e834105a203cc66f8115853a3204258846281ef00f470888f90e021c2c08a40b9857a015204cc0b91c9603dc73582b9057a026207bc03d1c22031447c80f70e0207bc37e87270e6e035c66f8c9510ee3a5423f88e883df1c040e5c70b02bb00f408a8e1081ef00f470888f90e021c2c07b8115a04236d207bc03d1c220a941538ccc817300f470888f90e021cfc72588ff1c7a02e418f834105420cfa04ec4e9013902e601e8e1111f21c0438b80550133376c0da8e8280ab04ac845403d833e376c0cc81a3034a37ec6c18e830126015472582c1007a1c0437f87170dde46546da82f3030239e201ec19f1bb6068c0cc8dfb034a3a0c01e80551c96026474a814d1b06095c049800101ae46bc8ba80b90182264c6a9840f18563a4c74783c308e20e3c85d86e110cd02661608d8304ae125c09784990c8a3a3c38d87190e761c0c8d7805f132607d474985672461015602881a31b0606646fd800100aa3a5404c81fb0ace0a4c1e183c1077a03da04cc0551d2a014401e8497033e376c0cc8dfb01e2) (ReplayFast.packedGroup 6 0x14c455831f02fa20b43dc8051111a316c33688f111a2235c72f848b1481003e007801d0d320104365815700f905f67cd8f7f1219055e34c8d610a1a06940ab8ddd11ce05ee27d828a82af0584037802100e617741ee93610806190426c83810b0e1a1424a82b080fb003c00e869900821b2c03e8d61110e014c45586890a1e14340ab8ddd12ea239c4a289070a7e17bc7cd85d307920e3c417882b1dda4c1c3d1841b04aa217a0abc1bb00de01cc9b0864105ba1364342831505be21b444084f7111101f603e931902c2057c0a8815709da25b20abc20109da22ca03ec985263205440af820111690106288801d001e1a646b0401d8442091c35e80411786003c4bb89bd0042007c00d801d00fa243c2fa88f50792175c275895f093e230c192822b061e427203ec50f12be2f0c47a84ef1265010600786bd00fa26140ab8907008210cc47385e31ea2055445a415780a60134445831d231901064c2890702ae1a7418d88b502aa01020abcf0300830104473407d8d7a0adc03e8bc3046d01f60bd850f009a014c445840f054e25b4275890102fa3c0c18f8f51061a055c03e423782f601b4028801b009a01c42f48279015e09b46c08e471aa208dc99a87ff1dce4c347cd935d04ae219c7b68854846f103c854417b84a205ec48c88d10bd2244c47b88a70ffe446c7738f7b10f905ee128817b046e01061e4806d003601c413c80af008108de15f850d11ae13a447140418b921a2c2f5805300a201340278ac704da20043ff8ccf1bae36047238d511dce3bb4061808b26ba08dc321831f133601046d7417b8bd601b4029801b009a01c448085c9079209e4057817b158e09b4467880119a6333c6a8831b1dda08dc4cd417b8d1e0f242e485eb00da01c413c8ac7045609b40bd425180da014c02680710bc63c0c7a8827904a217ac03e868f04da172c1158e8b199e36040fa841724b101f6036807104f2014c027860904da30c47458e911bae168c0c084991bea01f46d7425184a2246215bc6bd056e2f0c67542b7801e0adc036807104ee09b428a81a5114230c215bc43f087205f448c8ceb0bc63d44128c155114d05f60be89010a2a0afa0bec04d00a6222c781926f030605f498c42478442003c4dc897f048e180435a89ab0a22259c12885190a2e245c4a6815b097e24ea128c053009a10e421f89171a6223f2123c00f0d95088600786c50d82073e49d89c500a622ac4d5897f039e2534274850d12cd073e7cd882d0f7212fc52089170cd63832007c25103fe14cc29586c70d92003c4dc822109fe257a007cf9b105e1f9400781cf048e141c48b42478ff6140c4a641cf89fe259c7df857d132e159c1258f9b105e1aac010807320a217842c381d9039e245c93d85cb0146091c43841cf8afa265c49d8479004201cc828858706ce3e6c4158f6500860f4c2708151039e253457582a505630a840c541cf8afe16047cd882d0f7220bc3f287a30bde195c1c78a412702128420d843d06b2130424680f101261b941b581cf0da1003e7cd882b0db2003c28382b6801f3e6c41586d9001e0ac457582df256e227c3ba8880856f227c48142b1913e246a007d2b71f3620bc3f2938110561b6444f800f11020af43ba41ff8d8607fa157cf5326b90a9e0298051123226cc146c6030aed094614686c704a226aa14cc0b515310946128892c85273f943ff8bfa851b014c02882678cca15e2128c4f109fe256a126c9c512da13c44a0400f80da014c026804f00e209e4136800f1bad08862788932840b22ac4d541ff86c625020fdc2e706d907d62f5933683e31b2c08041ef8c0a1af462481ef099e0a641388cb883df198c35e868283d709c451980008397185c26441b9861e09844f5417b999e496203ac47703da17cc29f827d0d1e402449280750ee61dc417082e304ce1f94406856d0ade194c1c5907e82bb3e74172401586220fe41a7862f002a1df20acc28d08c5055e13685cb045614fc2f381570efa200423741578d1a3be477684df05f505562f485cb04da08ac7f2830f03ae1ffc754415384da04020a3c213042e182a099ce991c4504763558556823317a419287b51eb90456278828a821f09a4080c271000103f60798125246e113a06ac0d5009e35b40288d7d01fa0b0408a40fd81fa36340278d6d03023594039845b091e365c296849081ab03f46c680d51b0a35d4087810105463592080c04f020235b207ec315023235d407e817f1aca013c6b6934502ea014c6c9806f00da01c40398ce507ce21fc6c88b8f061e232c40a826f1af6046e811800081fb03f469980d51b0a0a9411f8d7881fb34cc08d802100e60e046b2804f1ada042438687d500a235f409481191aea014c6c9807101fa15346cc820b0ad20eac45f85890002181456d411b9a6608fc6bc806d003e01c411e81e3000240ac13c411980a6364c0278d6d00de01b403880730232359408d8133195a2e3c67283e710fe364208dc04f1ada04646b2810182121c3401a812b0201046606a8d85054a35e408c823f1a65046608780511afa03546c282a51af2081401b804f1ada04ac0298d93004203f40bc93451ade04641f3811b1b2a40a46c883a5117a0b1c37484e9061e1c8c0ab411b874e32d208cc04f1ada04ac0298d93004201cc1be8e0d058e3642087c0d116a20002080c0531b26))) (q (q (ReplayFast.packedGroup 6 0x1d2c5bb815f205608840c587db015504765be811d16fa0adc96386ca823b28145bd82650baa089c18b82b70d862dfc18a832b051219249bd8629023a4bd215bca0516f6099418b930285632dec50282690d7a0402153c62f0c520c3c888428d8eda28120acc143040904763fe882f05be04720a9c60502a5003e007815884b3003c3ab4013801e004a12ac00f1c410946007931e849b003c2d540ab801e02aa123c00f08c908de00785048443003c4304205801e260a100c00f217501ee007807a83ff003c49741c3801e070a0fdc00f0abd07a60078c22839f003c938417d801e307a0b5c00f1839059e0078c1a82b7003c60a40d5801e304a044c00f09c901f60078c0e80e7003c0b54071801e300a037c00f17dd01b60078b3c80a7003c5424051801e1fc2027c00f138101060078f18805f003c017401d801e022200dc5e918c5003e00d800f003a01444a6891b09fe13c44a1401d8a06006a007c01b09fe014400781cf0081003e028801b09fe003c230801d126601f44dc401d803a013c816882f0f92003c2fa842d13f5014600782210035013e00d85070036003c297804f120624142789345122d013e27f801a809b1ffc4fd401b8402006a01dc5e302a9006e01d807300360b5400e401b80e6003c0368071003601343098278809b0074353800f00a60144026804f0bf6183c19d8ec51cb63b2c31f856910cd013e00e86a70d960354000401b803601cc00e804f119621e44258f7302b620aa027c1670cb609f4027806f10e1013e11790990622013a0b3c8991112211c2769061110a171c2e988930a9621ea027c2d500a601444658871113209f432d8f73213220bc4168f2f0eba007c2bb804e803f17dc12c83470585006e039801b003e08d20adc01d1df2478c0ff407382b620546b09055063e01b42db8317003a1a9c007805300a201cc287846d17aa2eb47ba86410af605f42b0882f1e5e059c27b8853110224b448189571235059e0f4888882b707ec0ad816704030804007416783fe059c6b041ff8d7e232a06ac26d01a9056e00e832503f60544007806d00a6014403981ff207a1ddc419815b0bc608142388f6f051a05544d1420595ce07fa0adc1ff03f6056c0074201a68a2f0c924861519d107fe00e832503f605440ff82010fde165a100c01d02a207ec0ff832500a6014427686af0bca17bc2bb816112b507fe192805312fe0c3c81e864d0eee26e44198f6f0409073e0e7840911c507ee0a8801d0a0e05840af8503046e07ec12383250402259c0ff8916848f22cc66588a6846f003c110c52f268907fe3e5907683f722c4100894c82b72b9c674401d803a07fc00e815b03f61b1444389c483f7003c0ad898500da006c00f807308e611c41ec842103f6271434885e309923d4411a41fb9106056e00e86c30d82056a0f4c9751d9a217a0adc06d001e01cc28c8470803b0074284815a839f13cc27888d682b74d140ad403b8cd200ea0adc01d09fe093200ec01d0a32056c007806d00e611c40e789170c0226ac02980511292145c4a6838f009e39820e7c00f00da01cc573847082b7145c30081cf12ea003c21689450a32241c0f484bd02b607ea0f4c1cf128a18044ba8519120e0e3c0f441fb8a22253a0f4c0531dba1a4c14586630d0e367424785391b81073e34c85111121035e09680d6803b2614007801d039e114c48084f51281073e0f489bc803b003c036807308e211b42ee89850d3e250427b89c4801f003c00e81cf03d301b403882790041073e036807104f2000406ac26110d501f6278895e809f21c44d581ed113100861368000803b003c00e81cf00421b8c029804d00fa2464195884e8043073c00e8605001e014c010804d00e603547638ec5074e013c6df81fb07ce0fc41be8ec2809f00740078ec700a63b141d3804d01aa03240278de703d2073c30281090e1a1eb422684f9089507ee064844b0f4e1ea437e8fcd210e037c70081791abd07a60e7800f211a088448b41cf80a6003c00e804d01aa010c12381fb0582095c0f48871108e01ac4a481ce83f7013406a8053009e07ea0f4c01d001e07a20fdcab91bd107a63718247009a0354029804304ae01bc0e3931902be073e43a8325109501be42f84f710a5010e76384131d8900ee028804f03f50076007801d0076010c2fe806d00e201bc2ee826f0c4501be007801d0076010c2fe8ed500de423447e406f80de01b4039807119ca00841bf800f18b5010e57389c48077014c4558237063e003c01d85fd0a2e14442848949066e3b54021887d114e213c92a890a8087091c0218a99115e21e2021c311039e14f42e6874b008620844428929108d073e037806d00e201cc4b784ed12a5010e13e83110b9a1d2c327925505f2207c40c885510b60bd4433403b846e007448c800f048e013402981a51c5632b40d788ab136620fc021804f10ea07a40f681cf1bd23b6c701812b00aa46f401d8718839f014c45589b3009a03540288413039e3b7a123c04d01aa014c0288e610826398a11bc01d009a014c99c83e10cd614641ef4041808223f20e7c4130ad2398a0abd1b9215e23fa00ec6a7001e00744028079039e01e40ab401d801e0074110c04d00a601f62ff8b511211007600e8ae711fa003c0108073111a0df462d40419f7a259a00ec00f02ae140c010807306fa) (ReplayFast.packedGroup 6 0x2844613408388261fda015ccf900ae039406d80e11906309c604802b19f60ecc14e81a08057050402e8bf50a8214fc0d484ab18de0494612802b19ea3e9c04190f8853b019c0708c0901b6309c04580e51906030467c8525053a310c0d487f518dd0a7602e8bf50a8214fc09e8497053a12cc67a839521e647521aec3bf01d200fa1acc3b719fd0d0e2c58cfe8683150c29e81dc86230b2467f42cd875e122c1b942c98a7e14f410b83b70b15066e68787648277086c0294127895a33d4025805700ca0eac3c240fd81a6034467c8cc304360812032c5410a7e125c2568cf507560e5202ec05d033e320a031c34319d9017602c8ce1068606d4676405985920b2c86340578a8614fc0318057190604c409b812b1886338462c805905660b2c65790b10275016602b8c83025631640988c43026e338409c8cfb024e2fd407e405780ae064c62c812902e6310a02bc05719c204b40cf8c5880af31bc02e8c4302523164077805900ae150c2a080650fd21b3404981978336309a032ccff00ca018c09ac53f0a7a162a02ec17f1812023409a805d00b2015c03185430a8204ec39987370d9a1bd407883411cea316209dc5430a7a0c4209ac05d00c6150c29f82b3032e33ec09a812f0276310c62c8ce102e60b2c1668c6f195e07cc39e8fcd06810c46152831086832fd40bf8c09011a029c8f483e707ea33c467c8e1b0a71065e0cf8c59025a33840948c430566016402b85430a82065c657821d038605cc0bf83c1078631bc6048cf119f203c404692b92401065e0948c4300b2015c03185430a8214fc0f9873d0e7e1c040cb8c27032a31bc07886d1067f0234198c17f1811065e0948c43032e0c66049831382e631ba188c1dd1935065e02e805900ae150c2a091d70da233b4078819718dd0bee33391a885f3034c45d40f9891e03e217ac485005d0bce192822b061e4bda16ec1370df10b6e36581ea85ab1af40a94221844226b418c86a50bc60b460de82c389d60ade277828a851b117412640218042278c16189e70a1a0a32010c2c313ce0a3415b89ed0586279c01089e9261a20bc3e4850f04da172c0fa89de8043008436289eb13c20b0c4f382b713da227c32c881f10321ee4773816f1f360e1c6234021804227ac4f082c309ee279a161c2c313d61b1c010cae704e200844f442c393c213c427f89e4856f278415b89e70a222794161851109e22792161c9eb248613bc4ee42b78a220a364f284e913c109ae15f8b3083e313ac0dec02513de09a40de8b0d0c0a09c400085cb04d62a3c19581f1161617a4363828b051a20bc79787c912f607d40f28af31c9e0b44583428d837a2c344f7832b26ba0092135c1bd161a0b0c01241f1837a2c341468a8f03e242f452141f1804a06f458689ef04d23dec41786ab0d3218140f881bd161a0a345478025038e4ddc18b815f044a063418a8f8c837b06f458586bd004a181408789ee837b1a642848d18804b2c2401285fd037a1b0496e41bd856e2c1c52189ef004a06f4579826b0a2e1112135c0310fce1b7476641bd8a32009658681bd16160a345478289056e27bc58681bd05aa2c1c2f9865706562c2c7a6882f1e5e0a34547869716120c54135802506be290a16acb0b051a2a3c0b586f285a309ac88d8a42837b2c244f78b0d056e2c1c32b84bb061a1b142ed82d104ea4bb40de42d1892e0afa15bcb09056e2c3428482b7161a1b0415ec8ab0cca2fdc34084a721aa3bf41778c2a856f0af44f782b7151e1b840f282c7257a09d2163c6590db50af637081e51486196c36d89ee856f1d34163428d856e2c2414682bd16090b0e16182938bd20a4a161c32511aa0b0c583865705a22c247a7882f105620cc35587c91df21e0437542d185860a341688b0b09760c343628b070bde08ac6a38f3914850b46192831100490b0e1688b0505aa2c243a682c285ab0b4458285830b8a16144f78269045e17a419288d311aa0c3c0eb90a106a60d3c19880cb012204dc85242d18cca0c9446a828d16120b4458585df102e4c5c369928b13de079405487531e5e1b7477c87470efe201c37542d1851a2c2415bc5c7056d0b1e4f78b0b20c2171c2e68b05051a2c22161cb0b057b173415bd06113dd0a361468b070cca231a146c5ef15ce359c5854245862608ac122411d8442047415b8b7e823b0af4145822116fa0474559828d04422df408e8ab30d8207ec5bb864f253e252452b42c1826e4aba15ec50916fe088415bcb7d023a30f45594221863a0882158c25f0ea618dc776422184422df4158897116fd0ac61108b7d023a2acc1588b7b122600ec58042b1844212ec5be4221823a2acc1108509187a2dfa146c2b116f5088615b8b7b023a2acc18885d5051a1b04110428d851a2dfa15bc11d15660a2c158ca050b8e0c44191826904e61df440083530a464b2a139c3110e710886145822116fa07ec5bb864f023a2acc94f8d4714ad088608e8ab309761af44078b7b160209b421f830f03de39e41398eba823b0c5c08e84bb023a08841588b7e844328145bd82690bda047418b885105163c0c58093350ffe3b9c7b98f7514ad04765be811d044201e458086c90a062dac2ea8a05044e0c5c13083151a0614245bf832b0cb216ec779882f07de4a22110cb7d258e0c54502826105121754113831716fe0cac63c86490376)) (q (ReplayFast.packedGroup 6 0x34606c8521190605cc0688c6e81b3026402b8cff076e018c67091c500820154678805b077e00ac62c804700ae3e2c45f80c104a2330a068c099008200ac62c80470a861504078808d251d026624b805b00aa33c40158c590932213467a404180aa33c402d8035188600cc604809901c614fc41c83bf126e0104721409981c60efc0a489370039016e02b853f0a7a33e40688c830132016c69a872b0f2e348c67f4099813206b406c409981b2309c04c8c43005631640688c8319f2015c075c6a11a6902660688c8319f2015c0bc80991811036667c802b18b231bc07880d9184e024c09340d981a2320c0158c5918de33e4069805519e203640468c090a463f5424b80ef19f2034464180571a6a1c9c3c985410a7e0e9c07b839281b300ac62c80f1008e150c2a086d10e5203446418cf900ae34d2068c05519e2034467d83c119f200ac62c804700ae150c2a0814d01d631bc07880fd181200cc067808d0da21b343788107184e036400e82030dca0e9c8f9920f19e9041e0158c5901e2049a07ec0fd02fe310a07ec05519e2034467d83c10402474c01a805519e2034467d83c10402080c075814d19f200ac62c804700ae14fc29e840101fa14b424e80b917aa129c3528973227234e467f8cc304c649aa07ec05519e20f0407e802b216e3162075c05519e2034467d83c101d603f624b884881d700ac62c8173188603b401a80470a8615043f987150da205d4604808b032a309a068c0d1190633e40758c430056316407e80f1062503f667c80d1190603ac6218107184e03f409f8173067e31ba09fc02b18b2011c2a18541098e1c5409f86d0820f33e40688c8301d6310c0838127027f00cc198412781920154678802b18b2011c02b85430a821b440818715081e104c08b8cf5092e3f0a083c0eb0632310a075c05519e200ac62c8047006a03b40758497093203f467a8c271f86032420781030116024c604817518dd040e2a18541271103ae0158c5907661fcc38e879d0a3e03aa068ccf901a614940688c43091e00ac8c58c5881fb0154678802b18b2125c24c80efa36633d2068ccf90a4a034c1d9805519e200ac62c805703821c9c3c9805d19ea1b4c1f38731081e3f0c24b8fd51ad2049c637405d8a8214fc24c839480ab017467d853d0a8201541664069a386438c0a0405d80aa150429e805d188603bc908405d80aa00e42a0853d19fe0ec41b88069190603f4670805d0056316402380570a7e14f40098cc3042a034408140fd80d2320c2a0853d00aa33fc1d8837107ce0d3466183f119f21b5c68140b98cce1362034c53d0a82015467f83b106e205fc1fb8c0880bb0fc467c405581de017464187870e2600ac62c810719f605a4621814900aa034406980fd027e330c67c8caf18de004c05c8ce080ab00e43bc802b18b2011c02b806900aa03ee0ac8cc280ab00ac62c804700ae1de401c80690406041c67d81691886052402e8c830f0e1c4c390820519f203ec6138cff19de08446578c9b035a40bc63782b300a903ee0838cfb02d2310c0a4878b0dea1e1c3c98039032633d407d80e1175230220c9c5410a7e104c1c941698ef21c440158c5900ae11aa0acc21519fd050624c8d70827f032c093c1791811041e02e8c830e421f0402b848b0a423faa02ec7870072017207dc7790f1e00ac62c804700ae14fc29e8c2b040601a46068cfe81df0ec467f40db995e338465e8c9a810700ac62c80470a8615040bf8173181231bc04680f10d9901760158c59008e150c2a08199034631bc61380f100c900ae0cf802b19e200e42a185411906017462181b3036a06a46138ced18de0114062809301de4d4436886ff064646ba02ecc83005633c402e8bf50a7e04f424b84ab036606d40d48e75096212d467d8c2719da31bc67a83af018a024c20587830e0210648eb8cc3195e14e42e0402b8056330c0cf81b519060d14676406581261b3201fc709210500ae2a1853f00560efc074810719c20194641813f12aa34241018cff195e00fc67d82c90fd21bb40f982b9033a33b201fc13f00ba2fd401f81250a8a340a032c02b020e338402e80db027a310c0418cfb02b203ec101821f18de019464d40838056041c67080db0a42020c02e813d1886015c397870f25fe420c61381a718dd036e015810719c200fc67d852101b500fe0ac8203043e33fc01f8c9a820f088c1ae40db892e036c1ac80eb80ae132a06dc7c701071d0c1884063876e0e0c164402b833e020c0158497190633e467d85250766034c67d8169190500ae0318c27008a017409e8c43006a067c6418cf9010633ec29280d30056338402b90eb23fe33fa031c19f190600ac67081b100c5020e0cf8c830056338467c83c119fe050c069805d00ae150c2a08217076a020c64d821f003a2ebc0708c271812011401990e50116049c36680eb0249020e10b805d006e049c07d813d18de310c032c1fd068100fe01b853f0a7a01940938c0d0f3500ae67c85410a7e0504111802b007e0ee467f83c119ea020c641819318de30940cb4083844600fc1d1805d0a86150429f853d0106310c09e8497072a0a943ca8c9b0e6a08440ee408399f633e429280d30096088c01f83a300ae150429f8035010630240d98c2708260e4c72a87930c0a1b5410892391935020e0838cfb19f214940dd80a30106) (q (ReplayFast.packedGroup 6 0x20a008c011017e00d46f280f1007200f402b8eb4807b00f475d8053002200d46f280591d7a470c02ec84d1d6d016629b87da80af004401c80351bca03c401e8ebb00a6015c01e8ebb002205fc6ae83f701ce014c0a280351bca011c09791c3075e122c75b83bb083a007402e861e807300f475d8053002200e402bc0411d7900e601c80631b1900e600880390186016201cc093006a379409787190e2a03c4008803d1d76039c0a2804700ae39e475f91bf1c82087c00e83bf07763ad475b803906ae01a404f86d10ace05dc72b4057806a379409780111d7e0edc10a840700b100f60318d8d019203146ff809300ae014c00880351bca14b43ed8eb5007a02c46ae91e92146215a01ec01100c6363426d803d0f1a016201ec01100ae14b40318d8d00a6103c209851b1d6e069401e40638346004202bc0b11d7a0ecc6ae80cf07ea10b472880c51bfe47cc37d87890892103c01a8de50dea1c5c078805323863adc7e18eb5080a122c0de4053802205cc01a8de51bfe03c402980b91d6a125c008817f1aba023475e80351bca131c38a8fcd00ba47a2029c4d1002205cc6ff80b91d6a00e424b80351bca011c683817f1aba0fdc16b805700ba3a8403191f3025a390437a86e900a6084c00040b9802203342968d07002203341e0814508fe02e434040cd8162357475e8497002202fc01a8de501e2023426387190e0600440a281a3034a363475980c322ea475c1298e571cf2039410d8ce307720efc75b91d51d7503160b98010817f05cc6ff40b182fe004202bc3af074a3af42538eb6807f213475a4011806a379470f812b00ae3af401f8dff002214740428fd50382125c24c872b1d6e1f0c29d884d06023ad2008ce1f00ae00fc6ff80351bca3af409585210516122c75a80b10022358a058cebd006a379424b8499012e3ada01fc0571d7a387c058852102f21a8c6ae80cb006a379409581c102c206b439486f3007e3632058ce1f010a147402b8ebd006a379409581ad1b1a0704394872b1f9a1f0c0bc8d5d01be0f9c1fb8eb50da622dc75b40579c3e015c2948ebb0162021428e80351bca04ac0e0872d008e3afc1da856b1c820a9434040b1806a379409580470cca19ec75f824b00ee0be203dc1ad1b19015e0a480351bca387c095804700f63aec06980570c82128c26c87db07460ef475a8eb71d7e1a0401c835707e20a9472082111dd64ad202bcd0700ae3a8433d853880af01ec75d80bf029200d46f28e1f0256011c05884d90fb60ef475a8eb71d7e00e410b80568163387c03d8ebb01a602fc01a8de5092e3f546ff81791aba0fd4058407b8292341c1e184d90172128c29c807a817f052470f8d070a463aec1e184d90172128c29c81491c3e148c75d83c3017201ee03d8cb8816300d46f2812b03823f546b48dff02f2357204ec4931d69021606980851d7502662478db8812f3f0c358913d1c9d022e065808b1ab9021606580c5010a35746c68451211d021606580c51aba45f46c6405982fe357201ac19f006900fe1f39224806b387c01a803f0a423af201fc0b10352062a01ac09d1c3e026401a8eb7012e06a40da8dff1d6600fc0d98d8d010a04c46dc8059027902160e083910e4e095c37e8e57210e0b2c2078fa2806b00d4750803f016236e470f8131013207043958c351d7d00d601f81a91bfe02c46dc8e1f026200d40a1809d01320704393872d0dfa476475d8ebf241622e404f82151b1a080c72b8e79175e0b2c04240b1813a341c07981b5027a06cc75982b31b1a225c64088691cae0a9475a82571c823afc2a88156807f027470f8ebd027200fc0da813d035206cc7598dff1b1a0e4412b8e570596225a01fcebd1c3e04e404c8db9035237fc0e0803f0e51027604e8db909563af425a8eb70752387c24b80991fad027625b84b11a0e14e404b4099818a06cc6c64097836a38c2045c0c51b1a025c06980bf1d75020e70f8ea1026e00d43728709028604246f240779d42085c75f4063806e07640b9817f1bfe3574078805d01ae395c09d807680bb030c02dc1a31b19015e06983a721d9015602a811d09f62f1202ac4ef09e62e42029c21f00a501061e18537093900ae1fe83bf01c602c42ac9152802700ac62c805d188603b40098cfb0132131c38a802b18b201746218709002603e467d401380ba004c03181908027004c0d18c26802715042a1802b18b2017462180ed0082011c0318c0901161b4438a86ff0d9a015467a805b00ae020c3f9919522ea0e24159886f03ce32bc8178c9b02b2083c661801319c1020e0158c5900ba310c0768041008e018c0418c0880ab0154678835b23ca016a041c0c30116040a031c05519e2016c814802700b6015408f8cf080bb0154678805b077e01740a4806318120ff407191d30039018e031805519e2017402d8cff0756073467a406380c601040158c59008e015c04186ed013a330c06686e70e8633fc0318134813b01740a4805519e2016c1df802b18b214fc00980e9040a342410f80da8107018c29f853d0fd20d0a031c05d0292016c101820501f5017667d805d00c6302202ec09900b60154678802b18b247ec0bf817919ea320c63783a9013a0172031c0d119360a946708cff0132010402b8063059214843f480831905034602a8cf100b60efc068820d041e330c67080e904a1) (ReplayFast.packedGroup 6 0xc342e585e9158a1964733862681170a1c6e192bd01162b3c2788ab6818f1b946878242818b089c11583170041030e27782208183057c4a840bf802e00ba05cc2bf153d02c66ea8ab0814b0c941958020813f09c42dc8000813b09b42f4882f10661f243c089fb25422fea04cc3250bd242847d0911306a60d3c3ff83d3028e04dc305860d0b06103204bc2931fca244c18790a122261ffc1a9834f07a61ecc4fd403b922600ec15f409383ba090a046cfb30d59022e33a847c810b17ac4fd4083862a36ca040c261141501fe0408a7f00fe020a040c08115ce29f2041ca710102015453e4081809a2a0404082d514fd02060268a810a1201fc538404d94b6013453f86510102206481a404d9786292c0418a71087e17a4040804c8107490c4d68a4b122628f2040cee726ba0cac4ea407f89ee296a038c00900e20a246bd830280e30a24042815f04de03840c64009801201be177811120850026041800905da4404037903f00120bb40418aeb051202140378da700aa0232037c00900aa021c03f84bb08da143c37940098012199c037400982b6091c1448009003a0efc22b902b011a01c4181826f0462022c49540098976020c30282890d2e020406080e701c6037422e80e9011a136c038846309a6022c32a86630cca410c154839f027a3c24181817118fa08c418281e3063e153469b8093057634dc01987cd18fa026411e8d8b012e12646c48e5300123a6a04cc09901ea383a04cd07f076e0eac74640938f9a09d42eb82bb0126025c18a823d176628545a78c532621025e6e392131ba1024e0528093214e37b2049c033047a02948538df71bf20edc83f408d8a360484371408b85121a5c2b2938f0605020e04583c30512057c046808301c607140c3408d829205f426c408b8d2e14dc230937702be06342d785b70855021611187a481070934155406f851201bc181407782be0632036c5dd00d30f0471f406796ce2d7c92a8a5280bf0e841e2405580aa1b2403c81bd00ce1b8445586d300be1a1c26b84d500d23424234808280bf019c02a8079037a0214279811d11561b8433286c90b66140c02f806d09fa3edc04080e51f5614ec0b6807680db22ac37086c90b66140c234846708b201b41cc81d506c214d202fc0670dc2087436488ab0a06189402f846908b201b46a4408595ce140c02a8b710a122e6432c80670dc2079436d8a0c80cf01545738067010a2b9c281805500ce2dc45c8865d0a7e01e40de868b0bde022c43284fd171604742e783cd1dae2832045cae700aa019c5a48ae70a0601540338b7100f206f41e4868b1722197429f8a0d25ea175c401882e810b14245cc408381c2316a033c05500f206f427984ff02390156033806900ce1b2428385031a8e01dc370805480ef3c1c79280c7115501a636485290c49019e034807705d20bac0ad806680f73ac42478db680d3140c034846708b201dc02a86e11cca22aa02acae700f2140c27f850900aa09d403184f11012291c4f98b2112ae2bda03bc6c90d0d01a6364868700cf1b243d7853a80c7018c13a40438086363a031cafb167e293c4fa89571671015627784fb00aa2e7c5e58a1d16aa255c5364061826e0be202fc3bb0c49017611782b120f5016e138811a80b31a3c71b4057862a06e200ac2690029014e1788ea2807f19a4560403d9a5635da01ac5dd0805004618481888017002c008808b1c3d004602d803d1d7a00d46f2805309323adc24b800b00c2017c0088db90252032475d8531109a39b49188eb50c0a159c23591331d7d002e01e803f1ca200fc01e8ebd090200fc28e800b00ae016475b83bb007a3af401a8de5002236e4094804701ce11b41f38053092e130c7e183991d6a0d5430f8c69003a052c03b4059807a3af401a8de50932014e0298057807a3af400880988017015c6c6803d1d7a00d46f280111b72103c02c841d1d6e12640054059807e00f475e80111b7200d46f284c3098a42da02bc03f034600f42c8403f807a3af40088db9007e123c029c0351bca004485b8db8807f00f475e80351bca00446dc80ed0252011c24b84991d6e014c085870d00ae473c8d8803f1d75015e01a8de5002236e4076812900a6042c388879d007a3af403384cc80a700f475e80351bca126475b84970022025c975403d806a37940088db9025200e428e803d1c3e021435081c0807b071c01cc05300723aec01a8de5002236e4076812900ae00f40ca81751b1a05946ae405780a600e475d80351bca00446dc80ed00ae387c06985231e45015e02980391d7637fc01a8de5002236e407681290216116c38386fd0e3e068c0d28d8d1d66024c02b832d0be1015e06491ae80a700446dc805307820272029c0351bca00446dc803d0432127201ec0391d7600d46f280111b7204a40758e1e807300e4008818b007a0694759403d8786039c12680351bca00446dc8c9f1d4100e601c8497002236e401a8de5216e00f40298d5d07fa0272029c3e7006a37940088db901da04a408b87151f9a037c03d403d8072125c01a8de5002236e40768129022e1c6438186a30786014c6ae803d00f5014e3389148807b47e48ba840f04c24d240748e78807306641e184d9040e3afc7508e1f011600446dc80351bca011c10b803901063ad41d5805c80733a840088db9006a379402383b1042e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0c24f911b13a2030c4e4404984da172c2f4822b03ae0a4c48990a122263ce40488585069e4d7c1a94033809a00cc0a986a70c0a14746974033809a00cc04580490126026405b40938066054c08680190d3a2cac0aa93a0809300cc026830d0116054c195809500321a7405380490caa024c113832b0bd21a2c35587c9260249fc12489fb078e180c051842d26090256019804d061a022c04a8049865617a47a686db105e012435582fd018902560a986a70c0a1b2c026830d0066024c13685e90c6a1964063809503ae42a412f40c7862e013204cc60502a61a9c365830d0126089c086826d0b96092c4d48b65018a3d142858bc501320a62062c093065609b42e585e91e9a345477487fd105e16142c181370d561f241248ead13f502de026830d006604342f480b715064c5418b8a98816f0c34049832b0bd2199405b80c50c0649fc4178f791d0a3d3a062c093065614f413685cb0bd21a2c52a8f7b0cb64c54603882f105a345436d8aaf056a151c35584750a9e210a05bc30d072e295460382df0f41022e026830d00660cac29e826d0bd21a2c04580a6812b2abc2808aca8117089c3558895049101360268033016e022c04a85e9021a0cac13680c5105e20ac41986ab1e5e3be43c0825d0232031c54c80cd82be05f2063c32b105e199c93f80cf0199025600c80c7012a0cac06b88330f02034206bc5e91ef2298c7a740d181260cac13685e90e9e1b743bb87ed04ba079408c8e4f24e62a9c067c5b726ed031e00c810d065617a41a58a65105e20ac41986db0d563be43c0804902322a6404a8f03093e0afc15b8bb6812b09b42f49335019d022e01980b717f616142f489fb0126089c086832b0d160acc06380c5105e022c3558f2f26021fb494980c9012a03440ed81ab03e503462cd80cf9e060afa045c5e9021a0cac136882f105620cc3558f2f1df21e0412e8119011503362f489fb00320cac136882f105620cc3558f2f24fe3be43c0825d0c0604645e183ec818f19a419580c5105e49fc2d386a4818b0cac9ae40b786560aba026c0330126043419585cb0bd2031402680b725961ffc77387511ef20de43f68a8314aa19640f28f6d14cd02de0198093018a01340a986a70c0a1b2c195826d0b9602dc68a865b0cb229542808a66816f00cc04980c5009a054c35386050d9614740198093065617a405b882f1ef20de452a86590a2a299a05bc2270bd21a2c79793012526032404a80b70e0a1e241f4876a818b054c35386050d9614740498227065609b42f482931fca244c18790a10b061ffc75c834f1a4a27ea049c32b0b96024c15792ca81270cac3458093014f20bc9ae4093844e3cbc9b584112525013602686690066043419585e9155e2d9495e8b4f0cb23d34417927f0b6e3cea045d2bd15310136019810d01161884026408b9c5e4162026cf75153100ce2e5804d0066022c489809315c628ac1958227014e2b1c5b080c517c63bbc1e6807d177d0316727839703ca0b1c5d540a780660134045891301262b8c51582270656172c2f4868b10021ffc7738f4f0c6201f477683cd177d024e049808b12260134053832b1eea0082053c31501260acc04580a70c521d62053c31504da172c2f48f4d206620bc41980cd0d561f243c0822913f60d3c1a983f5028e04dc172819b0485024e045826d0b9617a403f8f7b0cb60ca4417882d1a2a1aac3e4875d13f60ed42218093062a489c047855b180e18bc11483f505c60b8416280c68127022c03f8f7b105e1f2456383291e5e00cc5b08a2b0fda3b340f28e4f17c5022e01985e9011601fc7bd8329105e3cbc3e489fb085a024c59a80c50fda3b340f28be304ce199493f82cf24f1024e2e5826d0cb60ca468a85e91ef620bc3e489fb076a20cc3c0882d0eba1aac18a9227011e156c60383530c5e08b411482e305c2034c16286e51f9a1cd40538092818b00cc515408b8066013413685cb018a0a4c5fe88010db2033c5158f750115033e06282930066033a062c03304da17a43538605018a0cac11381530d9614740688d6703ae3f9418790a1132226543a287ff10863ae41a789fb041e032c16040d180660314067c04d019e3dd457140cf819e022c40c8ee726d1033e0268f74818b00cc0268a2b1b86008403e8a1909e22822045c3151cce3922019c04d04da172c2f4808b064a08ac0eb82931fca244c18790a122260d4c1a787ff0122032c09b89fb00663c0c05388ed18d5022e045804d1eea031400c826d0bd22b6499a87ff1dce4c34562850d09d62b3a062c08b009a3c0c15f92bd152d022e02685e900fe3dec41787c913f6022c00c843f15b20a2c24f84ef1769022e00c8f03057e2ca40de850d09d22c7a026c31d011601340678f7a8117036c04580c5061a09b42f486a70c0a036406b8ae3214203441a740db81160c9418b8ae281b34af406bc08b0bd2033c7a68659063a2eaa067c8330f0220ac77c882f0f921aac045831d062e265408c8ae2819b18ac314808f04da172c2f4868b1e9a345441788330d561f243e8878124c623044fd809107d60d3c1a980cf04220b72047c26d0b9617a43458bf9180e3dec32d832905c620bc41690330d561f243ae862b0c5e156c93189fb058a033c44a808f07e6434a045c699061a1a9c30280cd0116013460380d185be0bea066c3171b86) (ReplayFast.packedGroup 6 0x144402f406b82f604a2033d0d504dd017e0bf87db008210140da405b89da4bc200cc107003203c202bc1b3020101160228e38809f019c500403b82aa038427580da804b115c146401182d600ec36082e7067619e401282e70d2a14342878161002216c44c6403b89fe14440d0401182c20042007c69505ea003a012c04f0b7e0bb417386950cfa331c0d2808902c2071c0e1850f0a224e340d085bd1a2e181422f8e1b0aba00ec15080248077063c152803a809f19e402784e303fd013e27f85110342068c0d2850f0a1a066417686950cfa331c2c981c30396013c02f818302fe0b9c2de805b00d616f402380571b55016e100805a80bf0b9c02785bd090612143028d77014200bc0e7805f1fc61b840e8802580760094151807a839718440e54201861e0c5408f406382c2013a002c00500c5019e002806683fb00149c941f5800a0b6a02bc00500ad07ce0028e8683e3001499741ef800a45420f3c00524bd014e002805283c7001440e41dd800a32820edc00505fd07560028b6c839b001489041bf800a4cb20dcc005140506d600286f28367001481141b1800a3f420d6c0051e8906ae002900c8353001480341a7800a3f4a0d0c0050d95067600289c2833700144b24197800a25820cac00517d5064e00289be830f001447d4179800a24e20bbc005147d05d60028a6c82e30014533416d800a28720b4c005145d05960028a1482b700144a54159800a2aba0abc005169d05560028bda829700145dd4145800a25f20a1c00512f105060028aca827f0014464413b800a231209cc00515a904d60028bc4826300145cc412f800a2832096c00514ed04ae0028bd6825300145ef4127800a2762090c0051515047e0028ade823700145d24117800a2cba086c00516b5042e0028a268213001451a4107800a2eca081c00515e103f60028bf081f700145d840f9800a2a1a07bc00517cd03d60028b6681e7001451840f1800a2da2077c005167d03b60028bf281d7001457640e9800a2d52071c005179503860028bc681bf00145f640dd800a2bea06dc0051675036600289f481af001459240d1800a293a067c005153903260028b38818f001451540c5800a297a061c005171503060028b94817300145c840b7800a2dc2058c0051579020e0028b4880ff001449a407b9b7a122c2478dba809f013c14a825506160f8c1f28297005d01ae757851f1d61016e14592e500f501366c780c91d8d012e02384f709d200141878ad480933cbc0f2897a808f00140414025800a0a2c0128b6d1c3a022c1798b48807708ec01d8d4d0472350a01dc23f047a38ea018c0050d96016a00cc005146a2a2c0188bf0800b00ec002801917860b4408e403b978600ea01fc3cb079e167a01dcae70096011c026803b000a0f6a01dc0470096013401d806b09ea001400c81bf1526144c115830f164e191c2f48fe500921d1401f8b1e80d7011c025804d000a13d446f88e115262bdc05382d50c8d01360028019163a2b345dc8913082a2ef2025c04700d6012c00286bd013d012e01d8019009600ec0238005003201340668b9a809b00ec023806b00fe001402680cd173901362f4826d266a1ffc7738f7b009901fe0028019177a13d45934047808e00641614047803201fc2748a95063a2b9c59680b11492400c3bb88331ef6011a058c22b00320c3c82c82e703b207bc4608b310e8a0c942f48fa080ff00ec00c804b819a06fa023c415166100ee01d804b008e13a401d804b008e2f0c0f84047978601fc00286bd008e2c9a03fcae7000a027a025c03b092e012c275807e8097125c0028bc3057e011e27a811c8077006420a8019007600145de849717860adc135403f9e92230201dc03b0032125c5e1826b063a0a2c002865909de244c566828926ee030488d8a170b6e29a47c886db24e607b45db403b8032125c5e1826b063a12ec1458019000a13bc5dc401b8096011c25040058162178c286801b000a00fc01d850f093e172c1368155154607d43ff8ee726d20082058c03b003214340df80050036127c57384f5016100fe24f803f00762b9c564403f80762b9c002850f007e02dc179850d169902de01d850d04e900fe01d8ae707ce143499d403b8076125c0028bc3057e0bcc0028497007e01fe5e182be807f006c573803f093e13d455d403f800a006c32c8f85105e1f2401d8439010900ee5e18497000a0afc24f8ae70036143c01f84f500762d1a01fc4f51541006e00c850d000a1a9c5e1826b15ce006c28782f300762d6200dc0190a1a127c002850f15862b7432c85cb04da1aa400d882f085a284c3558ca31e06028c18682490041001600c807f093e001403f849f00322b8400c807f0a1e2d7428680b7063a1d04143803e816f006453c900315ce1dcc5ee87c917862b1c135407f97861444287807f169613d457e407f8a1a144400c807f16e613d40df407f8a1a127c288831d24921d0425d85ad1b9e11d4325803f00fe02dc49f893d172e2afc92b80a6816f14f432984f514a202e203fcbe900fe2664572899d0642029e115830f0d1e17ac21c826d13f6172c40088071df21d1c95d8781207a0bdc93183c907a20f541a9828505064ae443140998c364e0202cc4770ca6016204aca3b18c1024e13e81ed0be63d1a045c4f909ee0092026c31b0d32022c933804c8117)) (q (ReplayFast.packedGroup 6 0x7940b141ef84561744777403b9df600ea073c60501cd00c63028030809f013c01d4025804a00ea01ac035007501c6038803a819f033c01d40578c0a015a087c605021d027e302809e8013002401d406d80da00ea02ac055007507ae30281fc83c70af401d41dd8c0a07aa03cc079007500f601e803a800f001c01d41d59b5200ea0e8c5b50075073e716803a83974ce401d41c19a2e00ea0ddc247007506e669d803a836f369c01d41b398e600ea011c02300750696455803a83434d3c01d4199926200ea0c1c1fb007506062a4803a82df447401d41698c0a06ca0b3d02b00750596371803a82c71b8401d415d8c0a06820aac6c10075049e364803a81f717fc01d40f98bfa00ea07bc5fb007503d62ee803a81e7176401d40ed88a600ea072c61d0075023e312803a80a3031c0478efb00a20c5407285d514520a249bb8317256242f411285b7046200247c8831f13a61b8451184891c6a20bc51086ab16c5039604786c9030101460b5805081c30a2c2788a168003002c00080ad00cd031e9588335024e0cdc0848289019a0594047815f062e4ddc00490ef1f2216fc3708169018e0c5c0048659134a20b43dc839b0d92042c0b7812e818f0e1c02781b8811f4ac407092c7066a0c7c01d8317018e0c540cc81a10a3a4ddc112808f01c9031e96380e1063e00ec19a8127226220bc3e48317051200c403e816d02be4ddc0e3807b21de04bc2db82331f2213bc93980d902d2059c88f80c681d7027489840e7807606840a940e5908a210404e930d1efe3dbc1fd40e1a58e042418b8199011a07d2047c315011d037e6cd811e81830c5430c40078d26001a046c6c31d9d020618a87d880f70c5c0b1406d878601b200ac323002901d636181ee80df0c5c037405b8cbe01d200fc32b003d001e2ee8006808317840ef807a807700ec0208b470a0e016a01dc03b0082282a01dc03b07a6016c02085f9011a2dbc0408041018214245cb40c18cb2175419592e90c563b62046c50300b7023402d803a811b0104145403b8076010408e403b807601042888b968077010435384ff034209c401d4041810213dc0208509011a030407084ff01020c54328869b10323b9c28380e501be2d4c5ce87b1257a2b4a072c08109e240b45a940e18baa020206fc4f10101030628480c0811b13fc04084f1011903061b181ea811b02043288bc914d6020432d832925d217dc50d4041810213c45dc816b010213c45dc8add011a02040208ba114e9010604084f1177215545d18651010214442878bdd0cb20c54020408d8a1a2e8a040c08102aa030404680e08103140c04040c18a1a020604080ed018214240aa40c1811a0384040851101d9023627480c081030204353851d006102060aa850701e603d404080eb039617d407d86591e9a20bc79786a70366244405980310a3a08bc32c8f4d10563be431686390db60c3c4198781105a1ee475c808d06a20704104876702b9020606f808110ba03e206fc1e501f6196436d80f281ab0a1c33485a905ce11d472282d88103020406a92c701d90356353803101f6198406a80e101e60ccc2fb8f4d105e3cbc34582b30db63b340f280df0a0e03d41e9936b01ee40e49398fc30b4e2f8206ac4ff0d4e00c2040c08101da03ec33080eb065e1ab44158ef920050206284851103c60552035c65902e101a614482a880b7136c0f14051820205b4274812e809f06dc99c4041a63644a201cc1c7007100ee0408000807300e41e180e7049900e633e803b015a134402886250072145c18a80308077010402d803b009e19f40d28efd21aa4ac40508069165a2cc46e1811680d309dc0ee89f70c0d016e01d804100d219f40d2849d0782016c01c92b1062a0b9c0d38ec307e23b1a034c1d500d5016e0c18c5a809f19f431280e520ea0352020c67d008218942ee80e500d20352020cefd21aa010401d867d034a0b9c95882790b7a181a020c67b008206ec0a68efd21aa127461583c124f215ca020c03b008219f40d2814d00b63bf486a849d18560dec287807d0346262c2de8043009d06ee01d8b3705be06ec0188315039e2f7427b8b96839f195c0e784ed1aae28920e7cd571435072e19580f280b7060c337849c807719f40d280030cf61b8c62a8511038a016c01d92790782093201dc03b062a00e202dc67d0cf631540d285110dc6000c0c190d100b600ea0e4c67f0d020f0c12641c38baa0c541228ec10c5e36c43a24199862a002a033cefd00cd013e0278aac831f01cc5d64181862e002a0b9c6510515058e0b1924c820313dc276811c80b314f402c40db97c23f0c81c40cf80f216cc81580230cfe0f0434090370535016e04f827100b60002040c26d010101c618b80708143033c0de84f709e22a5427f8a92812b13a40de40898d0a004433f407ba64207a202fc07b00be1b245de80e309ee047203dc07b15ae351c537827d012a038c7cf811c80f742f40fc8317143e0a2413080e3062a17549bb82250c9241f408e405f83ea3b4c04f40418082072477e4041838e019c24e87db02fe010420281730302069402f819f034601ec044867d0c4a028203dc6050342002c03d80008113101404481a10143316c0ee8b2c81130ef420290d515f222ac70b8d170cee4ce41838d5b0522093c0448241068e344a044c315000901ee19e860680bf) (ReplayFast.packedGroup 6 0x7ac018800304da004c15986690036001434b815f066a0a3c93080d7003a432c7048df30b5e00cc73e80d3237a2f8441e8dd301fe121a00dc5cb04da17a41928fe503ae0c3c11589130ef61ffc84e834f06a627ec048813701a642ca002c013006e054c0ae8503002a07ac2f48003008e050441684770cb21ee40028eab256d004e01b815302ba140c00a81eb00060174417882d105620cc35587c90f723be43c0807508ee196400d81190026015a03ac15b0232004c0a0405d8bd23dec02e4061806e054c297815c80bb3d5c0b840479eae0502022c4ef00f900c600180370a3a00c201bc01500064b1c288803702721424274811e806f000c96385110a1206ac28c8037021a050c0a2814b040217ac1e9826d0b9608ac0858323257601743a9877d100202cc0548353069e02147ae820b026e10da01bc0150006144401b80150006144428c8323008a13a4074404589d2065c0cd80a6806f13a40b640158006004c05880150106146409883250bd205e403f804704da172c1158fe5052642843ff834f06a6183410b8060802b000c00980b102f201fc0238015023a13fc14580a7064a14440984015802602c411585cb02f201fc1e991130262142414580a7064604ba001c315002a00dc9bd88191dce004c00180a51efd000e00180a100be13c4050800300be004c00a85c7157e1e7c50740378006194401b84ed0026011414540378ca2028408e4015800600dc0ae80a1002a027a01bc0a10006005402f8507062a171c4fc876d00262a9200ec0d101490056065801500a2043c00e851d09e609a41958081062a171c56880c10eb204dc3148731076a345200ec0cb000607ac2838b4a802b032c001809d002a02340ee4015813a09a42f68003062a171c0ee801d04e60c8c00a809500ea1d4c3be8801028e00dc12e835300c2182a00ec00300390276065851d062a171c05280d90eda140c28388a511462a8c04e930c81b3370c06b40818bd2171c96580810ffe18a498440d780a20082065c0e70007142496380a101ae0a2c32880d9159a032c94f8003130e29a206cc5090229035e050810081974b1c08080df05161944278929f1b49028628884ff01cd004e00992b0812b17b42e382650b42115203ec0a10196045c03e80ef0a22025406b40cb814201f428480ee819309fc14040a180fa02840de80c909ee2cc2064c0a100fa13fc8a740a18a2214240da407d8142036441586d9019601f418680c920fa06f2065c1b50196015206cc0a126d20142065c0a1019603461958050819706f40ff80c88143032c06e80cb00aa02840de80c90b8e17a432c8e328197028419280cb01a209d42aa81b481a3032440d80a081970284065832f019209f47cf81bc819703242ea80a120c22722064c0eb01a21f4c4178f2f01b2032c07580d10cb63b3436d81e50191032e06586a7006103ae0658287022e19a417380eb0aaa05ac13a80a1037a196419286ad105a1ee47bb811305b2079436d80d881d706d4065c4ff01ae036407580a10a0609d432c80cb01a2061c3de86db105e20b4415883303ca1aac3e487b91df21e0408c82870cd20b9c09382d910e6416a075c50304ea196406580d1051e0cd47ba80d9061a1b6c0f292ed2125037628182748197141c27f80d705660ca432d80dd2656140c13a847b01a20ca432d80dd0d9e01540a8882b1df2034480180a1062e004c82540c982c60322051c1df0045025e07c81550cc6315203dc1a50cca0e1c3ef808880ef020c25f815680eb09840e1406f89f205ea02bc51d0026040c09d813f02ee17a40d38f79013a0c340e3810302ee196c0d380b10a06050423b850709fe056409c86cf02a206340c587c5131901162e38013219601140a9826d038e015c704806f0bda09cc8308015100224fc49e8147026e183417c8f5c80df370c5074057864a0c8c04640458042011428e8013062a015c2de801d115228e445680ea80af3c7c8638123003a07941638ab080270c7c0fc8097000a039c28e801300420114037801d1152011c45680570c52027497a406f841a007202bc31f0eb1004e18f8153062a004c328875903d5004e0b5805101ce09a418a90cb0d12071c18b815f00ee04740098df10146137c4754045821e008200ec1eb157d00160fc80750bd20c7c018816900ae032c0e3820f00a20a2419a9377062e01bc0af816b00f608942d785b70b7e08c41198f910a0e14bc2958f81105e3cbc3e4825b003a172c30681bf24e600147c184ef01d100760178125038e14741f38ca7080607a493983770b962f440d8824b03e600741268bfd076a3b6410187cd0089083e0fc809700ea032c19d802102820a1c33482e70cb2081636d81e51f95032e281803080eb01d4018409783f20814018826d040a07e404b807580ea077204bc51d040a0c7c27f80cb0bd208ac2e58096819717a411585cb063e065c0cd830f1fca0a4c48981d70b3242841a9834f0e8a1ffc0658137023218341f98773076a05b43d58e69089108161368204841b0c7c0ff420583f2081418a81dd063e1684400877d0b8e05740f5893f127a0d4c1a78137011a17b493a92cb028e0be2102c5e9063e1aba0ffc651062a1d62022c411008907f698a812c83f307e435b805683f704e427480b083f30ce496385110a120404145865109e229a494f8acc83eb))) (q (q (ReplayFast.packedGroup 6 0x143c0b580a700ae01740d280470ec2012200dc007003a143408040018006006c28681610002007404580311759006e000801382020072005c0130269000601286670cfe000c000801b004a01c4056800b00960072012c0030066006c0388001003a021401a905b0d0e009401081328067000c00d80711a8e006200dc00100360214333867f00721a0200dc00300360006001850f003a001c286800101e6010c01880db26c2018c0ed400180021434018800326c201f40638161000e139c12c85ad078e01ac0b781b1006500c66ce80311c51010e334805520b500066a380210006001c287850d03c606b40b0801d09b6351c00c81f11c0220c436f8045097a00c46a28ea700860d242d280008087149c711842d0346067c0268d8f008637646f340459a8e0064022801d038a1f5a022c0030a1e143400e8d470032001c764807703c619fc320936100fa10c41e48ec708da0efc0b384f5005100ce2eb8ed8801b00340c28e9e805f13b402f4029816202e40f780c2802713a405c4007800600a433380330102001c03390030ee63cbc009807503323b3403240298006004c01180330102001c0338053012a023c036808300ea40bc02d816300c9002600181bb02220622003c0030026059c01180330102057c03a902f02c6019476687550fc605f49bb83170012415400386b10b7e013a009c0910a7a00cc040801305be00a4030804500da11ec01780671e0a194c041402f80060c5c004806926ee074c0e04029812200cc040850d00da05ac03390030ee2016404140138122174429e80330102011403680830ca611dc7828067005205ac001803300ce0c5c144806d08ee020404a808f012e0184009815f26ee00148778075014208cc00e8f91005e12fc0b1835500ca1acc0f6875b07ae03246f740458106029428680608067020c022803309fe0072019c03300c713d403e403b800603d407b857503ee00ec05f4033800601143348079003a14349b0850f00da192c03184bf014e0694032809903ca02240198fca814f000c287936107ba03d46d1409f80060a1c17390450a0600341698791034a0e5c04f40a58a0613a400e4045814a0074001806100f20112052c4e900c101ae32d806a813b007c2ca81f50269014e18a809c8033069c0298066800f001c00c405f800e017a050c00703cd014e0038052813f001c41b409d800e073204bc00703510256003819c8123001c0ca408f800e064a046c00714c10216003851a8107001c0984081800e048203ac007021101b6003810680cf001c0814065800e03f2031c00701e1018600380e280bb001c55f4057800e2d2a028c00716e501260038b92808f001c5074021800e0cea00ec003008e015c010805d003a0cac2fb80650c52012200ec007003a0084028806300ce0182031c31f00c5018600380470006015c010805d0baa0c540b181e512f61d4c36c87471d8207640118bd280a3001c001801d008e008402b805d25ca014403080678bf2143c5ae4061800e000c00e80470042015c02e92e500a22b842d0875303ea25ea028c6890bee30e4113806100fa019431486310cb240d41ba805080cb07d436d406182c22f54561828b0cb2216202ec00717b2017461c8a9880bb01840038bd9065617dc02e4061800e2f6432d80b514e5012681a88210092058a028caa70a162b0a010c007003a011c02880210c7628a202bc00700ae28a40238da101ad015e00e850d00ae143c00e4057800e011c00e816b25ca015a02ecf4d10561b6418a805c80af17cc18a80570cae3d3441586d900bb41f41454057800e05ac5708ba716ba1d8453c8007050e2e9c1c7865d0be619a41738fcb03ca16744bd405580661a02023c01d008e05ac08f4047800e04a4085832b05e2080411785f7214209841a78eb9026e3ce40fe8143028a007434a8003008e18d4142906f128e1b6c417882d03ca08242aa8f2f0f72058c172811b05060354488812b0ec60e340324047800e0074094810b05e208042fb82a705160cac9bf850d02350076003804705e24b9400e80550252042c02b812b00ba04b400fc1ed04fa17dc1178f6f1e7220bc4168f2f0eba007a02ec007025204ac32b810b05ce0a1c82281e50db5015e00380030252058c0f28595025a069425392b680ab001c02b8b8c808f037c066801d803a001c02382f1061e4b9402a80579872038202ac11b021619643de822f10563be47ce82f7025a09ec33482e704090076001804701ae17dc00e805700aa052c5cd85d50cb205cc8194057808e0c341008315217a057c144811b025a43bc32c8f910db6058c0f6812a80ab001c02380d7051613c406f811b00260c5c32c8e4d0155011e0038b8d025100ee0b38fc303a9001e0018517000d00d62878507002a06d2019c67d0063000c019808f03a200c401a807d2102316a01bc50f131900ce001814f0786015426c4007800e0592018c67b0006053c1e084d900f2033c9664017a1aa13640dd83c10069001e0d785090a22001c1f381b4800f000c0aa8663012e00ec03e80311966000c07a8663030605542848017031219fc0368067040e353c0034031800603d4331815501f2329c0e480e4803706840da401382be001400940158006019c0db40138006205418b806700120702002c055000700dc0a9815d038e018428184ff002a) (ReplayFast.packedGroup 4 0x4004807d07ba004434a93610c9612140078017029a05240b08189001a00cc3a4802b0081003e0008011220100260378009016e05ac00180070cb20f9c004800100221a5426d801b0b5211d40078179016201fc1929067105a20ac3dc8ef900f618cc81e803f0051006e003865900120064833882f105a3cbc3ae8003003202c4062827d025e0c9c049859503ea02e2004c01d0012018c006c0030002004434a80f507ba05ac01085a9090600f400d8031001900869b0800302d60004008864b090600f4010801b006604f40b0817f006d006e93b9100801f000c0b3848325064402004c003014600740048641001e063c031400f80060074004864102ce1994358836500c5002600180090146008c0b386950112066477e83c10fb61ac424e800f053e006c0138365015e064200dc18f2505003e2418485206e01cc11b81888013000c000802303c2028c0b380f300221a5433485a905a6120c24283c12506003c039849d046e00249904007803a001c27b802500360142012c007003a00bc0018497004a42f402e82e7050e19a4003801d0d2a163424184850116143c01d8fcb00ae011c02481e506464e042d087e0804b001c00e84f7004900ce00180f50d2a00441ee82ad039e00c60dc809a804b000c00d8007003a023402881010116)) (q (ReplayFast.packedGroup 2 0x40428003002a06dc004800d017a02ec7db826f0c7a021c10f8181046a008c016838103650036001800d036e0f6407680f50396003c0b18424801f000c07a902f25c6008c1679136801b005495b4009a17a000c07a8009036e1a5c0c0823101f63c940b181051f6e09bc10f895c80130214000c16b0006) (q (ReplayFast.packedGroup 1 0x14340018001256e02b404f40038006001c00e801903f60024062812f003e16540fa800a8013000c00e8019000e07ec2748175013a05b2000c001036a) (ReplayFast.packedGroup 0 0x28001019a000428680130002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31111 : (runProg 6 (evenMask 217) (s31111,get4 s31111 0) p31111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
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
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h32 h46 h64 h78 h79 h86 h87 h90 h96 h106 h111 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u26 := (R u90 Z1288 90)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31111 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u87 87),(R Z5264 u87 87),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1969,Z5974,Z1969,Z1969⟩,⟨(R u117 Z2843 117),(R Z7369 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4332 u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u57 Z1251 57),Z5498,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2125 121),Z6306,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R (R Z3100 u116 116) u122 122) 124),(R Z7658 u116 116),(R u124 (R (R Z3100 u116 116) u122 122) 124),(R u124 (R (R Z3100 u116 116) u122 122) 124)⟩⟩,⟨⟨(R u65 Z430 65),Z4512,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1476,(R Z5664 u106 106),Z1476,Z1476⟩,⟨(R u111 Z2432 111),(R Z6562 u116 116),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3385⟩,⟨⟨(R u78 Z690 78),Z4669,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R Z1762 u106 106),(R Z5768 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2673,Z6976,Z2673,Z2673⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3877,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),(R Z5292 u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u111 Z2011 111),Z6050,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R Z2908 u116 116),Z7455,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z225,Z4376,Z225,Z225⟩,⟨(R u90 Z1325 90),(R Z5532 u106 106),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R Z2215 u47 47),Z6374,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3206 u122 122),(R Z7696 u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4564 u106 106),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u32 Z1554 32),Z5682,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u46 Z2467 46),(R Z6650 u64 64),(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3443⟩,⟨⟨(R u79 Z739 79),Z4693,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1817,Z5797,Z1817,Z1817⟩,⟨(R u53 Z2734 53),Z7070,(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4193 u87 87),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u22 Z1095 22),Z5430,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2045,Z6126,Z2045,Z2045⟩,⟨(R u121 Z2937 121),(R Z7530 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z334,Z4406,Z334,Z334⟩,⟨Z1358,Z5551,Z1358,Z1358⟩,⟨Z2246,Z6450,Z2246,Z2246⟩,⟨(R u124 Z3295 124),Z7771,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4588 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1611 32),(R Z5709 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6787,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3503⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4730,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u68 Z1859 68),Z5827,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2752 117),(R Z7157 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4229 u87 87),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u32 (R u22 Z1184 22) 32),(R Z5472 u106 106),(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,⟨Z2070,Z6210,Z2070,Z2070⟩,⟨(R u57 Z3015 57),(R Z7617 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4483,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u32 Z1399 32),Z5571,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2321 u47 47),Z6493,(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3339⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4641,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u65 Z1698 65),Z5741,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6862 u64 64),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3579⟩,⟨⟨(R u90 Z905 90),(R (R Z5225 u87 87) u106 106),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u117 Z1911 117),Z5853,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2785 117),Z7248,(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3833,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R (R Z5271 u87 87) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1974 u110 110),Z5989,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2880 u64 64),Z7425,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z174 68),Z4344,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5505,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u46 Z2141 46),Z6318,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7666 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),Z4529,(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1498,(R Z5668 u106 106),Z1498,Z1498⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6570,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,Z3413⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4676,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1770,(R Z5773 u106 106),Z1770,Z1770⟩,⟨Z2689,Z6994,Z2689,Z2689⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 (R u22 Z1030 22) 53),(R Z5297 u87 87),(R u53 (R u22 Z1030 22) 53),(R u53 (R u22 Z1030 22) 53)⟩,⟨(R u111 Z2021 111),Z6070,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2914 57),(R Z7472 u116 116),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4381 u106 106),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R (R u90 Z1336 90) u122 122),Z5536,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u111 Z2221 111),(R Z6398 u64 64),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7706,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4568 u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 Z1560 32),Z5687,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 Z2485 111),(R Z6682 u116 116),(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3470⟩,⟨⟨(R u111 (R u79 Z744 79) 111),Z4703,(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨(R u4 Z1827 4),Z5802,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),Z7108,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4198 u87 87),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u22 Z1100 22),Z5447,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2052,Z6146,Z2052,Z2052⟩,⟨(R u121 Z2943 121),(R Z7576 u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z341 4),Z4415,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1373,Z5555,Z1373,Z1373⟩,⟨(R Z2266 u60 60),Z6458,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u124 Z3307 124),(R Z7790 u64 64),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4614,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1618 32),(R Z5715 u106 106),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6818,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3530⟩,⟨⟨(R u78 Z799 78),(R Z5210 u87 87),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u53 Z1874 53),Z5834,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2756 53),Z7197,(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4238 u87 87),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u32 Z1191 32),Z5481,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2076,Z6238,Z2076,Z2076⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7641 u116 116),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u68 Z379 68),Z4489,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u124 Z1429 124),Z5579,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u46 Z2349 46),Z6510,(R u46 Z2349 46),(R u46 Z2349 46)⟩,Z3353⟩,⟨⟨(R u79 Z637 79),Z4645,(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1724,Z5752,Z1724,Z1724⟩,⟨Z2623,Z6905,Z2623,Z2623⟩,Z3585⟩,⟨⟨Z924,(R Z5231 u87 87),Z924,Z924⟩,⟨(R u46 Z1926 46),Z5859,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u53 Z2808 53),(R Z7277 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z986 4),(R Z5280 u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1981,Z6006,Z1981,Z1981⟩,⟨Z2894,(R Z7433 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u1 Z182 1),Z4354,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u121 Z1276 121),Z5523,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2151,(R Z6342 u116 116),Z2151,Z2151⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7673,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u90 (R u78 Z478 78) 90),Z4540,(R u90 (R u78 Z478 78) 90),(R u90 (R u78 Z478 78) 90)⟩,⟨(R u32 Z1504 32),Z5673,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6602,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3420⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4685,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1787,(R Z5781 u106 106),Z1787,Z1787⟩,⟨(R u53 Z2721 53),(R Z7015 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3641⟩⟩,⟨⟨⟨Z35,Z3885,Z35,Z35⟩,⟨(R u117 Z1067 117),(R Z5308 u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2032,(R Z6094 u116 116),Z2032,Z2032⟩,⟨(R u57 Z2920 57),(R Z7478 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z281,Z4388,Z281,Z281⟩,⟨(R (R u90 Z1340 90) u122 122),(R Z5542 u106 106),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R u111 Z2228 111),Z6410,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R Z3237 u47 47),Z7736,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4574 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1568,Z5692,Z1568,Z1568⟩,⟨(R u111 Z2489 111),Z6725,(R u111 Z2489 111),(R u111 Z2489 111)⟩,Z3475⟩,⟨⟨(R u79 Z748 79),Z4707,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u4 Z1834 4),Z5812,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),Z7113,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4214 u87 87) u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1135,Z5453,Z1135,Z1135⟩,⟨Z2058,Z6182,Z2058,Z2058⟩,⟨(R u57 Z2952 57),Z7588,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4472,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1387,Z5561,Z1387,Z1387⟩,⟨(R u124 Z2276 124),Z6470,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3319,(R Z7802 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z599,Z4625,Z599,Z599⟩,⟨(R (R u32 Z1629 32) u64 64),Z5725,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2576,Z6823,Z2576,Z2576⟩,Z3536⟩,⟨⟨(R u65 Z840 65),(R Z5214 u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1883 53),Z5841,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 (R u22 Z2760 22) 53),Z7228,(R u53 (R u22 Z2760 22) 53),(R u53 (R u22 Z2760 22) 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4248 u87 87),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R (R Z1230 u86 86) u87 87) u96 96),Z5488,(R (R (R Z1230 u86 86) u87 87) u96 96),(R (R (R Z1230 u86 86) u87 87) u96 96)⟩,⟨Z2081,Z6258,Z2081,Z2081⟩,⟨(R u121 Z3039 121),Z7645,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4496,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,Z5586,Z1447,Z1447⟩,⟨(R u46 Z2354 46),Z6537,(R u46 Z2354 46),(R u46 Z2354 46)⟩,Z3372⟩,⟨⟨(R u79 Z641 79),Z4653,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1735,(R Z5759 u106 106),Z1735,Z1735⟩,⟨Z2659,Z6934,Z2659,Z2659⟩,Z3593⟩,⟨⟨Z940,(R Z5249 u87 87),Z940,Z940⟩,⟨(R u46 Z1935 46),Z5868,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u53 Z2818 53),Z7333,(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),(R Z5286 u87 87),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1998 u47 47),Z6030,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2901,Z7447,Z2901,Z2901⟩⟩,⟨⟨(R u65 Z206 65),Z4364,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u90 Z1315 90),Z5527,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2198,Z6358,Z2198,Z2198⟩,⟨Z3158,Z7688,Z3158,Z3158⟩⟩,⟨⟨Z517,Z4552,Z517,Z517⟩,⟨(R u90 Z1533 90),Z5678,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z6626 u64 64),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3427⟩,⟨⟨(R u111 (R u79 Z735 79) 111),Z4689,(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1813,(R Z5788 u106 106),Z1813,Z1813⟩,⟨(R u53 Z2726 53),(R (R Z7036 u64 64) u116 116),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3954,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u22 Z1087 22),(R Z5421 u106 106),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2038,Z6106,Z2038,Z2038⟩,⟨(R u57 Z2928 57),Z7502,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z307 u15 15),Z4398,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1346,(R Z5546 u106 106),Z1346,Z1346⟩,⟨Z2235,Z6426,Z2235,Z2235⟩,⟨(R u111 Z3257 111),Z7754,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4583 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u79 Z1598 79),Z5700,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2499,Z6736,Z2499,Z2499⟩,Z3495⟩,⟨⟨(R u79 Z752 79),Z4716,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u68 Z1848 68),Z5819,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),(R Z7136 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4222 u87 87),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1151,(R Z5466 u106 106),Z1151,Z1151⟩,⟨Z2064,Z6193,Z2064,Z2064⟩,⟨(R u57 Z3011 57),Z7597,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4477,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1391,Z5566,Z1391,Z1391⟩,⟨(R Z2290 u106 106),(R Z6489 u64 64),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3331,(R Z7821 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4630,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1680,Z5734,Z1680,Z1680⟩,⟨Z2582,Z6833,Z2582,Z2582⟩,Z3543⟩,⟨⟨Z864,(R Z5220 u87 87),Z864,Z864⟩,⟨(R u117 Z1900 117),Z5846,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2780 117),(R Z7236 u116 116),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4316,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5493,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u57 Z2089 57),(R Z6286 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 Z3085 124),(R Z7651 u64 64),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u65 Z422 65),Z4506,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1470,Z5656,Z1470,Z1470⟩,⟨(R u46 Z2362 46),Z6545,(R u46 Z2362 46),(R u46 Z2362 46)⟩,Z3378⟩,⟨⟨(R u78 Z683 78),Z4665,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1744,(R Z5763 u106 106),Z1744,Z1744⟩,⟨(R Z2663 u116 116),(R Z6958 u64 64),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3613⟩,⟨⟨(R Z964 u87 87),(R Z5260 u87 87),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1947,Z5958,Z1947,Z1947⟩,⟨(R u53 Z2822 53),(R Z7341 u116 116),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,(R Z5266 u87 87),Z970,Z970⟩,⟨(R Z1971 u110 110),Z5978,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2844 117),(R Z7382 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z171 68),Z4338,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u57 Z1253 57),Z5501,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2126 121),Z6309,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R Z3101 u122 122) 124),(R Z7659 u64 64),(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4516 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1495,(R Z5665 u106 106),Z1495,Z1495⟩,⟨(R u111 (R u79 Z2434 79) 111),(R Z6565 u64 64),(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,Z3386⟩,⟨⟨(R u78 Z692 78),Z4670,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1763 u106 106),(R Z5769 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2678,(R Z6981 u64 64),Z2678,Z2678⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3878,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R Z5293 u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u111 Z2012 111),Z6054,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨Z2909,(R Z7460 u64 64),Z2909,Z2909⟩⟩,⟨⟨Z228,Z4377,Z228,Z228⟩,⟨(R u90 Z1326 90),Z5533,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u111 Z2216 111),Z6378,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R (R Z3207 u110 110) u122 122),Z7699,(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨(R u79 Z538 79),(R Z4565 u106 106),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u32 Z1555 32),Z5683,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 Z2469 46),Z6654,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3445⟩,⟨⟨(R u111 (R u79 Z740 79) 111),Z4696,(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1818,Z5798,Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z7071,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3684⟩⟩,⟨⟨⟨Z88,(R Z4194 u87 87),Z88,Z88⟩,⟨(R u22 Z1097 22),(R Z5444 u106 106),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z2046,Z6129,Z2046,Z2046⟩,⟨(R u121 Z2938 121),Z7567,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z335 4),Z4408,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1363,Z5552,Z1363,Z1363⟩,⟨Z2247,Z6453,Z2247,Z2247⟩,⟨(R u124 Z3296 124),(R Z7775 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u68 Z581 68),Z4592,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1612 32),(R Z5710 u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6797,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3505⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z4731,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u68 Z1862 68),Z5828,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,Z7190,Z2753,Z2753⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4230 u87 87),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u22 Z1185 22),Z5474,(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2071,Z6214,Z2071,Z2071⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7622 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u68 Z373 68),Z4484,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u32 Z1400 32),Z5575,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u111 Z2332 111),Z6494,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3341⟩,⟨⟨(R u78 Z631 78),Z4642,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u65 Z1700 65),Z5743,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z6873 u64 64),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3581⟩,⟨⟨(R Z913 u86 86),(R Z5226 u87 87),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u117 Z1914 117),Z5855,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2787 117),Z7252,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3835,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),(R (R Z5273 u87 87) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1975 u110 110),Z5994,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2881 u64 64),Z7428,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z176 1),Z4346,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5508,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u46 Z2147 46),Z6322,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7667,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4532,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1499,(R Z5670 u106 106),Z1499,Z1499⟩,⟨(R u111 Z2438 111),Z6578,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3415⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4677,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1773,(R Z5777 u106 106),Z1773,Z1773⟩,⟨(R Z2690 u60 60),Z6996,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 (R u22 Z1032 22) 53),(R Z5301 u87 87),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,⟨Z2026,Z6074,Z2026,Z2026⟩,⟨(R u57 Z2916 57),(R Z7473 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4382 u106 106),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R (R u90 Z1337 90) u122 122),Z5537,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u111 Z2222 111),Z6402,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R Z3233 u64 64),Z7718,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4569 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1562 32),Z5688,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u111 Z2486 111),(R Z6686 u64 64),(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3471⟩,⟨⟨(R u79 Z745 79),Z4704,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1828 4),Z5805,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),Z7109,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4200 u87 87),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u22 Z1101 22),Z5448,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2053,Z6150,Z2053,Z2053⟩,⟨(R u121 Z2944 121),(R Z7577 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4416,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1375,Z5557,Z1375,Z1375⟩,⟨(R Z2267 u60 60),Z6462,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R Z3314 u96 96),(R (R Z7796 u64 64) u116 116),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u68 Z589 68),Z4615,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1620 32),(R Z5716 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6819,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3531⟩,⟨⟨Z811,(R Z5211 u87 87),Z811,Z811⟩,⟨(R u53 Z1877 53),Z5837,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 (R u22 Z2757 22) 53),(R Z7200 u116 116),(R u53 (R u22 Z2757 22) 53),(R u53 (R u22 Z2757 22) 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4240 u87 87),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u32 (R u22 Z1196 22) 32),Z5484,(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,⟨Z2077,Z6246,Z2077,Z2077⟩,⟨(R u121 Z3036 121),(R Z7642 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z387,Z4490,Z387,Z387⟩,⟨(R u124 Z1430 124),Z5580,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u46 Z2350 46),(R Z6526 u116 116),(R u46 Z2350 46),(R u46 Z2350 46)⟩,Z3355⟩,⟨⟨(R u79 Z638 79),Z4647,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1726,(R Z5753 u106 106),Z1726,Z1726⟩,⟨Z2634,Z6910,Z2634,Z2634⟩,Z3586⟩,⟨⟨Z928,(R Z5233 u87 87),Z928,Z928⟩,⟨Z1928,Z5862,Z1928,Z1928⟩,⟨(R u53 Z2809 53),(R Z7282 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z987 4),(R Z5281 u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1984,Z6010,Z1984,Z1984⟩,⟨Z2895,Z7438,Z2895,Z2895⟩⟩,⟨⟨(R u1 Z186 1),Z4356,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1277 121),Z5524,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2154 46),(R Z6346 u64 64),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7677 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z493,Z4545,Z493,Z493⟩,⟨(R u22 Z1509 22),Z5674,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u111 Z2444 111),Z6606,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3422⟩,⟨⟨(R u79 Z732 79),Z4686,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1788,(R Z5782 u106 106),Z1788,Z1788⟩,⟨(R u53 Z2722 53),(R Z7021 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3886,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5309 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2033,(R Z6098 u64 64),Z2033,Z2033⟩,⟨(R u57 Z2921 57),(R (R Z7488 u64 64) u116 116),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z291,Z4392,Z291,Z291⟩,⟨Z1341,(R Z5543 u106 106),Z1341,Z1341⟩,⟨Z2230,Z6414,Z2230,Z2230⟩,⟨(R u111 Z3243 111),(R Z7740 u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4576 u106 106),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1571,Z5694,Z1571,Z1571⟩,⟨(R u111 Z2490 111),(R Z6730 u64 64),(R u111 Z2490 111),(R u111 Z2490 111)⟩,Z3488⟩,⟨⟨(R u111 (R u79 Z749 79) 111),Z4708,(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨(R u4 Z1836 4),Z5816,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),(R Z7116 u116 116),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4216 u87 87) u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1137,Z5460,Z1137,Z1137⟩,⟨Z2059,Z6185,Z2059,Z2059⟩,⟨(R u57 Z2954 57),Z7590,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4473 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1388,Z5562,Z1388,Z1388⟩,⟨(R u124 Z2278 124),Z6471,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3321,(R Z7806 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4626,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5728,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2577,(R Z6828 u64 64),Z2577,Z2577⟩,Z3538⟩,⟨⟨(R u65 Z843 65),(R Z5215 u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1885 53),Z5842,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2761 53),Z7229,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4250 u87 87),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1231 u86 86) u87 87),Z5489,(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2082,Z6262,Z2082,Z2082⟩,⟨(R u121 Z3040 121),Z7646,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4497,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1450,(R Z5653 u106 106),Z1450,Z1450⟩,⟨(R u46 Z2356 46),Z6538,(R u46 Z2356 46),(R u46 Z2356 46)⟩,Z3373⟩,⟨⟨(R u78 Z679 78),Z4654,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1736,(R Z5760 u106 106),Z1736,Z1736⟩,⟨(R Z2660 u116 116),Z6940,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3594⟩,⟨⟨Z941,(R Z5250 u87 87),Z941,Z941⟩,⟨Z1937,Z5871,Z1937,Z1937⟩,⟨(R u53 Z2819 53),Z7334,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),(R Z5288 u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2003 u47 47),Z6034,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2905,Z7448,Z2905,Z2905⟩⟩,⟨⟨(R u65 Z207 65),Z4366,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u90 Z1316 90),Z5528,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2210 u47 47),Z6361,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3180 u64 64),Z7690,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4556 u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u78 Z1536 78),Z5679,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u111 Z2448 111),Z6630,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3428⟩,⟨⟨(R u79 Z736 79),Z4690,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1814,Z5789,Z1814,Z1814⟩,⟨(R u53 Z2728 53),Z7038,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3958,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u22 Z1088 22),Z5423,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2039,Z6110,Z2039,Z2039⟩,⟨(R u57 Z2929 57),Z7503,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u79 Z316 79),Z4400,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1347,(R Z5547 u106 106),Z1347,Z1347⟩,⟨Z2239,Z6430,Z2239,Z2239⟩,⟨Z3259,(R Z7758 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R u4 Z566 4),(R Z4584 u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1601 u87 87) u96 96),Z5703,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R Z2506 u110 110),Z6781,(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3498⟩,⟨⟨Z758,Z4718,Z758,Z758⟩,⟨(R u68 Z1851 68),Z5821,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),Z7137,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4224 u87 87),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1153,(R Z5467 u106 106),Z1153,Z1153⟩,⟨Z2065,Z6194,Z2065,Z2065⟩,⟨(R u57 Z3012 57),(R Z7604 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4479,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1392,Z5567,Z1392,Z1392⟩,⟨Z2295,(R Z6490 u64 64),Z2295,Z2295⟩,⟨Z3333,(R Z7822 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4632,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u65 Z1689 65),Z5736,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2583,Z6839,Z2583,Z2583⟩,Z3574⟩,⟨⟨(R u22 Z871 22),(R Z5221 u87 87),(R u22 Z871 22),(R u22 Z871 22)⟩,⟨(R u117 Z1903 117),Z5848,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2781 117),(R Z7237 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4324,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1235,Z5494,Z1235,Z1235⟩,⟨(R u57 Z2095 57),Z6294,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u124 Z3088 124),Z7652,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4507,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1471,Z5661,Z1471,Z1471⟩,⟨(R u46 Z2365 46),Z6549,(R u46 Z2365 46),(R u46 Z2365 46)⟩,Z3380⟩,⟨⟨(R u78 Z684 78),Z4666,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1750,(R Z5764 u106 106),Z1750,Z1750⟩,⟨Z2665,Z6961,Z2665,Z2665⟩,Z3614⟩,⟨⟨(R Z966 u87 87),(R Z5261 u87 87),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1954,Z5962,Z1954,Z1954⟩,⟨(R u117 Z2833 117),(R Z7342 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3830,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),(R (R Z5269 u87 87) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1972 u110 110),Z5982,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z2859,Z7399,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z172 68),Z4340,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1254 57),Z5502,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2128 121),Z6310,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R (R Z3102 u116 116) u122 122) 124),Z7661,(R u124 (R (R Z3102 u116 116) u122 122) 124),(R u124 (R (R Z3102 u116 116) u122 122) 124)⟩⟩,⟨⟨Z436,Z4524,Z436,Z436⟩,⟨Z1496,(R Z5666 u106 106),Z1496,Z1496⟩,⟨(R u111 Z2435 111),(R Z6566 u64 64),(R u111 Z2435 111),(R u111 Z2435 111)⟩,Z3390⟩,⟨⟨(R u78 Z695 78),Z4672,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1764 u106 106),(R Z5770 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2679,(R Z6991 u64 64),Z2679,Z2679⟩,Z3627⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3879,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5294 u87 87),Z1023,Z1023⟩,⟨(R u111 Z2014 111),Z6058,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z2910 u116 116),Z7462,(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u22 Z238 22),Z4379,(R u22 Z238 22),(R u22 Z238 22)⟩,⟨(R u90 Z1328 90),Z5534,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2219,Z6382,Z2219,Z2219⟩,⟨(R (R Z3209 u110 110) u122 122),(R Z7703 u116 116),(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨Z543,(R Z4566 u106 106),Z543,Z543⟩,⟨(R u32 Z1557 32),Z5685,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2472,(R Z6666 u116 116),Z2472,Z2472⟩,Z3446⟩,⟨⟨(R u111 (R u79 Z741 79) 111),Z4701,(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨(R u4 Z1822 4),Z5800,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),Z7076,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3686⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4195 u87 87),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u22 Z1098 22),Z5445,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2047,Z6134,Z2047,Z2047⟩,⟨(R u121 Z2939 121),Z7568,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4413,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1367,Z5553,Z1367,Z1367⟩,⟨Z2253,Z6454,Z2253,Z2253⟩,⟨(R u124 Z3301 124),(R Z7781 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u68 Z583 68),Z4596,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1614 32),(R Z5712 u106 106),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6805 u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3527⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z4732,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R Z1865 u116 116),Z5830,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2754 53),Z7191,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4234 u87 87),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u22 Z1186 22),Z5476,(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2072,(R Z6230 u64 64),Z2072,Z2072⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7633,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u68 Z377 68),Z4487,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R (R Z1418 u26 26) u60 60),Z5576,(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R u111 Z2334 111),Z6502,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3351⟩,⟨⟨(R u78 Z633 78),Z4643,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1706,Z5745,Z1706,Z1706⟩,⟨(R Z2611 u122 122),(R Z6900 u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3582⟩,⟨⟨Z917,(R Z5227 u87 87),Z917,Z917⟩,⟨(R u117 Z1917 117),Z5856,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,(R Z7256 u64 64),Z2806,Z2806⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R (R Z5275 u87 87) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1976 u110 110),Z5998,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z2883 u64 64),Z7429,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z4350,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5521,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u46 Z2148 46),Z6326,(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7668,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),Z4536,(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨Z1500,(R Z5671 u106 106),Z1500,Z1500⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6582,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3417⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4678,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1779,(R Z5778 u106 106),Z1779,Z1779⟩,⟨(R Z2691 u60 60),(R Z7000 u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 (R u22 Z1033 22) 53),(R Z5302 u87 87),(R u53 (R u22 Z1033 22) 53),(R u53 (R u22 Z1033 22) 53)⟩,⟨Z2030,Z6078,Z2030,Z2030⟩,⟨(R u57 Z2917 57),Z7474,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4383 u106 106),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5538,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2224,Z6406,Z2224,Z2224⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7722 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4572 u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1564,Z5689,Z1564,Z1564⟩,⟨(R u111 Z2487 111),(R (R Z6710 u64 64) u116 116),(R u111 Z2487 111),(R u111 Z2487 111)⟩,Z3472⟩,⟨⟨(R u111 (R u79 Z746 79) 111),Z4705,(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨(R u4 Z1831 4),Z5807,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),Z7110,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4206 u87 87),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u22 Z1102 22),Z5450,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2055,(R Z6162 u116 116),Z2055,Z2055⟩,⟨(R (R u121 Z2945 121) u122 122),Z7578,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u4 Z346 4),Z4418,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1377,Z5559,Z1377,Z1377⟩,⟨(R Z2268 u60 60),Z6466,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3317,Z7797,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z590 68),Z4616,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1623 32),Z5721,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2560,Z6820,Z2560,Z2560⟩,Z3533⟩,⟨⟨(R u1 Z814 1),(R (R Z5212 u87 87) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1879 53),Z5838,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),Z7217,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4245 u87 87),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u32 (R u22 Z1197 22) 32),Z5486,(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,⟨Z2078,Z6250,Z2078,Z2078⟩,⟨(R u121 Z3037 121),Z7643,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4491,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u124 (R u90 Z1435 90) 124),Z5582,(R u124 (R u90 Z1435 90) 124),(R u124 (R u90 Z1435 90) 124)⟩,⟨(R u46 Z2351 46),Z6533,(R u46 Z2351 46),(R u46 Z2351 46)⟩,Z3357⟩,⟨⟨(R u79 Z639 79),Z4648,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1729,(R Z5754 u106 106),Z1729,Z1729⟩,⟨Z2635,(R Z6916 u64 64),Z2635,Z2635⟩,Z3589⟩,⟨⟨Z935,(R Z5234 u87 87),Z935,Z935⟩,⟨Z1931,Z5864,Z1931,Z1931⟩,⟨(R u53 Z2810 53),Z7297,(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3866,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z989 4),(R Z5283 u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1987,(R Z6022 u116 116),Z1987,Z1987⟩,⟨Z2899,Z7439,Z2899,Z2899⟩⟩,⟨⟨(R u1 Z188 1),Z4361,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨(R u121 Z1279 121),Z5525,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2160,Z6350,Z2160,Z2160⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7681 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z514 u15 15),Z4546,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u32 (R u22 Z1515 22) 32),Z5675,(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6610,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3424⟩,⟨⟨(R u79 Z733 79),Z4687,(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1789,(R Z5784 u106 106),Z1789,Z1789⟩,⟨(R u53 Z2723 53),(R Z7026 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3914,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R (R Z1070 u86 86) u87 87),(R Z5312 u87 87),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2035,(R Z6100 u64 64),Z2035,Z2035⟩,⟨(R u57 Z2922 57),Z7492,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R Z302 u15 15),Z4396,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1343,(R Z5544 u106 106),Z1343,Z1343⟩,⟨(R u111 Z2233 111),Z6418,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u111 Z3245 111),(R Z7747 u64 64),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4581 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u79 Z1591 79),Z5696,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2497,Z6733,Z2497,Z2497⟩,Z3489⟩,⟨⟨(R u111 (R u79 Z750 79) 111),Z4713,(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨(R u4 Z1837 4),Z5817,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),(R Z7117 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3713⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4220 u87 87),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1141,Z5462,Z1141,Z1141⟩,⟨Z2060,Z6186,Z2060,Z2060⟩,⟨Z2999,Z7592,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z353 4),(R Z4475 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1389,Z5564,Z1389,Z1389⟩,⟨(R u124 Z2285 124),Z6474,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3323,(R Z7807 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4628,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1659,Z5730,Z1659,Z1659⟩,⟨Z2580,Z6829,Z2580,Z2580⟩,Z3539⟩,⟨⟨(R u65 Z849 65),(R Z5216 u87 87),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1887 53),Z5843,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 (R u22 Z2762 22) 53),Z7231,(R u53 (R u22 Z2762 22) 53),(R u53 (R u22 Z2762 22) 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4252 u87 87),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R (R (R Z1232 u86 86) u87 87) u96 96),Z5490,(R (R (R Z1232 u86 86) u87 87) u96 96),(R (R (R Z1232 u86 86) u87 87) u96 96)⟩,⟨Z2083,Z6266,Z2083,Z2083⟩,⟨(R u121 Z3041 121),Z7647,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4500,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1464,Z5654,Z1464,Z1464⟩,⟨(R u46 Z2359 46),Z6541,(R u46 Z2359 46),(R u46 Z2359 46)⟩,Z3375⟩,⟨⟨(R u78 Z680 78),Z4656,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1738,(R Z5761 u106 106),Z1738,Z1738⟩,⟨(R Z2661 u116 116),(R Z6945 u64 64),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3595⟩,⟨⟨Z942,(R Z5256 u87 87),Z942,Z942⟩,⟨(R u46 Z1939 46),Z5914,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u53 Z2820 53),Z7337,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R Z5290 u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u111 Z2008 111),Z6042,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R Z2906 u116 116),(R Z7451 u116 116),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨(R u65 Z208 65),Z4368,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u90 Z1317 90),Z5530,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2212 u47 47),Z6362,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3199,Z7692,Z3199,Z3199⟩⟩,⟨⟨(R Z519 u15 15),(R Z4557 u106 106),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u90 (R u78 Z1545 78) 90),Z5680,(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,⟨Z2454,Z6634,Z2454,Z2454⟩,Z3430⟩,⟨⟨(R u79 Z737 79),Z4691,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1815,Z5792,Z1815,Z1815⟩,⟨(R u53 Z2729 53),Z7042,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3966,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u22 Z1090 22),Z5425,(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2040,Z6114,Z2040,Z2040⟩,⟨(R u121 Z2935 121),(R Z7511 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u79 Z322 79),Z4402,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1349,(R Z5549 u106 106),Z1349,Z1349⟩,⟨Z2242,(R Z6442 u116 116),Z2242,Z2242⟩,⟨(R u124 Z3291 124),(R Z7762 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4585 u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1608 32),Z5704,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6782,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3500⟩,⟨⟨(R u32 Z777 32),Z4720,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u68 Z1853 68),Z5822,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),Z7140,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4226 u87 87),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1154,(R Z5469 u106 106),Z1154,Z1154⟩,⟨Z2066,Z6202,Z2066,Z2066⟩,⟨(R u57 Z3013 57),Z7605,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4480,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1393,Z5568,Z1393,Z1393⟩,⟨(R u46 Z2302 46),(R Z6491 u64 64),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3335,(R Z7826 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4633,(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u65 Z1692 65),Z5737,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,(R Z6847 u64 64),Z2585,Z2585⟩,Z3575⟩,⟨⟨(R Z888 u26 26),(R Z5223 u87 87),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u117 Z1905 117),Z5849,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2782 117),Z7238,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4328,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u57 Z1248 57),Z5495,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2121 121),Z6298,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 Z3097 124),Z7654,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4508,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1472,Z5662,Z1472,Z1472⟩,⟨(R u111 Z2429 111),Z6550,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3382⟩,⟨⟨(R u78 Z686 78),Z4667,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1760 u106 106),(R Z5766 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2667,(R Z6970 u64 64),Z2667,Z2667⟩,Z3615⟩,⟨⟨Z967,(R Z5262 u87 87),Z967,Z967⟩,⟨Z1963,Z5966,Z1963,Z1963⟩,⟨(R u117 Z2834 117),Z7343,(R u117 Z2834 117),(R u117 Z2834 117)⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3832,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R (R Z5270 u87 87) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1973,Z5986,Z1973,Z1973⟩,⟨Z2878,Z7424,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z173 68),Z4342,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5504,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2131 u106 106),Z6314,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u124 (R (R Z3104 u116 116) u122 122) 124),Z7662,(R u124 (R (R Z3104 u116 116) u122 122) 124),(R u124 (R (R Z3104 u116 116) u122 122) 124)⟩⟩,⟨⟨Z440,Z4528,Z440,Z440⟩,⟨Z1497,(R Z5667 u106 106),Z1497,Z1497⟩,⟨(R u111 (R u79 Z2436 79) 111),(R Z6568 u64 64),(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,Z3412⟩,⟨⟨(R u78 Z699 78),Z4674,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1765,(R Z5772 u106 106),Z1765,Z1765⟩,⟨(R Z2688 u60 60),Z6992,(R Z2688 u60 60),(R Z2688 u60 60)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u53 (R u22 Z1027 22) 53),(R Z5296 u87 87),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,⟨(R u111 Z2020 111),Z6061,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R Z2911 u116 116),(R Z7466 u116 116),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R Z250 u14 14),Z4380,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u90 Z1331 90),Z5535,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u111 Z2220 111),(R Z6394 u116 116),(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3211,(R Z7704 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z546,(R Z4567 u106 106),Z546,Z546⟩,⟨(R u32 Z1558 32),Z5686,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z6670 u64 64),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3469⟩,⟨⟨(R u79 Z742 79),Z4702,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1825 4),Z5801,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),(R Z7080 u116 116),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4196 u87 87),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u22 Z1099 22),Z5446,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2050,Z6138,Z2050,Z2050⟩,⟨(R u121 Z2942 121),Z7572,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4414,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1369,Z5554,Z1369,Z1369⟩,⟨Z2264,Z6456,Z2264,Z2264⟩,⟨(R u124 Z3302 124),(R Z7786 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4613,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1617 32),(R Z5713 u106 106),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6808,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3528⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R Z5208 u87 87),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1871,Z5833,Z1871,Z1871⟩,⟨(R u53 Z2755 53),Z7192,(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3730⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4236 u87 87),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u32 Z1190 32),Z5479,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2073,Z6234,Z2073,Z2073⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7637,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u68 Z378 68),Z4488,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u124 (R u90 Z1424 90) 124),Z5577,(R u124 (R u90 Z1424 90) 124),(R u124 (R u90 Z1424 90) 124)⟩,⟨(R Z2346 u110 110),Z6506,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3352⟩,⟨⟨(R u78 Z635 78),Z4644,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1712,Z5748,Z1712,Z1712⟩,⟨Z2613,Z6904,Z2613,Z2613⟩,Z3583⟩,⟨⟨Z922,(R Z5228 u87 87),Z922,Z922⟩,⟨Z1924,Z5858,Z1924,Z1924⟩,⟨(R u53 Z2807 53),(R Z7264 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3841,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),(R (R Z5276 u87 87) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1977,Z6002,Z1977,Z1977⟩,⟨Z2893,(R Z7432 u116 116),Z2893,Z2893⟩⟩,⟨⟨(R u1 Z181 1),Z4352,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1274 121),(R Z5522 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 Z2149 46),Z6330,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7672 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u90 (R u78 Z472 78) 90),Z4538,(R u90 (R u78 Z472 78) 90),(R u90 (R u78 Z472 78) 90)⟩,⟨(R u32 (R u22 Z1502 22) 32),Z5672,(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨(R u111 (R u79 Z2442 79) 111),(R Z6598 u64 64),(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,Z3418⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z4680,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1782,(R Z5779 u106 106),Z1782,Z1782⟩,⟨(R Z2692 u60 60),(R Z7008 u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1038 53),(R Z5305 u87 87),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2031,Z6082,Z2031,Z2031⟩,⟨(R u57 Z2918 57),(R Z7477 u116 116),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4384 u106 106),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R (R u90 Z1339 90) u122 122),Z5540,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z2225,Z6409,Z2225,Z2225⟩,⟨(R (R Z3235 u47 47) u64 64),Z7735,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4573 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1566,Z5691,Z1566,Z1566⟩,⟨(R u111 Z2488 111),Z6716,(R u111 Z2488 111),(R u111 Z2488 111)⟩,Z3473⟩,⟨⟨(R u111 (R u79 Z747 79) 111),Z4706,(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨(R u4 Z1833 4),Z5809,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),Z7112,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4212 u87 87),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1134,Z5452,Z1134,Z1134⟩,⟨Z2056,Z6174,Z2056,Z2056⟩,⟨(R u57 Z2951 57),(R Z7586 u116 116),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4420,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1381,Z5560,Z1381,Z1381⟩,⟨(R u124 Z2274 124),Z6469,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3318,(R Z7801 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u68 Z592 68),Z4624,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5723,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2575,Z6821,Z2575,Z2575⟩,Z3534⟩,⟨⟨(R u1 Z825 1),(R Z5213 u87 87),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u53 Z1881 53),Z5839,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2759 53),Z7220,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4246 u87 87),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),Z5487,(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨Z2080,Z6253,Z2080,Z2080⟩,⟨(R u121 Z3038 121),Z7644,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4493,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u124 (R u90 Z1436 90) 124),Z5583,(R u124 (R u90 Z1436 90) 124),(R u124 (R u90 Z1436 90) 124)⟩,⟨(R u46 Z2353 46),Z6534,(R u46 Z2353 46),(R u46 Z2353 46)⟩,Z3359⟩,⟨⟨(R u79 Z640 79),Z4652,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1734,(R Z5757 u106 106),Z1734,Z1734⟩,⟨Z2639,(R Z6931 u64 64),Z2639,Z2639⟩,Z3591⟩,⟨⟨Z938,(R (R Z5248 u87 87) u106 106),Z938,Z938⟩,⟨(R u46 Z1933 46),Z5865,(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u53 Z2817 53),Z7327,(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z990 4),(R Z5285 u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1990,(R Z6026 u64 64),Z1990,Z1990⟩,⟨Z2900,(R Z7443 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z202 65),Z4362,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1280 121),Z5526,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,Z6354,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7687 u64 64) u116 116),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z515 u15 15),Z4548,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u90 (R u78 Z1532 78) 90),Z5676,(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,⟨(R u111 (R u79 Z2446 79) 111),(R Z6622 u116 116),(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3425⟩,⟨⟨(R u79 Z734 79),Z4688,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1808,(R Z5785 u106 106),Z1808,Z1808⟩,⟨(R u53 Z2725 53),(R Z7030 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3934 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u22 Z1084 22),Z5419,(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2036,Z6102,Z2036,Z2036⟩,⟨(R u57 Z2927 57),Z7494,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z303 u15 15),Z4397,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1344,(R Z5545 u106 106),Z1344,Z1344⟩,⟨(R u111 Z2234 111),Z6422,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u111 Z3247 111),(R Z7753 u64 64),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4582 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u79 Z1595 79),Z5698,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2498,Z6734,Z2498,Z2498⟩,Z3491⟩,⟨⟨(R u111 (R u79 Z751 79) 111),Z4714,(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨(R u4 Z1838 4),Z5818,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),Z7128,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4221 u87 87),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1146,(R Z5465 u106 106),Z1146,Z1146⟩,⟨Z2062,Z6192,Z2062,Z2062⟩,⟨(R u57 Z3010 57),(R Z7596 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4476 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1390,Z5565,Z1390,Z1390⟩,⟨(R u124 Z2287 124),(R Z6486 u116 116),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3325,(R (R Z7817 u64 64) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4629,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u1 Z1663 1),Z5732,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z6831,Z2581,Z2581⟩,Z3540⟩,⟨⟨(R u65 Z851 65),(R Z5217 u87 87),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u53 Z1891 53),Z5845,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 (R u22 Z2763 22) 53),Z7232,(R u53 (R u22 Z2763 22) 53),(R u53 (R u22 Z2763 22) 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4314,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5492,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨(R u57 Z2086 57),Z6274,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 Z3084 124),(R Z7650 u116 116),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u65 Z421 65),Z4505,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1469,Z5655,Z1469,Z1469⟩,⟨(R u46 Z2360 46),Z6542,(R u46 Z2360 46),(R u46 Z2360 46)⟩,Z3376⟩,⟨⟨(R u78 Z681 78),Z4660,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1739,(R Z5762 u106 106),Z1739,Z1739⟩,⟨(R Z2662 u116 116),Z6946,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3596⟩,⟨⟨Z958,(R Z5257 u87 87),Z958,Z958⟩,⟨(R u46 Z1942 46),Z5954,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2821 53),Z7338,(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3876,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),(R Z5291 u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2010,Z6046,Z2010,Z2010⟩,⟨(R Z2907 u116 116),(R Z7452 u64 64),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u65 Z212 65),Z4374,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u90 Z1319 90),Z5531,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2213,Z6370,Z2213,Z2213⟩,⟨(R (R Z3205 u110 110) u122 122),(R Z7695 u116 116),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R u79 Z520 79),(R Z4560 u106 106),(R u79 Z520 79),(R u79 Z520 79)⟩,⟨Z1553,Z5681,Z1553,Z1553⟩,⟨(R u46 Z2465 46),(R Z6646 u116 116),(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3441⟩,⟨⟨(R u111 (R u79 Z738 79) 111),Z4692,(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1816,Z5794,Z1816,Z1816⟩,⟨(R u53 Z2732 53),Z7056,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3970,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u22 Z1093 22),Z5429,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2044,Z6122,Z2044,Z2044⟩,⟨(R u121 Z2936 121),Z7522,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z330 u87 87),Z4405,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1355,(R Z5550 u106 106),Z1355,Z1355⟩,⟨Z2243,(R Z6446 u64 64),Z2243,Z2243⟩,⟨Z3292,(R (R Z7768 u64 64) u116 116),Z3292,Z3292⟩⟩,⟨⟨(R u68 Z577 68),(R Z4587 u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1609 32),Z5707,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6783,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3501⟩,⟨⟨(R u32 Z778 32),Z4729,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u68 Z1857 68),Z5826,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2751 117),(R Z7144 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4228 u87 87),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1182,(R Z5471 u106 106),Z1182,Z1182⟩,⟨Z2068,Z6206,Z2068,Z2068⟩,⟨(R u57 Z3014 57),(R Z7611 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4481,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1394,Z5570,Z1394,Z1394⟩,⟨(R u46 Z2304 46),(R Z6492 u64 64),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3337,(R (R Z7842 u64 64) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4636,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u65 Z1694 65),Z5739,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6855 u64 64),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3577⟩,⟨⟨(R u90 Z899 90),(R Z5224 u87 87),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 Z1907 117),Z5852,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2784 117),Z7243,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4330 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u57 Z1250 57),Z5497,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2123 121),Z6302,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R (R Z3099 u116 116) u122 122) 124),Z7655,(R u124 (R (R Z3099 u116 116) u122 122) 124),(R u124 (R (R Z3099 u116 116) u122 122) 124)⟩⟩,⟨⟨(R u65 Z428 65),Z4510,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1473,(R Z5663 u106 106),Z1473,Z1473⟩,⟨(R u111 (R u79 Z2431 79) 111),(R Z6561 u116 116),(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,Z3384⟩,⟨⟨(R u78 Z689 78),Z4668,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1761,(R Z5767 u106 106),Z1761,Z1761⟩,⟨Z2672,Z6972,Z2672,Z2672⟩,Z3617⟩,⟨⟨(R Z968 u87 87),(R Z5263 u87 87),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1966,Z5970,Z1966,Z1966⟩,⟨(R u117 Z2835 117),(R Z7361 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z3826⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31111 ok31111)
