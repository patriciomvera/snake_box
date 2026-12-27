import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s39045 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260687) (lf 7010501420816051503126) (lf 90117)) (node (lf 105014166282395) (lf 1080966174210916410) (lf 1153029269363392572) (lf 105014166282395)) (node (lf 34638576148527) (lf 1080966172666970166) (lf 34638576148527) (lf 34638576148527)) (node (lf 761945) (lf 1022424880303865918) (lf 761945) (lf 761945))) (node (node (lf 1646761) (lf 3522881) (lf 7010555466210603302938) (lf 1646761)) (node (lf 1035923583082487942) (lf 1135026961187028999) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 963880284776317062) (lf 9298185936127558189114) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1007727) (lf 6936768482219049484300) (lf 1007727) (lf 1007727))) (node (node (lf 5570256915) (lf 3391869) (lf 1153025968949411872) (lf 5570256915)) (node (lf 34637904994319) (lf 8855355976573503766558) (lf 34637904994319) (lf 34637904994319)) (node (lf 925773) (lf 8855473103149164445786) (lf 925773) (lf 925773)) (node (lf 132507057856689) (lf 8191075022739054264334) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 50031738707987) (lf 1080959577006932014) (lf 8560289140584953397286) (lf 50031738707987)) (node (lf 846777897163571348) (lf 8855401021365870575662) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1549287205854838808) (lf 1022420479841370138) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1040507) (lf 6936714443421567451156) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1204359) (lf 3244315) (lf 7305703369191469744150) (lf 1204359)) (node (lf 122608365592727) (lf 1035940071326973957) (lf 972881979291402302) (lf 122608365592727)) (node (lf 139650796044446) (lf 981902372551442486) (lf 139650796044446) (lf 139650796044446)) (node (lf 107598382910851810972958756) (lf 140752723689542) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 7453250302387237781643) (lf 3211601) (lf 1153043560733065242) (lf 7453250302387237781643)) (node (lf 15637749927) (lf 1144040758115811430) (lf 15637749927) (lf 15637749927)) (node (lf 14564270279) (lf 8412679180088710447180) (lf 14564270279) (lf 14564270279)) (node (lf 1859787) (lf 882782498953134092) (lf 1859787) (lf 1859787))) (node (node (lf 1243022086067363844) (lf 126452897726469) (lf 6789149506826970382372) (lf 1243022086067363844)) (node (lf 8781505959783715651726) (lf 9298140884738121613342) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134467) (lf 1022395190134030348) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 8191183109130111352846) (lf 811091) (lf 811091))) (node (node (lf 120407194820755) (lf 1026919680013271092) (lf 1153024870511509552) (lf 120407194820755)) (node (lf 3825655833) (lf 1035926877187260468) (lf 3825655833) (lf 3825655833)) (node (lf 122610245066907) (lf 1044959918857977888) (lf 122610245066907) (lf 122610245066907)) (node (lf 140754468946108) (lf 7010591491709087449108) (lf 140754468946108) (lf 140754468946108)))) (node (node (node (lf 1351813) (lf 3440943) (lf 1153024868766679062) (lf 1351813)) (node (lf 88521290481808) (lf 119855693643854) (lf 8560262136579375169606) (lf 88521290481808)) (node (lf 1441185969645944864) (lf 1144040757645852726) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9076870068535266394278) (lf 6493893502061884063756) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 81605370723237347941498886) (lf 3375457) (lf 1153012774809681952) (lf 81605370723237347941498886)) (node (lf 1400971) (lf 810734797969588254) (lf 1400971) (lf 1400971)) (node (lf 14698504331) (lf 9372026965513663807564) (lf 14698504331) (lf 14698504331)) (node (lf 1974509) (lf 6493920524759159963662) (lf 1974509) (lf 1974509))) (node (node (lf 84023517546404981246148614) (lf 1026907583170199557) (lf 6789194543922755797030) (lf 84023517546404981246148614)) (node (lf 1080961229026295952) (lf 9297969756748374245422) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 48934106488855) (lf 1022401787338113038) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 972855591012335630) (lf 8389566517) (lf 8389566517))) (node (node (lf 846764701211852940) (lf 8926117942) (lf 1153043562209460272) (lf 846764701211852940)) (node (lf 105015911276699) (lf 8412634130898297126964) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087583) (lf 1022424878693253158) (lf 6376087583) (lf 6376087583)) (node (lf 9445881521099734106302) (lf 8560181044298291658772) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 598057) (lf 3522871) (lf 140747555438614) (lf 598057)) (node (lf 15369281699) (lf 1035945570965700694) (lf 15369281699) (lf 15369281699)) (node (lf 11953940561512800755716) (lf 1080966172667134010) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16175145191) (lf 8559982881516640485388) (lf 16175145191) (lf 16175145191))) (node (node (lf 3288473613) (lf 3285391) (lf 8191183119025716002848) (lf 3288473613)) (node (lf 15906250893) (lf 1035914782559354910) (lf 15906250893) (lf 15906250893)) (node (lf 129756131000460) (lf 1144046255204073550) (lf 129756131000460) (lf 129756131000460)) (node (lf 7449731119) (lf 8559964868217642598414) (lf 7449731119) (lf 7449731119))) (node (node (lf 3825475609) (lf 95666571755566) (lf 8560136018197622521894) (lf 3825475609)) (node (lf 31339638464533) (lf 8855274920576303972398) (lf 31339638464533) (lf 31339638464533)) (node (lf 122609976631495) (lf 1022420479438716948) (lf 122609976631495) (lf 122609976631495)) (node (lf 17249001689) (lf 1153006176934510612) (lf 17249001689) (lf 17249001689))) (node (node (lf 52231030448159) (lf 139647037456438) (lf 8191327247407931654200) (lf 52231030448159)) (node (lf 16980091067) (lf 8855419039062914973748) (lf 16980091067) (lf 16980091067)) (node (lf 69825364353055) (lf 1022421581366280248) (lf 69825364353055) (lf 69825364353055)) (node (lf 3383707) (lf 6051252714582900473878) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 548871) (lf 3195157) (lf 6936723451720333836310) (lf 548871)) (node (lf 122606352326807) (lf 1144016568994218042) (lf 8191327249606954909756) (lf 122606352326807)) (node (lf 69823216705583) (lf 963882476215304246) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585318752055656480) (lf 140754334236734) (lf 1585318752055656480) (lf 1585318752055656480))) (node (node (lf 1812045835) (lf 3227973) (lf 7010609509406131847194) (lf 1812045835)) (node (lf 3288670247) (lf 1144034161180262490) (lf 3288670247) (lf 3288670247)) (node (lf 1035945575395639430) (lf 9371981919621785370682) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 811051) (lf 1153018271025725452) (lf 811051) (lf 811051))) (node (node (lf 14161191059) (lf 3506557) (lf 8191246169420499304480) (lf 14161191059)) (node (lf 91277957943849737030778894) (lf 981871586225799198) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 12396716463577138528272) (lf 9372026973210245202010) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 9445818464107210014896) (lf 8560027918612425900046) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10404369013426501148690) (lf 1135002772669693998) (lf 7010591507102250238000) (lf 10404369013426501148690)) (node (lf 34638441930791) (lf 9298140893534214635566) (lf 34638441930791) (lf 34638441930791)) (node (lf 1777865) (lf 1022407286104293408) (lf 1777865) (lf 1777865)) (node (lf 2089211) (lf 6936723450620822208532) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1335435) (lf 3490079) (lf 1153018271696814102) (lf 1335435)) (node (lf 8191210140627843104918) (lf 1080976069815566412) (lf 140750239793214) (lf 8191210140627843104918)) (node (lf 4228358201) (lf 1135024762163740726) (lf 4228358201) (lf 4228358201)) (node (lf 1062977070778040516) (lf 140752723837016) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1207006482650996740) (lf 3424599) (lf 6789140497428692369440) (lf 1207006482650996740)) (node (lf 12416589993) (lf 1135039055815114759) (lf 12416589993) (lf 12416589993)) (node (lf 15638143177) (lf 8412697194487219961932) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 972854491500707852) (lf 1663147) (lf 1663147))) (node (node (lf 12147925139) (lf 86870344515614) (lf 6789194542823244169252) (lf 12147925139)) (node (lf 3288719401) (lf 9371972897029367824414) (lf 3288719401) (lf 3288719401)) (node (lf 14564352197) (lf 1022405085738827788) (lf 14564352197) (lf 14564352197)) (node (lf 2056439) (lf 846754801445732366) (lf 2056439) (lf 2056439))) (node (node (lf 120409073868947) (lf 1035926879402246196) (lf 8191210149419573297200) (lf 120409073868947)) (node (lf 12416622745) (lf 7527109350565335220276) (lf 12416622745) (lf 12416622745)) (node (lf 1126021967331868826) (lf 1022418281489170468) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 14093884496544902529086) (lf 1153022669609173012) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 188423) (lf 3244337) (lf 1153025968278323222) (lf 188423)) (node (lf 11476967587) (lf 125353386082382) (lf 8560289158177139441734) (lf 11476967587)) (node (lf 4765294659) (lf 918836583800078394) (lf 4765294659) (lf 4765294659)) (node (lf 1908841) (lf 6493920523659648335884) (lf 1908841) (lf 1908841))) (node (node (lf 96217938911371) (lf 3391845) (lf 7231916398394055458848) (lf 96217938911371)) (node (lf 12550758563) (lf 8043591150937750011934) (lf 12550758563) (lf 12550758563)) (node (lf 6241755205) (lf 1135024762163740750) (lf 6241755205) (lf 6241755205)) (node (lf 16980484301) (lf 5682272792713718054926) (lf 16980484301) (lf 16980484301))) (node (node (lf 7895918115861830975622) (lf 1080950779503951877) (lf 1153018272770555942) (lf 7895918115861830975622)) (node (lf 3959873587) (lf 95662746550318) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 1022420479036063758) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523800663) (lf 140747018567694) (lf 8523800663) (lf 8523800663))) (node (node (lf 103364428988556) (lf 119855827861558) (lf 8191201146618365050936) (lf 103364428988556)) (node (lf 9224227824150619963546) (lf 9371864822732938641460) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523604047) (lf 1044959919260631078) (lf 8523604047) (lf 8523604047)) (node (lf 17249067261) (lf 1044916484390486036) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1253511) (lf 3359035) (lf 6051252716781923729434) (lf 1253511)) (node (lf 15369412773) (lf 1135024762902249558) (lf 15369412773) (lf 15369412773)) (node (lf 13758963909) (lf 8412679170193105797178) (lf 13758963909) (lf 13758963909)) (node (lf 16175145189) (lf 6789122472035066576908) (lf 16175145189) (lf 16175145189))) (node (node (lf 401425) (lf 3457393) (lf 7231970441589584003104) (lf 401425)) (node (lf 15906349197) (lf 7527109338470707314718) (lf 15906349197) (lf 15906349197)) (node (lf 6375989263) (lf 9298140915524447191126) (lf 6375989263) (lf 6375989263)) (node (lf 17114718439) (lf 7010456380421731205134) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805780631) (lf 918829990555516974) (lf 8560145025396877279270) (lf 10805780631)) (node (lf 93091568025198314593337364) (lf 7896125293534955274286) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 122609976533143) (lf 1130531059751780372) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577667257) (lf 6789122476433113088020) (lf 16577667257) (lf 16577667257))) (node (node (lf 34636696870927) (lf 102263641718842) (lf 8560289150480558047288) (lf 34636696870927)) (node (lf 2072765) (lf 9298185932829023305780) (lf 2072765) (lf 2072765)) (node (lf 140202699579551) (lf 1130525564609478712) (lf 140202699579551) (lf 140202699579551)) (node (lf 3260681) (lf 6936696430122569564182) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 286739) (lf 3326229) (lf 747680007689912342) (lf 286739)) (node (lf 87421577519247) (lf 112159246368844) (lf 8560289152679581302844) (lf 87421577519247)) (node (lf 69823216672799) (lf 1135019264605519926) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892579) (lf 1022439174357893188) (lf 1892579) (lf 1892579))) (node (node (lf 10403029131) (lf 3211591) (lf 8560145018799807512602) (lf 10403029131)) (node (lf 3825541157) (lf 1135032459349426276) (lf 3825541157) (lf 3825541157)) (node (lf 5973286983) (lf 963882476215320652) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 1153022669072302092) (lf 1941731) (lf 1941731))) (node (node (lf 12013756563) (lf 3408255) (lf 8191327234213792120864) (lf 12013756563)) (node (lf 97318524477583) (lf 1144001175227056158) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839151123) (lf 9371981942711529554020) (lf 5839151123) (lf 5839151123)) (node (lf 1153054011597586608) (lf 1153012773601722382) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12550660251) (lf 98965106638900) (lf 8191183127821809025072) (lf 12550660251)) (node (lf 93694038668630720082395158) (lf 8855473078959908634670) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398278171) (lf 1022420480244023328) (lf 51133398278171) (lf 51133398278171)) (node (lf 68727329366109) (lf 6936768486617095995412) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 1597603) (lf 3227941) (lf 8191183113528157863958) (lf 1597603)) (node (lf 1318945) (lf 1135019265344110668) (lf 1153030369411907652) (lf 1318945)) (node (lf 4228325409) (lf 1080983764853276726) (lf 4228325409) (lf 4228325409)) (node (lf 1892455) (lf 127558583386204) (lf 1892455) (lf 1892455))) (node (node (lf 1187981) (lf 3277145) (lf 7305649331493499338784) (lf 1187981)) (node (lf 3154468899) (lf 1144052852877934716) (lf 3154468899) (lf 3154468899)) (node (lf 5167996939) (lf 8486529206778466173004) (lf 5167996939) (lf 5167996939)) (node (lf 8389533805) (lf 1044912086343974924) (lf 8389533805) (lf 8389533805))) (node (node (lf 1482901) (lf 918821194328277022) (lf 8560118002699601379364) (lf 1482901)) (node (lf 11216124826914795094032) (lf 9372026940224896368670) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14497235140) (lf 1022435872064864268) (lf 14497235140) (lf 14497235140)) (node (lf 2056419) (lf 855762000700489742) (lf 2056419) (lf 2056419))) (node (node (lf 12684894363) (lf 1080962875676033076) (lf 1153029268558086192) (lf 12684894363)) (node (lf 32439015923739) (lf 8412553066105004310580) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869901) (lf 124805576359972) (lf 6241869901) (lf 6241869901)) (node (lf 141304358953199) (lf 8560136008302017871892) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1237127) (lf 3391797) (lf 8191246163922941165590) (lf 1237127)) (node (lf 12013887651) (lf 131950455947342) (lf 1044953867785830488) (lf 12013887651)) (node (lf 13624729795) (lf 8486421110491804434490) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 5903633720499123699724) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 783713206245908614) (lf 3424615) (lf 8191147090228696973344) (lf 783713206245908614)) (node (lf 11879669901) (lf 9297969747952281223198) (lf 11879669901) (lf 11879669901)) (node (lf 100344827939107644646129676) (lf 1135026961187029070) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523751535) (lf 6493929531958414721038) (lf 8523751535) (lf 8523751535))) (node (node (lf 1253401) (lf 1134993976442454046) (lf 828753597075750950) (lf 1253401)) (node (lf 12148170915) (lf 1135002771930923054) (lf 12148170915) (lf 12148170915)) (node (lf 122610110882003) (lf 124804099964942) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986667575) (lf 5903633724897170210836) (lf 7986667575) (lf 7986667575))) (node (node (lf 18144022454287) (lf 131950321729590) (lf 855785090444673080) (lf 18144022454287)) (node (lf 4094124085) (lf 1135006070466002996) (lf 4094124085) (lf 4094124085)) (node (lf 69825364451415) (lf 1022420481317765168) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304291885296) (lf 1153049057888632852) (lf 141304291885296) (lf 141304291885296)))) (node (node (node (lf 1253509) (lf 3506491) (lf 6936696432321592819738) (lf 1253509)) (node (lf 88858040197222780681601030) (lf 1026940570868416602) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1630279) (lf 9371909862027747311674) (lf 1630279) (lf 1630279)) (node (lf 16175145129) (lf 8560009903114404757516) (lf 16175145129) (lf 16175145129))) (node (node (lf 10805715085) (lf 3424627) (lf 8560136014899087638560) (lf 10805715085)) (node (lf 1062952877965000844) (lf 8412553054010376405022) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 647245) (lf 9371972927815693402198) (lf 647245) (lf 647245)) (node (lf 7584210993) (lf 6493974567954688507918) (lf 7584210993) (lf 7584210993))) (node (node (lf 12416393365) (lf 963865986829303854) (lf 891803991859052582) (lf 12416393365)) (node (lf 101716973740181) (lf 9298077843139431333934) (lf 101716973740181) (lf 101716973740181)) (node (lf 8191327264458147414166) (lf 1022418280549646358) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 15638143161) (lf 7305631310497920057364) (lf 15638143161) (lf 15638143161))) (node (node (lf 52228882882575) (lf 981886982408585274) (lf 7305766440476973973564) (lf 52228882882575)) (node (lf 4228341791) (lf 9298239976024551850036) (lf 4228341791) (lf 4228341791)) (node (lf 139652943790238) (lf 140754334187576) (lf 139652943790238) (lf 139652943790238)) (node (lf 3195149) (lf 7969714098252183502870) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1204357) (lf 3277079) (lf 6789194535126662774806) (lf 1204357)) (node (lf 122606218076303) (lf 963882479503720524) (lf 1153029269497610302) (lf 122606218076303)) (node (lf 140200551866527) (lf 125351037091894) (lf 140200551866527) (lf 140200551866527)) (node (lf 64328745951333) (lf 1022435875957178438) (lf 64328745951333) (lf 64328745951333))) (node (node (lf 11476787339) (lf 3408207) (lf 1153030366593335322) (lf 11476787339)) (node (lf 7046897705) (lf 1080990363466727526) (lf 7046897705) (lf 7046897705)) (node (lf 729161) (lf 1080976068271784012) (lf 729161) (lf 729161)) (node (lf 1958115) (lf 1153024868095590412) (lf 1958115) (lf 1958115))) (node (node (lf 10182836929063844724740) (lf 3539327) (lf 1044923081460252704) (lf 10182836929063844724740)) (node (lf 105015105872015) (lf 9371909846634584522782) (lf 105015105872015) (lf 105015105872015)) (node (lf 1794259) (lf 9298240003512342544486) (lf 1794259) (lf 1794259)) (node (lf 958515) (lf 8191147080333092323342) (lf 958515) (lf 958515))) (node (node (lf 12550627467) (lf 98964972617780) (lf 7231970450385677025328) (lf 12550627467)) (node (lf 1515577) (lf 837768490630168628) (lf 1515577) (lf 1515577)) (node (lf 104576584825608357357895706) (lf 1022425977802244128) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020088513050138345532) (lf 8191147083631627206676) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 303109) (lf 3227943) (lf 7231970436092025864214) (lf 303109)) (node (lf 270361) (lf 1144026464598868044) (lf 1153043563551637572) (lf 270361)) (node (lf 4094042145) (lf 1135032458745249846) (lf 4094042145) (lf 4094042145)) (node (lf 108203214782563297027211302) (lf 140754334498910) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 43432789794827) (lf 3473755) (lf 6936723457217891975200) (lf 43432789794827)) (node (lf 3959775243) (lf 8412499010814847860766) (lf 3959775243) (lf 3959775243)) (node (lf 13758980291) (lf 8855473095452583051340) (lf 13758980291) (lf 13758980291)) (node (lf 8389501005) (lf 1153049057351761932) (lf 8389501005) (lf 8389501005))) (node (node (lf 30238650327059) (lf 86870478929950) (lf 855774095328395300) (lf 30238650327059)) (node (lf 132503030849705) (lf 810743595673223214) (lf 132503030849705) (lf 132503030849705)) (node (lf 14497120404) (lf 1130531059214909452) (lf 14497120404) (lf 14497120404)) (node (lf 1859763) (lf 882783598464761870) (lf 1859763) (lf 1859763))) (node (node (lf 10805747853) (lf 1144013270459334708) (lf 1153040263674527792) (lf 10805747853)) (node (lf 94905178124557991190806554) (lf 9371783757939645825076) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826911) (lf 1022418281623388198) (lf 1826911) (lf 1826911)) (node (lf 141304358887615) (lf 8560145015501272629268) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 204817) (lf 3408183) (lf 8560262110191096102934) (lf 204817)) (node (lf 10773348921001831055364) (lf 981902375437156438) (lf 140752387293276) (lf 10773348921001831055364)) (node (lf 1613893) (lf 963872580610670650) (lf 1613893) (lf 1613893)) (node (lf 13282160193960348811304) (lf 7231799293808627335180) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 2214731791) (lf 3260777) (lf 7010591498306157215776) (lf 2214731791)) (node (lf 12685025445) (lf 86866653528094) (lf 12685025445) (lf 12685025445)) (node (lf 112713499443340) (lf 1144039658134208590) (lf 112713499443340) (lf 112713499443340)) (node (lf 7449927759) (lf 7231799294908138962958) (lf 7449927759) (lf 7449927759))) (node (node (lf 5972893719) (lf 1144001175226662919) (lf 7010609516003201613862) (lf 5972893719)) (node (lf 837768498751226002) (lf 7896044228741662457902) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610110881943) (lf 140754333843470) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114783975) (lf 7969669061156398088212) (lf 17114783975) (lf 17114783975))) (node (node (lf 34636831121431) (lf 138547525812278) (lf 8560172056890246201400) (lf 34636831121431)) (node (lf 1423205656064114740) (lf 9298122882434240004148) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 69825364451359) (lf 1044959919931719728) (lf 69825364451359) (lf 69825364451359)) (node (lf 3416479) (lf 7231817313704694988822) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1384593) (lf 3375425) (lf 1153009475872096282) (lf 1384593)) (node (lf 127005338427555) (lf 1080983766262743130) (lf 127005338427555) (lf 127005338427555)) (node (lf 98531217785703672605851654) (lf 9298140900131284402234) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007725) (lf 738667310877016076) (lf 1007725) (lf 1007725))) (node (node (lf 1204243) (lf 3449251) (lf 7969849211738563002400) (lf 1204243)) (node (lf 26941189349415) (lf 9371783745845017919518) (lf 26941189349415) (lf 26941189349415)) (node (lf 925775) (lf 9372081014206750490710) (lf 925775) (lf 925775)) (node (lf 141303419363561) (lf 7231844330904412749838) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14564139161) (lf 1026916381612605486) (lf 1153040263003439142) (lf 14564139161)) (node (lf 103916265447589) (lf 1080959575597367342) (lf 103916265447589) (lf 103916265447589)) (node (lf 9076798001593970114710) (lf 124804636835862) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 135255501242552) (lf 8560009907512451268628) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 86441664369572614550798350) (lf 1035930177937129530) (lf 8560145037491505184828) (lf 86441664369572614550798350)) (node (lf 8523341879) (lf 963872580610506806) (lf 8523341879) (lf 8523341879)) (node (lf 6376103969) (lf 138001326506044) (lf 6376103969) (lf 6376103969)) (node (lf 3326221) (lf 1153009475603660822) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 286725) (lf 3293455) (lf 738672808435154966) (lf 286725)) (node (lf 122606352326811) (lf 1135009369605242938) (lf 891816086486958140) (lf 122606352326811)) (node (lf 34638576148511) (lf 1135009369000722486) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241853473) (lf 1044959920871243838) (lf 6241853473) (lf 6241853473))) (node (node (lf 7379454317793767374980) (lf 3547567) (lf 7231916395095520575514) (lf 7379454317793767374980)) (node (lf 1035923583015338118) (lf 1135026961925505114) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1035937878814244998) (lf 9371972912422530613306) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909387) (lf 7231916387398939181068) (lf 909387) (lf 909387))) (node (node (lf 10134659219) (lf 3416479) (lf 882793494069411872) (lf 10134659219)) (node (lf 34637770711055) (lf 9298077834343338311710) (lf 34637770711055) (lf 34637770711055)) (node (lf 630801) (lf 9298194960918998990938) (lf 630801) (lf 630801)) (node (lf 141303419347121) (lf 8560009904213916385294) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 50031738707979) (lf 1080959575597105159) (lf 1153043561538371622) (lf 50031738707979)) (node (lf 828761849185206420) (lf 9298122879135705120814) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777879) (lf 1022424877887946778) (lf 1777879) (lf 1777879)) (node (lf 1007707) (lf 7010501419716539875348) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1335431) (lf 3277083) (lf 792716003963699222) (lf 1335431)) (node (lf 122608365592719) (lf 1035940073407561804) (lf 8191327250706466537534) (lf 122608365592719)) (node (lf 1144019321196232862) (lf 1026938369496236086) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 107598678076771388835266596) (lf 140754334302278) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1206973497100812292) (lf 3244369) (lf 1153049058291286042) (lf 1206973497100812292)) (node (lf 11879653541) (lf 1144040758250029158) (lf 11879653541) (lf 11879653541)) (node (lf 15638012103) (lf 8855401037858544992332) (lf 15638012103) (lf 15638012103)) (node (lf 1859755) (lf 8191237151226128269324) (lf 1859755) (lf 1859755))) (node (node (lf 10268876947) (lf 131950455947269) (lf 7010510435711887654948) (lf 10268876947)) (node (lf 8781505959783715618958) (lf 9371927861033094037534) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 1022398488668962828) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 8560117990604973473806) (lf 811059) (lf 811059))) (node (node (lf 102815008776331) (lf 1026919680147488820) (lf 7231979457584931782704) (lf 102815008776331)) (node (lf 3825639449) (lf 1080962874132054068) (lf 3825639449) (lf 3825639449)) (node (lf 122610245001371) (lf 140752723378208) (lf 122610245001371) (lf 122610245001371)) (node (lf 139105000063164) (lf 7969822183543728963604) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 1613957) (lf 3457327) (lf 855766398747000854) (lf 1613957)) (node (lf 1335331) (lf 119852807864327) (lf 1153040265150922822) (lf 1335331)) (node (lf 1441185969377509408) (lf 1135039055815114806) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 8781695141208057757862) (lf 1152999579327774732) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81605370723245044590043142) (lf 3408225) (lf 6789194540624220913696) (lf 81605370723245044590043142)) (node (lf 11745452195) (lf 6862999530218191224862) (lf 11745452195) (lf 11745452195)) (node (lf 981896882577490058) (lf 9372081008709192351820) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16980484325) (lf 666610816350584846) (lf 16980484325) (lf 16980484325))) (node (node (lf 118208171548823) (lf 1026907585385365534) (lf 6936768496512700645414) (lf 118208171548823)) (node (lf 1466419) (lf 9371756733043346669614) (lf 1466419) (lf 1466419)) (node (lf 65426915254295) (lf 1022405085873045518) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852564533) (lf 8191327224318187470862) (lf 7852564533) (lf 7852564533))) (node (node (lf 87971266199692) (lf 9060335670) (lf 1153049059767681072) (lf 87971266199692)) (node (lf 105015911211163) (lf 8486421107193269551156) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376054863) (lf 1022425978204897318) (lf 6376054863) (lf 6376054863)) (node (lf 9445881521099733975230) (lf 1153030366190682132) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 79791760605869320014184452) (lf 3178809) (lf 8560289131788860375062) (lf 79791760605869320014184452)) (node (lf 125906229436579) (lf 1080981567239487574) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490495683) (lf 1135009369000886330) (lf 13490495683) (lf 13490495683)) (node (lf 132506789404873) (lf 6051252709085342334988) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 139277) (lf 3375473) (lf 8560118000500578123808) (lf 139277)) (node (lf 12684927117) (lf 1080950779504148510) (lf 12684927117) (lf 12684927117)) (node (lf 5302214671) (lf 1144052852273938510) (lf 5302214671) (lf 5302214671)) (node (lf 16175194343) (lf 1153003977508569102) (lf 16175194343) (lf 16175194343))) (node (node (lf 5972959257) (lf 837765197128482862) (lf 1153024869840420902) (lf 5972959257)) (node (lf 33538661720085) (lf 9297996778346138517550) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631447) (lf 1022424877485293588) (lf 122609976631447) (lf 122609976631447)) (node (lf 17249001657) (lf 6051252713483388846100) (lf 17249001657) (lf 17249001657))) (node (node (lf 17044242358287) (lf 918836587491065914) (lf 999900278654992440) (lf 17044242358287)) (node (lf 1548469) (lf 9298140896832749518900) (lf 1548469) (lf 1548469)) (node (lf 140202699612375) (lf 1022424879901212728) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178761) (lf 6125039690877872898070) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 155659) (lf 3227925) (lf 7010510428015306260502) (lf 155659)) (node (lf 105014166282383) (lf 112155421147141) (lf 1153040264479834172) (lf 105014166282383)) (node (lf 69823216705567) (lf 981896874993221686) (lf 69823216705567) (lf 69823216705567)) (node (lf 827491) (lf 1022425980218163268) (lf 827491) (lf 827491))) (node (node (lf 1812062219) (lf 3260741) (lf 846761398515499034) (lf 1812062219)) (node (lf 3825541159) (lf 1035953265466703877) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 9298239979323086733370) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 7231952416195958210572) (lf 614443) (lf 614443))) (node (node (lf 10403111059) (lf 3539325) (lf 8560181050895361425440) (lf 10403111059)) (node (lf 105015240155307) (lf 1026907583170592798) (lf 105015240155307) (lf 105015240155307)) (node (lf 1728595) (lf 9372081016405773746266) (lf 1728595) (lf 1728595)) (node (lf 1085498367919587504) (lf 1153011674090078222) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10404369013426501148682) (lf 1144009971790233646) (lf 7231952435987167510576) (lf 10404369013426501148682)) (node (lf 34638441930775) (lf 9371927869829187059758) (lf 34638441930775) (lf 34638441930775)) (node (lf 1777817) (lf 1022408385615937568) (lf 1777817) (lf 1777817)) (node (lf 2056411) (lf 7010510426915794632724) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1597579) (lf 3522847) (lf 6936804516513626652694) (lf 1597579)) (node (lf 8191210140627843104910) (lf 1135019264605519877) (lf 1153043563148984382) (lf 8191210140627843104910)) (node (lf 4228358193) (lf 1144031961552699446) (lf 4228358193) (lf 4228358193)) (node (lf 1062977070778040484) (lf 140754334449752) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1155211) (lf 3473751) (lf 6936714450018637217824) (lf 1155211)) (node (lf 15637815465) (lf 1135039056553410672) (lf 15637815465) (lf 15637815465)) (node (lf 1663051) (lf 8855419052257054507084) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 8560262104693537964044) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12147957909) (lf 86870478733342) (lf 8560081973902582349860) (lf 12147957909)) (node (lf 7583703087) (lf 8855473070163815612446) (lf 7583703087) (lf 7583703087)) (node (lf 14564352149) (lf 1022421578413490188) (lf 14564352149) (lf 14564352149)) (node (lf 2023651) (lf 8191201123528620867598) (lf 2023651) (lf 2023651))) (node (node (lf 8043618172539877081226) (lf 1080962874132037637) (lf 1153025970023153712) (lf 8043618172539877081226)) (node (lf 101716906541208) (lf 837768491972378676) (lf 101716906541208) (lf 101716906541208)) (node (lf 1126021967331803290) (lf 1022420480512458788) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 14093884496544902398014) (lf 7010609506107596963860) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 319495) (lf 3260721) (lf 882787996511272982) (lf 319495)) (node (lf 12013838499) (lf 126450682937349) (lf 1153043563685855302) (lf 12013838499)) (node (lf 5570617411) (lf 7896125300132025040954) (lf 5570617411) (lf 5570617411)) (node (lf 62129454243941) (lf 6936642381429482881036) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 6420178585566483398790) (lf 3424613) (lf 7305703374689027883040) (lf 6420178585566483398790)) (node (lf 12550758539) (lf 8412526032412612132894) (lf 12550758539) (lf 12550758539)) (node (lf 5167947789) (lf 1144031961552699470) (lf 5167947789) (lf 5167947789)) (node (lf 2072813) (lf 5903633721598635327502) (lf 2072813) (lf 2072813))) (node (node (lf 963853893275631750) (lf 1080950780913909790) (lf 6936804525309719674918) (lf 963853893275631750)) (node (lf 3691405347) (lf 981880382318624814) (lf 3691405347) (lf 3691405347)) (node (lf 103367511432038939215151126) (lf 1022421578547707918) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800631) (lf 8560289127390813863950) (lf 8523800631) (lf 8523800631))) (node (node (lf 103364831641740) (lf 125353251864630) (lf 8560136028093227171896) (lf 103364831641740)) (node (lf 9224218816401005428890) (lf 981883680853704756) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6375989279) (lf 140752723427366) (lf 6375989279) (lf 6375989279)) (node (lf 141304359002353) (lf 140747421220884) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1384583) (lf 3391803) (lf 6125039693076896153626) (lf 1384583)) (node (lf 8412526037914533249156) (lf 1144031962022789206) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 8486466146488078221370) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789388489) (lf 7231844329804901122060) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9731956877) (lf 3482023) (lf 7969840204539308245024) (lf 9731956877)) (node (lf 846773498378748044) (lf 837756397344473118) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 52232104501263) (lf 9371927891819419615318) (lf 52232104501263) (lf 52232104501263)) (node (lf 16040911023) (lf 1153006176531857422) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416393367) (lf 95666437734446) (lf 1153025969352065062) (lf 12416393367)) (node (lf 93091568025196665124454420) (lf 8043699246124900122670) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804653068439) (lf 1022405086409916438) (lf 135804653068439) (lf 135804653068439)) (node (lf 17248887001) (lf 6936696429023057936404) (lf 17248887001) (lf 17248887001))) (node (node (lf 52228882915343) (lf 963872583764852794) (lf 1153043562746331192) (lf 52228882915343)) (node (lf 1564735) (lf 9371972909123995729972) (lf 1564735) (lf 1564735)) (node (lf 139652943790294) (lf 1044959920468590648) (lf 139652943790294) (lf 139652943790294)) (node (lf 3293449) (lf 7010483406417541988374) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 548899) (lf 3162391) (lf 8191102048734865047574) (lf 548899)) (node (lf 105014032031895) (lf 963882476215304197) (lf 1153043563014766652) (lf 105014032031895)) (node (lf 69823216607263) (lf 1144026463994478646) (lf 69823216607263) (lf 69823216607263)) (node (lf 1859779) (lf 1044959921273897028) (lf 1859779) (lf 1859779))) (node (node (lf 11476770955) (lf 3260743) (lf 1153025968546758682) (lf 11476770955)) (node (lf 7046766629) (lf 1135032459483644004) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 981896874993238092) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 7010609501709550452748) (lf 2056429) (lf 2056429))) (node (node (lf 14161240211) (lf 3441023) (lf 8560262115688654241824) (lf 14161240211)) (node (lf 105015240155279) (lf 8043744273325080887326) (lf 105015240155279) (lf 105015240155279)) (node (lf 6107586627) (lf 9298240002412830916708) (lf 6107586627) (lf 6107586627)) (node (lf 974965) (lf 6789194530728616263694) (lf 974965) (lf 974965))) (node (node (lf 14698143899) (lf 837768495663366196) (lf 8560118009296671146032) (lf 14698143899)) (node (lf 93696104730989123407855654) (lf 9298194936729743179822) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 52232909905947) (lf 1022421579755667488) (lf 52232909905947) (lf 52232909905947)) (node (lf 14020088513050675347548) (lf 7231916391796985692180) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 7158066364012550996100) (lf 3260709) (lf 8560117995003019984918) (lf 7158066364012550996100)) (node (lf 2214846489) (lf 1144026463994478597) (lf 999906875724759108) (lf 2214846489)) (node (lf 4228259873) (lf 1135026961187029046) (lf 4228259873) (lf 4228259873)) (node (lf 57731273252903) (lf 17180680284) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 13758505101) (lf 3359067) (lf 738678305993293856) (lf 13758505101)) (node (lf 3959808043) (lf 783713200205316126) (lf 3959808043) (lf 3959808043)) (node (lf 6107553867) (lf 8855464088253328293964) (lf 6107553867) (lf 6107553867)) (node (lf 7584194637) (lf 140746884349964) (lf 7584194637) (lf 7584194637))) (node (node (lf 1237015) (lf 918821194462494750) (lf 7231970443788607258660) (lf 1237015)) (node (lf 11879702697) (lf 9372080983420424912926) (lf 11879702697) (lf 11879702697)) (node (lf 14497235092) (lf 124803965747212) (lf 14497235092) (lf 14497235092)) (node (lf 2056403) (lf 8191210130727875624974) (lf 2056403) (lf 2056403))) (node (node (lf 10403094669) (lf 1135006071070359604) (lf 8560181059691454447664) (lf 10403094669)) (node (lf 94905178124558541550665770) (lf 8486340042399976734772) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8389369947) (lf 1044959919126413348) (lf 8389369947) (lf 8389369947)) (node (lf 141304358953183) (lf 1153024868632461332) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 1368199) (lf 3424565) (lf 8560181045397803286550) (lf 1368199)) (node (lf 8338730055520019054755) (lf 138547391594574) (lf 140751984623704) (lf 8338730055520019054755)) (node (lf 14161600707) (lf 8855355991966666555450) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227529) (lf 6051207673089068548108) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 783713206178758790) (lf 3457383) (lf 8560081971703559094304) (lf 783713206178758790)) (node (lf 12684976293) (lf 9371756724247253647390) (lf 12684976293) (lf 12684976293)) (node (lf 112713566560397) (lf 1144034160575987790) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211023) (lf 6789077437138304417806) (lf 7584211023) (lf 7584211023))) (node (node (lf 1677910037) (lf 1134993976576671774) (lf 8191183122324250886182) (lf 1677910037)) (node (lf 12148170899) (lf 1144009971319881774) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 1022439170734014478) (lf 119311441748167) (lf 119311441748167)) (node (lf 2089207) (lf 6493929535256949604372) (lf 2089207) (lf 2089207))) (node (node (lf 34636831121435) (lf 131948911968263) (lf 8560145035292481929272) (lf 34636831121435)) (node (lf 8389107771) (lf 1144013269854961716) (lf 8389107771) (lf 8389107771)) (node (lf 52232909938719) (lf 1022424879364341808) (lf 52232909938719) (lf 52232909938719)) (node (lf 3195139) (lf 5903651740395191353366) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1384581) (lf 3522875) (lf 7010483408616565243930) (lf 1384581)) (node (lf 88859811084653856798556166) (lf 1035947767908483077) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834058006599) (lf 8412697184591615311930) (lf 47834058006599) (lf 47834058006599)) (node (lf 8855486620552901755048) (lf 1153009474932572172) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11879456909) (lf 3506547) (lf 1153024869437767712) (lf 11879456909)) (node (lf 1062952877562298508) (lf 8486340030305348829214) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 7583948877) (lf 9298194958719975735382) (lf 7583948877) (lf 7583948877)) (node (lf 7584194609) (lf 6789122473134578204686) (lf 7584194609) (lf 7584194609))) (node (node (lf 14563877013) (lf 981880385204600878) (lf 8560181054193896308774) (lf 14563877013)) (node (lf 103915996995749) (lf 9371864819434403758126) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076798002144061571222) (lf 1022420479572934678) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140753999036632) (lf 7969714097152671875092) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 52231030431767) (lf 1026922978548154426) (lf 7969849227131725791292) (lf 52231030431767)) (node (lf 8523341883) (lf 9372080995515052818484) (lf 8523341883) (lf 8523341883)) (node (lf 139652943757470) (lf 1022421581634715708) (lf 139652943757470) (lf 139652943757470)) (node (lf 3244301) (lf 720658409925640214) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335429) (lf 3293463) (lf 6936768487716607623190) (lf 1335429)) (node (lf 122608365592731) (lf 981896877879017548) (lf 7969885257028256448574) (lf 122608365592731)) (node (lf 140200551768223) (lf 131948912164918) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731139018789) (lf 124807858061382) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13624270987) (lf 3457359) (lf 8560262112390119358490) (lf 13624270987)) (node (lf 11342766245) (lf 1135033558256893957) (lf 11342766245) (lf 11342766245)) (node (lf 860233) (lf 1135019264605536332) (lf 860233) (lf 860233)) (node (lf 2056431) (lf 855760901188861964) (lf 2056431) (lf 2056431))) (node (node (lf 1243006692703223812) (lf 9060139013) (lf 140748226527264) (lf 1243006692703223812)) (node (lf 7010555477762724118670) (lf 8412697169198452523038) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1728707) (lf 9372081023002843512934) (lf 1728707) (lf 1728707)) (node (lf 974947) (lf 8560081961807954444302) (lf 974947) (lf 974947))) (node (node (lf 14698111115) (lf 98965106835508) (lf 846773493143404592) (lf 14698111115)) (node (lf 3825655861) (lf 918833285130797108) (lf 3825655861) (lf 3825655861)) (node (lf 104576584816600607743361050) (lf 1022435873407041568) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 114852565098911132447113276) (lf 8560081965106489327636) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 565253) (lf 3260711) (lf 846759199492243478) (lf 565253)) (node (lf 270353) (lf 117656670355534) (lf 1153049061109858372) (lf 270353)) (node (lf 3825606689) (lf 1144039658134208566) (lf 3825606689) (lf 3825606689)) (node (lf 128108608413863) (lf 140753059471464) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 43433863667727) (lf 3490139) (lf 7231871362397781671968) (lf 43433863667727)) (node (lf 1433771) (lf 8855220868584682405918) (lf 1433771) (lf 1433771)) (node (lf 14698520779) (lf 9298194953222417596492) (lf 14698520779) (lf 14698520779)) (node (lf 16175177957) (lf 5534689832924518449166) (lf 16175177957) (lf 16175177957))) (node (node (lf 47832447049751) (lf 963857190602063902) (lf 1153025969217847332) (lf 47832447049751)) (node (lf 132503030849681) (lf 8043591159733843034158) (lf 132503030849681) (lf 132503030849681)) (node (lf 1761367) (lf 140752723214348) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 1153029266276384782) (lf 1728691) (lf 1728691))) (node (node (lf 12684894357) (lf 102263507337270) (lf 999895880608481328) (lf 12684894357)) (node (lf 105016045559987) (lf 918833285265195060) (lf 105016045559987) (lf 105016045559987)) (node (lf 6376087639) (lf 1022420480646676518) (lf 6376087639) (lf 6376087639)) (node (lf 141304358756543) (lf 1153025968144105492) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 335889) (lf 3424567) (lf 1153040261929697302) (lf 335889)) (node (lf 88255274414891845003001860) (lf 981902375571374166) (lf 140753058463836) (lf 88255274414891845003001860)) (node (lf 11953832472922519257092) (lf 981886979388588090) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 13282160193960214593576) (lf 675616916093714444) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 3288473615) (lf 3309929) (lf 7231952427191074488352) (lf 3288473615)) (node (lf 11879620749) (lf 963857187447685150) (lf 11879620749) (lf 11879620749)) (node (lf 1062962225558880396) (lf 1080990361923141710) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 7449927727) (lf 7969669057857863204878) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214797333) (lf 1144001175831429150) (lf 7231970444888118886438) (lf 2214797333)) (node (lf 1482805) (lf 8043618181331607306286) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 1022405086275698708) (lf 135804250415303) (lf 135804250415303)) (node (lf 17114783959) (lf 675621314140225556) (lf 17114783959) (lf 17114783959))) (node (node (lf 52229017165847) (lf 139646432886789) (lf 891813887463702584) (lf 52229017165847)) (node (lf 12685107381) (lf 9371909858729212428340) (lf 12685107381) (lf 12685107381)) (node (lf 69825364418639) (lf 140752723509296) (lf 69825364418639) (lf 69825364418639)) (node (lf 3449251) (lf 8191048005539336503318) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1646737) (lf 3408193) (lf 8560027925209495666714) (lf 1646737)) (node (lf 783718705347707014) (lf 1080983766396960858) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 127007083520195) (lf 9371927876426256826426) (lf 127007083520195) (lf 127007083520195)) (node (lf 893003) (lf 8560027917512914272268) (lf 893003) (lf 893003))) (node (node (lf 1543675923) (lf 3187075) (lf 855771896305139744) (lf 1543675923)) (node (lf 34637904994343) (lf 918821190637289502) (lf 34637904994343) (lf 34637904994343)) (node (lf 647185) (lf 8855464095949909688410) (lf 647185) (lf 647185)) (node (lf 132507192074417) (lf 7305631307199385174030) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269787) (lf 1035923580733145134) (lf 999890383050342438) (lf 1269787)) (node (lf 103916265447573) (lf 1135002771931119662) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777753) (lf 1044959918186889238) (lf 1777753) (lf 1777753)) (node (lf 140753059381432) (lf 1153009475469443092) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 86441664369572614550765582) (lf 1080966172666970117) (lf 1153025970828460092) (lf 86441664369572614550765582)) (node (lf 4228243487) (lf 981886979388424246) (lf 4228243487) (lf 4228243487)) (node (lf 778329) (lf 1044959920737026108) (lf 778329) (lf 778329)) (node (lf 3162383) (lf 6493992586751244533782) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90119) (lf 3326223) (lf 8560027923010472411158) (lf 90119)) (node (lf 88521357582479) (lf 1135009369739460666) (lf 1153030368875036732) (lf 88521357582479)) (node (lf 69823216705591) (lf 1144016568389681206) (lf 69823216705591) (lf 69823216705591)) (node (lf 761889) (lf 1130531062570352702) (lf 761889) (lf 761889))) (node (node (lf 1138699) (lf 3178821) (lf 1153018271965249562) (lf 1138699)) (node (lf 1384489) (lf 1144034161046044762) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 8855473085556978401338) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909355) (lf 792710506405560332) (lf 909355) (lf 909355))) (node (node (lf 10403094675) (lf 3441021) (lf 8560172043696106668064) (lf 10403094675)) (node (lf 91277957943850287122169894) (lf 9371864810638310735902) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 925769) (lf 9371981937213971415130) (lf 925769) (lf 925769)) (node (lf 141303419314353) (lf 1153009475066789902) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10404224882845061103626) (lf 1080959577141149742) (lf 1153049059096592422) (lf 10404224882845061103626)) (node (lf 846776247694688404) (lf 9371909855430677545006) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14564384969) (lf 124804905271322) (lf 14564384969) (lf 14564384969)) (node (lf 1007675) (lf 738671708923527188) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597575) (lf 3359007) (lf 8191147084731138834454) (lf 1597575)) (node (lf 7010483411371519295630) (lf 1035940073541779532) (lf 1153040264614051902) (lf 7010483411371519295630)) (node (lf 139650795946142) (lf 1035945568885194806) (lf 139650795946142) (lf 139650795946142)) (node (lf 130307766132933) (lf 124809066020952) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 9887797105876965343236) (lf 3342673) (lf 6125057710773940551712) (lf 9887797105876965343236)) (node (lf 12416524453) (lf 1135039055815114757) (lf 12416524453) (lf 12416524453)) (node (lf 14564270277) (lf 9298122895628379537484) (lf 14564270277) (lf 14564270277)) (node (lf 2056395) (lf 1153029266142167052) (lf 2056395) (lf 2056395))) (node (node (lf 12147925139) (lf 783713205641134110) (lf 7305658340891777351716) (lf 12147925139)) (node (lf 8781505959233624260750) (lf 8855464062964560855070) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14698569923) (lf 1022399588180606988) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 1153022669206519822) (lf 679987) (lf 679987))) (node (node (lf 120407194820747) (lf 1035926877187244037) (lf 7305766433879904206896) (lf 120407194820747)) (node (lf 11511025036863824265240) (lf 1135006070465806388) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 120410684874907) (lf 140754333990944) (lf 120410684874907) (lf 120410684874907)) (node (lf 2089087) (lf 828743701471100948) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1105927) (lf 3522863) (lf 8191210135125922136086) (lf 1105927)) (node (lf 2617548835) (lf 119855827861582) (lf 999907975236386886) (lf 2617548835)) (node (lf 1441184869865881632) (lf 1144046255204073526) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 9076843046387410583718) (lf 5903624713299868942348) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81605370723245044522893318) (lf 3490145) (lf 6936768493214165762080) (lf 81605370723245044522893318)) (node (lf 12550791339) (lf 7527082316872943042590) (lf 12550791339) (lf 12550791339)) (node (lf 1679437) (lf 981902372551442510) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 8559955861018387841038) (lf 15906676941) (lf 15906676941))) (node (node (lf 118208171532435) (lf 1026907583170199559) (lf 8191147093527231856678) (lf 118208171532435)) (node (lf 3691421747) (lf 837765192095285294) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 1022408384407977998) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023543) (lf 1153040261392826382) (lf 2023543) (lf 2023543))) (node (node (lf 103364831690900) (lf 117656670355510) (lf 7010609525898806263864) (lf 103364831690900)) (node (lf 9224227824150620029098) (lf 8855355988668131672116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8523604055) (lf 1022435873809694758) (lf 8523604055) (lf 8523604055)) (node (lf 9445881521099197104318) (lf 8560262109091584475156) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1106053) (lf 3277113) (lf 1153043560464629782) (lf 1106053)) (node (lf 12148088997) (lf 1080981567373705302) (lf 12148088997) (lf 12148088997)) (node (lf 13758931139) (lf 1144016568389845050) (lf 13758931139) (lf 13758931139)) (node (lf 15638257865) (lf 6125039685380314759180) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288604689) (lf 3408241) (lf 1153022670414479392) (lf 3288604689)) (node (lf 15906349221) (lf 1134993975837900830) (lf 15906349221) (lf 15906349221)) (node (lf 6375989319) (lf 8412697199984778100822) (lf 6375989319) (lf 6375989319)) (node (lf 17114734831) (lf 5903651735997144842254) (lf 17114734831) (lf 17114734831))) (node (node (lf 5973155865) (lf 837765197262700590) (lf 7231979452087373643814) (lf 5973155865)) (node (lf 93089501971846011145191444) (lf 9371783754641110941742) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 118211661586583) (lf 124804502618132) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577798361) (lf 6125039689778361270292) (lf 16577798361) (lf 16577798361))) (node (node (lf 34636696870935) (lf 918836587625283642) (lf 1044936275599786040) (lf 34636696870935)) (node (lf 16980091061) (lf 9371927873127721943092) (lf 16980091061) (lf 16980091061)) (node (lf 122610245099679) (lf 1022425979412856888) (lf 122610245099679) (lf 122610245099679)) (node (lf 3211529) (lf 6493974572352735019030) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 286731) (lf 3277077) (lf 7231871356900223533078) (lf 286731)) (node (lf 122606352326799) (lf 112159112151116) (lf 999902477678247996) (lf 122606352326799)) (node (lf 34638307647519) (lf 1026932871938015286) (lf 34638307647519) (lf 34638307647519)) (node (lf 843875) (lf 1022435875822960708) (lf 843875) (lf 843875))) (node (node (lf 2885902347) (lf 3293509) (lf 1153024869035114522) (lf 2885902347)) (node (lf 7046766631) (lf 1035953267547095140) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 9372026955618059157562) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 828739303424589836) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013723795) (lf 3359103) (lf 1153030366995988512) (lf 12013723795)) (node (lf 97318524510351) (lf 1080950779504345118) (lf 97318524510351) (lf 97318524510351)) (node (lf 6107619411) (lf 8855473108646722584676) (lf 6107619411) (lf 6107619411)) (node (lf 1153054011731837104) (lf 6936723447322287325198) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10671579283) (lf 1144009971924451374) (lf 7969822198936891752496) (lf 10671579283)) (node (lf 31339772698647) (lf 9298185929530488422446) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 1022413883174158368) (lf 1794139) (lf 1794139)) (node (lf 2056379) (lf 8560036929110215540756) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1335443) (lf 3178789) (lf 7010591492808599076886) (lf 1335443)) (node (lf 8191210140627843072142) (lf 1135019265209892940) (lf 1153049060707205182) (lf 8191210140627843072142)) (node (lf 4228358177) (lf 1026940568519524406) (lf 4228358177) (lf 4228358177)) (node (lf 1044961022799544484) (lf 124809468690524) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 13758472331) (lf 3490135) (lf 7010501426313609642016) (lf 13758472331)) (node (lf 15637881001) (lf 1144046255808168048) (lf 15637881001) (lf 15637881001)) (node (lf 5302231115) (lf 9298140910026889052236) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 1153040261258608652) (lf 1941613) (lf 1941613))) (node (node (lf 1253525) (lf 837756401035460638) (lf 1153018272636338212) (lf 1253525)) (node (lf 7583703081) (lf 9298194927933650157598) (lf 7583703081) (lf 7583703081)) (node (lf 14161584277) (lf 1022424876948422668) (lf 14161584277) (lf 14161584277)) (node (lf 2023635) (lf 8560136005003482988558) (lf 2023635) (lf 2023635))) (node (node (lf 10805797013) (lf 1080962875541815348) (lf 882802290162434096) (lf 10805797013)) (node (lf 1531963) (lf 7896044232040197341236) (lf 1531963) (lf 1531963)) (node (lf 1126020317460381850) (lf 1022424878559035428) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 14093884496544365527102) (lf 846758099980615700) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 581639) (lf 3309873) (lf 8560172038198548529174) (lf 581639)) (node (lf 11476983971) (lf 126452897726542) (lf 1153049061244076102) (lf 11476983971)) (node (lf 13356277955) (lf 8043699252721969889338) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498697) (lf 666609716838957068) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 711647915559436422) (lf 3457381) (lf 7969786161343779700768) (lf 711647915559436422)) (node (lf 11879669925) (lf 8486313008707584557086) (lf 11879669925) (lf 11879669925)) (node (lf 6241755149) (lf 1026940568519524430) (lf 6241755149) (lf 6241755149)) (node (lf 1941709) (lf 6051207674188580175886) (lf 1941709) (lf 1941709))) (node (node (lf 963857191877664902) (lf 1080950779503951879) (lf 7010591501604692099110) (lf 963857191877664902)) (node (lf 3691405331) (lf 1026916379263418414) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215052822) (lf 1022424877082640398) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986798679) (lf 1153043559927758862) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302559) (lf 126452763508790) (lf 1153024871048380472) (lf 1302559)) (node (lf 9224227823600260169882) (lf 1026919677798498356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8523603999) (lf 140754334040102) (lf 8523603999) (lf 8523603999)) (node (lf 17249067249) (lf 8560289130689348747284) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1646727) (lf 3440955) (lf 6493974574551758274586) (lf 1646727)) (node (lf 1368103) (lf 1144031962157006934) (lf 1368103) (lf 1368103)) (node (lf 15369609413) (lf 8855401027962940342330) (lf 15369609413) (lf 15369609413)) (node (lf 15638241449) (lf 7969714092754625363980) (lf 15638241449) (lf 15638241449))) (node (node (lf 10805715087) (lf 3359091) (lf 846764697050382368) (lf 10805715087)) (node (lf 1062952877965000868) (lf 7896044219945569435678) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 100949364644899552838074382) (lf 8855464093750886432854) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718383) (lf 6051252710184853962766) (lf 17114718383) (lf 17114718383))) (node (node (lf 14563877015) (lf 95666571952174) (lf 7305793449980110340134) (lf 14563877015)) (node (lf 103916265447603) (lf 8412634127599762243630) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804116066455) (lf 1022407285433204758) (lf 135804116066455) (lf 135804116066455)) (node (lf 17248886969) (lf 7010483405318030360596) (lf 17248886969) (lf 17248886969))) (node (node (lf 52231030431771) (lf 963872583899070522) (lf 1153049060304551992) (lf 52231030431771)) (node (lf 4228341815) (lf 9298194940028278063156) (lf 4228341815) (lf 4228341815)) (node (lf 122610177982622) (lf 1130531062167699512) (lf 122610177982622) (lf 122610177982622)) (node (lf 3326217) (lf 7231844335302459260950) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211543) (lf 8560036930209727168534) (lf 77978150488493595035746308)) (node (lf 122606218076311) (lf 963882479369502796) (lf 1153049060572987452) (lf 122606218076311)) (node (lf 105015911243935) (lf 117653516173366) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859747) (lf 140752723673156) (lf 1859747) (lf 1859747))) (node (node (lf 13624254603) (lf 3342663) (lf 882790195534528538) (lf 13624254603)) (node (lf 3825606697) (lf 1144039658604183652) (lf 3825606697) (lf 3825606697)) (node (lf 598085) (lf 1026932871938031692) (lf 598085) (lf 598085)) (node (lf 1941707) (lf 846753701934104588) (lf 1941707) (lf 1941707))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 1153040262600785952) (lf 7748434236364146507923)) (node (lf 131404458762415) (lf 8855401012569777553438) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107586579) (lf 9372026978707803340900) (lf 6107586579) (lf 6107586579)) (node (lf 958563) (lf 6936768483318561112078) (lf 958563) (lf 958563))) (node (node (lf 12550627475) (lf 918833288956182580) (lf 1153022671488221232) (lf 12550627475)) (node (lf 93696104730989123407855638) (lf 9298239972726016966702) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961290) (lf 1130507970812559392) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14020088513050675347516) (lf 7305703368091958116372) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 106501) (lf 3309861) (lf 1153022669743390742) (lf 106501)) (node (lf 2214846481) (lf 1144026464464650316) (lf 1044942872669552708) (lf 2214846481)) (node (lf 4094107697) (lf 1144034160575987766) (lf 4094107697) (lf 4094107697)) (node (lf 108203214782563847118798918) (lf 17181728860) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1679501) (lf 3391835) (lf 8560027928508030550048) (lf 1679501)) (node (lf 3154468875) (lf 6862972508620426952734) (lf 3154468875) (lf 3154468875)) (node (lf 6107521091) (lf 9298185946023162839116) (lf 6107521091) (lf 6107521091)) (node (lf 8389501029) (lf 8560289126291302236172) (lf 8389501029) (lf 8389501029))) (node (node (lf 30238650343447) (lf 86866653331461) (lf 846766896073637924) (lf 30238650343447)) (node (lf 11879702673) (lf 6862999539014284247086) (lf 11879702673) (lf 11879702673)) (node (lf 118761350267028) (lf 1022439170599796748) (lf 118761350267028) (lf 118761350267028)) (node (lf 2056371) (lf 8560145012202737745934) (lf 2056371) (lf 2056371))) (node (node (lf 12684845205) (lf 1135006071204577332) (lf 1153030368069730352) (lf 12684845205)) (node (lf 94905178124558541550665754) (lf 8855274923874838855732) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718605901) (lf 140752723410980) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304358953151) (lf 7969849205141493235732) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1630343) (lf 3522869) (lf 1153030366324899862) (lf 1630343)) (node (lf 1351717) (lf 138547525812302) (lf 1153043564893814872) (lf 1351717)) (node (lf 14161633475) (lf 9298077849736501100602) (lf 14161633475) (lf 14161633475)) (node (lf 62129454227497) (lf 6493929530858903093260) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1187857) (lf 3506535) (lf 1153018272367902752) (lf 1187857)) (node (lf 11476967565) (lf 837756396002263070) (lf 11476967565) (lf 11476967565)) (node (lf 130305886822541) (lf 1080989262411497550) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584210991) (lf 6936651389728249266190) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214797335) (lf 1144001175226662917) (lf 8560118003799113007142) (lf 2214797335)) (node (lf 12550824099) (lf 7527109347266800336942) (lf 12550824099) (lf 12550824099)) (node (lf 122610110881991) (lf 1044959917650018318) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023655) (lf 6789077440436839301140) (lf 2023655) (lf 2023655))) (node (node (lf 52229017165851) (lf 131950455947318) (lf 1153025970560024632) (lf 52229017165851)) (node (lf 68723570860085) (lf 8043744285419708792884) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825364451407) (lf 1022425978875985968) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260675) (lf 6493947550754970746902) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1646725) (lf 3244349) (lf 7231844337501482516506) (lf 1646725)) (node (lf 88859811120682653817520134) (lf 1035947769988956250) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 56630687948871) (lf 8486484160886587736122) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 6789140486433576091660) (lf 909421) (lf 909421))) (node (node (lf 11879587985) (lf 3539315) (lf 7231979448788838760480) (lf 11879587985)) (node (lf 1062952877964951692) (lf 8855274911780210950174) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 647241) (lf 9298239994716249522262) (lf 647241) (lf 647241)) (node (lf 7584161841) (lf 6936696425724523053070) (lf 7584161841) (lf 7584161841))) (node (node (lf 12416458905) (lf 981880385338818606) (lf 1153030367398641702) (lf 12416458905)) (node (lf 103915996995733) (lf 963865983540903982) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076770979996205891734) (lf 1022424877619511318) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140753999036600) (lf 720657310414012436) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 52231030431759) (lf 1026922978682372154) (lf 855787289467928636) (lf 52231030431759)) (node (lf 4228309039) (lf 918836583665713206) (lf 4228309039) (lf 4228309039)) (node (lf 6376104025) (lf 1022424880169648188) (lf 6376104025) (lf 6376104025)) (node (lf 3260685) (lf 8191075027137100775446) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1597573) (lf 3162395) (lf 7010555464011580047382) (lf 1597573)) (node (lf 105014031999119) (lf 981896878013235276) (lf 891817185998585918) (lf 105014031999119)) (node (lf 105015844126878) (lf 138546787237942) (lf 105015844126878) (lf 105015844126878)) (node (lf 107598678076773038304280644) (lf 1022439174492110918) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11476885643) (lf 3490127) (lf 1153040262198132762) (lf 11476885643)) (node (lf 11879653543) (lf 1135033558861054054) (lf 11879653543) (lf 11879653543)) (node (lf 7047159881) (lf 1144026463994495052) (lf 7047159881) (lf 7047159881)) (node (lf 1958091) (lf 8560145011103226118156) (lf 1958091) (lf 1958091))) (node (node (lf 10182836929063844724740) (lf 112159246352389) (lf 1153043561135718432) (lf 10182836929063844724740)) (node (lf 8781505959783715651750) (lf 8486484145493424947230) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728659) (lf 9372081028500401651824) (lf 1728659) (lf 1728659)) (node (lf 974931) (lf 1153018271159943182) (lf 974931) (lf 974931))) (node (node (lf 14698373275) (lf 963869285229969460) (lf 8191201142220318539824) (lf 14698373275)) (node (lf 31339772813353) (lf 981883680853508148) (lf 31339772813353) (lf 31339772813353)) (node (lf 104576584825607806998102042) (lf 124805307924512) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140754468946156) (lf 1153018271562596372) (lf 140754468946156) (lf 140754468946156)))) (node (node (node (lf 1155205) (lf 3309863) (lf 8191201127926667378710) (lf 1155205)) (node (lf 10805829785) (lf 117656804573262) (lf 972886377337913414) (lf 10805829785)) (node (lf 1441185969646010416) (lf 1080990361923141686) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 135805189808295) (lf 5460875833932270125068) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81604190059559036492267526) (lf 3539291) (lf 747685505248051232) (lf 81604190059559036492267526)) (node (lf 1400995) (lf 9297942726354516951070) (lf 1400995) (lf 1400995)) (node (lf 13758980235) (lf 9371981929517390020684) (lf 13758980235) (lf 13758980235)) (node (lf 16980517101) (lf 5903624714399380570126) (lf 16980517101) (lf 16980517101))) (node (node (lf 84022336846697872777953286) (lf 981871589111578654) (lf 1044925280483508260) (lf 84022336846697872777953286)) (node (lf 16174686377) (lf 8412526041208705155118) (lf 16174686377) (lf 16174686377)) (node (lf 48934106587159) (lf 140754333827084) (lf 48934106587159) (lf 48934106587159)) (node (lf 1126035161941164210) (lf 891790797719519246) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12684894349) (lf 102263641554998) (lf 140749300269104) (lf 12684894349)) (node (lf 105016045559963) (lf 7896125296833490157620) (lf 105016045559963) (lf 105016045559963)) (node (lf 6376087631) (lf 1022421580158320678) (lf 6376087631) (lf 6376087631)) (node (lf 140203773386943) (lf 8560172037099036901396) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 598033) (lf 3473719) (lf 999881586957320214) (lf 598033)) (node (lf 11342749859) (lf 1026938371710943318) (lf 1153049062854688862) (lf 11342749859)) (node (lf 97926681079912863791333380) (lf 1026922976333381690) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404901) (lf 8559964867118130970636) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 139279) (lf 3359083) (lf 7969822190140798730272) (lf 139279)) (node (lf 12685025421) (lf 981871586225602590) (lf 12685025421) (lf 12685025421)) (node (lf 129756131049612) (lf 1135033558256894030) (lf 129756131049612) (lf 129756131049612)) (node (lf 8523735119) (lf 675618015605342222) (lf 8523735119) (lf 8523735119))) (node (node (lf 3825410069) (lf 810743599364210734) (lf 846767995585265702) (lf 3825410069)) (node (lf 33538930286629) (lf 8412553062806469427246) (lf 33538930286629) (lf 33538930286629)) (node (lf 119311441649815) (lf 1022407285298987028) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 8559964871516177481748) (lf 16577781975) (lf 16577781975))) (node (node (lf 34636831121423) (lf 139646903238710) (lf 8191246182614638837816) (lf 34636831121423)) (node (lf 12685107381) (lf 8412697181293080428596) (lf 12685107381) (lf 12685107381)) (node (lf 52232641437727) (lf 140754334122032) (lf 52232641437727) (lf 52232641437727)) (node (lf 3514795) (lf 8559982887014198624278) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1384601) (lf 3440961) (lf 8560036932408750424090) (lf 1384601)) (node (lf 8486285992611741450374) (lf 1135026961187028997) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023060679) (lf 8486529196882861523002) (lf 127008023060679) (lf 127008023060679)) (node (lf 892971) (lf 8560036924712169029644) (lf 892971) (lf 892971))) (node (node (lf 1812111379) (lf 3219847) (lf 8191210140623480274976) (lf 1812111379)) (node (lf 26941189316623) (lf 7896125284738862252062) (lf 26941189316623) (lf 26941189316623)) (node (lf 630857) (lf 9298185953719744233562) (lf 630857) (lf 630857)) (node (lf 141303419363505) (lf 7969714093854136991758) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 32437673615371) (lf 1035923580867362862) (lf 1044926379995136038) (lf 32437673615371)) (node (lf 101716973625493) (lf 1144009971320078382) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401673) (lf 140754333909014) (lf 5973401673) (lf 5973401673)) (node (lf 2056315) (lf 6493992585651732906004) (lf 2056315) (lf 2056315))) (node (node (lf 88521357615255) (lf 1080966174076698682) (lf 882808887232200764) (lf 88521357615255)) (node (lf 8523341871) (lf 1026922976333217846) (lf 8523341871) (lf 8523341871)) (node (lf 6376071201) (lf 140752723607612) (lf 6376071201) (lf 6376071201)) (node (lf 3211535) (lf 6789140491931134230550) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155655) (lf 3178773) (lf 6789149499130388987926) (lf 155655)) (node (lf 105014166282391) (lf 1144016568860000314) (lf 972880879779774524) (lf 105014166282391)) (node (lf 34638576082975) (lf 112155421147190) (lf 34638576082975) (lf 34638576082975)) (node (lf 729121) (lf 140752723623998) (lf 729121) (lf 729121))) (node (node (lf 1006739467) (lf 3195205) (lf 8560117997202043240474) (lf 1006739467)) (node (lf 2751782949) (lf 1144034160575987719) (lf 2751782949) (lf 2751782949)) (node (lf 1035945575462789254) (lf 9298194943326812946490) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 811083) (lf 8560081960708442816524) (lf 811083) (lf 811083))) (node (node (lf 12013707411) (lf 3473789) (lf 891800693324169248) (lf 12013707411)) (node (lf 91277957943850287122169870) (lf 963857187447881758) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 925713) (lf 9298239996915272777818) (lf 925713) (lf 925713)) (node (lf 1153054011731837160) (lf 6789140487533087719438) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10404368998033136959498) (lf 1135002772535476270) (lf 6936804530807277813808) (lf 10404368998033136959498)) (node (lf 846777897163456660) (lf 8855419035764380090414) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14564384921) (lf 1130531060154433562) (lf 14564384921) (lf 14564384921)) (node (lf 2072827) (lf 8560027921910960783380) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1204363) (lf 3408159) (lf 8560081966206000955414) (lf 1204363)) (node (lf 8191075032088930599054) (lf 1080976069681348684) (lf 999903577189875774) (lf 8191075032088930599054)) (node (lf 1144019321196232862) (lf 1080981565829988406) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 128108474179749) (lf 1044959922616074328) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1207006482449645572) (lf 3408215) (lf 6493992592248802672672) (lf 1207006482449645572)) (node (lf 15637749925) (lf 1135039056419192944) (lf 15637749925) (lf 15637749925)) (node (lf 15638012101) (lf 9371909871923351961676) (lf 15638012101) (lf 15638012101)) (node (lf 2056363) (lf 1153030365653811212) (lf 2056363) (lf 2056363))) (node (node (lf 1220755) (lf 810734803271188510) (lf 1153012775078117412) (lf 1220755)) (node (lf 1450033) (lf 9298185920734395400222) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 1022401787203895308) (lf 14698569875) (lf 14698569875)) (node (lf 111830139851395718072385586) (lf 7010609502809062080526) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 120409073901723) (lf 1035926879268028468) (lf 7969849220534656024624) (lf 120409073901723)) (node (lf 12416622761) (lf 1144013269854765108) (lf 12416622761) (lf 12416622761)) (node (lf 1126021967331868874) (lf 1022408385884373028) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 14093884496544902529118) (lf 8560117993903508357140) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 122887) (lf 3211569) (lf 8560145016600784257046) (lf 122887)) (node (lf 11208532131) (lf 125353251864654) (lf 140750776664134) (lf 11208532131)) (node (lf 1597507) (lf 1144052852273938486) (lf 1597507) (lf 1597507)) (node (lf 9076870067985174806694) (lf 6051198665889813790732) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 96217938927759) (lf 3514795) (lf 7010555469509138186272) (lf 96217938927759)) (node (lf 11745452171) (lf 810734799580200990) (lf 11745452171) (lf 11745452171)) (node (lf 5167996941) (lf 1080981565829988430) (lf 5167996941) (lf 5167996941)) (node (lf 1941733) (lf 1153002877996924942) (lf 1941733) (lf 1941733))) (node (node (lf 711652314142883974) (lf 1035914784774340638) (lf 8560081975002093977638) (lf 711652314142883974)) (node (lf 3959857203) (lf 918829986595913774) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1022418280012775438) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523800679) (lf 999877188910809102) (lf 8523800679) (lf 8523800679))) (node (node (lf 103364831690892) (lf 119855693643830) (lf 846777891189915704) (lf 103364831690892)) (node (lf 9224227824150620029082) (lf 9298077846437966217268) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376054815) (lf 124805710577702) (lf 6376054815) (lf 6376054815)) (node (lf 9408965512754617893054) (lf 1153040261795479572) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1187975) (lf 3309881) (lf 1153049058022850582) (lf 1187975)) (node (lf 15369314469) (lf 1135024762768031830) (lf 15369314469) (lf 15369314469)) (node (lf 15369543875) (lf 8043744288718243676218) (lf 15369543875) (lf 15369543875)) (node (lf 15638257833) (lf 6493974566855176880140) (lf 15638257833) (lf 15638257833))) (node (node (lf 270353) (lf 3441009) (lf 7010609512704666730528) (lf 270353)) (node (lf 15906152589) (lf 1144001175226859550) (lf 15906152589) (lf 15906152589)) (node (lf 5302181903) (lf 8855419057754612645974) (lf 5302181903) (lf 5302181903)) (node (lf 16175194287) (lf 6493947546356924235790) (lf 16175194287) (lf 16175194287))) (node (node (lf 10268893333) (lf 918829990421299246) (lf 7305766428382346068006) (lf 10268893333)) (node (lf 93091568025198314593337380) (lf 918829986730311726) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068487) (lf 1044959918052671508) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577798329) (lf 6493974571253223391252) (lf 16577798329) (lf 16577798329))) (node (node (lf 52228882915351) (lf 102263507501114) (lf 140749837140024) (lf 52228882915351)) (node (lf 16980091061) (lf 8855464075059188760628) (lf 16980091061) (lf 16980091061)) (node (lf 140202699612319) (lf 124806918537272) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227913) (lf 6789122477532624715798) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548875) (lf 3293461) (lf 7305658333195195957270) (lf 548875)) (node (lf 122608365609119) (lf 112155421147143) (lf 140750105575484) (lf 122608365609119)) (node (lf 69823216672815) (lf 1080976068271767606) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876195) (lf 124807723843652) (lf 1876195) (lf 1876195))) (node (node (lf 9597722763) (lf 3342661) (lf 8191210137324945391642) (lf 9597722763)) (node (lf 3288670245) (lf 1080989263820882020) (lf 3288670245) (lf 3288670245)) (node (lf 598087) (lf 9372080998813587701818) (lf 598087) (lf 598087)) (node (lf 1958125) (lf 8560117989505461846028) (lf 1958125) (lf 1958125))) (node (node (lf 14161207443) (lf 3383707) (lf 972865486616985632) (lf 14161207443)) (node (lf 105015240155303) (lf 1134993975838097438) (lf 105015240155303) (lf 105015240155303)) (node (lf 5839151171) (lf 9298194966416557129828) (lf 5839151171) (lf 5839151171)) (node (lf 1153054011731804336) (lf 8191102044336818536462) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 10671579275) (lf 98964972421172) (lf 828759094633889840) (lf 10671579275)) (node (lf 34638307581975) (lf 9371972905825460846638) (lf 34638307581975) (lf 34638307581975)) (node (lf 52233044189211) (lf 1022418281220735008) (lf 52233044189211) (lf 52233044189211)) (node (lf 2072701) (lf 6789194534027151147028) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3195173) (lf 828744800982728726) (lf 1597587)) (node (lf 8191210140077751713934) (lf 1135019264605519879) (lf 8560181070686570725444) (lf 8191210140077751713934)) (node (lf 4228325425) (lf 1035947767908483126) (lf 4228325425) (lf 4228325425)) (node (lf 1062975421309026468) (lf 138003608223836) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 13758472331) (lf 3211609) (lf 7231862355198526914592) (lf 13758472331)) (node (lf 1400875) (lf 1144052852743716988) (lf 1400875) (lf 1400875)) (node (lf 6107537483) (lf 9371927886321861476428) (lf 6107537483) (lf 6107537483)) (node (lf 7584194661) (lf 999876089399181324) (lf 7584194661) (lf 7584194661))) (node (node (lf 12147957909) (lf 837756401169678366) (lf 828752497564123172) (lf 12147957909)) (node (lf 7583703057) (lf 9298239963929923944478) (lf 7583703057) (lf 7583703057)) (node (lf 14564237461) (lf 1022425976460066828) (lf 14564237461) (lf 14564237461)) (node (lf 2023603) (lf 1153024868229808142) (lf 2023603) (lf 2023603))) (node (node (lf 10805797005) (lf 1080962874132037639) (lf 8560172052492199690288) (lf 10805797005)) (node (lf 34638710399003) (lf 8043618184630142189620) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956382669815962) (lf 1022425978070679588) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457101795695841518534718) (lf 8191201126827155750932) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1171591) (lf 3375413) (lf 891795195766030358) (lf 1171591)) (node (lf 12013854883) (lf 131950321729614) (lf 999917870841036888) (lf 12013854883)) (node (lf 13624713411) (lf 8412634134196832010298) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 8559955859918876213260) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 783705509597364358) (lf 3408231) (lf 792721501521838112) (lf 783705509597364358)) (node (lf 12685025451) (lf 8855247890182446678046) (lf 12685025451) (lf 12685025451)) (node (lf 51132458639373) (lf 1080983764853276750) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211047) (lf 6124994650483552600078) (lf 7584211047) (lf 7584211047))) (node (node (lf 963857191810515078) (lf 1080950781048127518) (lf 7231952430489609371686) (lf 963857191810515078)) (node (lf 12550840499) (lf 1080959575597170734) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038389123694614) (lf 1022425976594284558) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 7986798647) (lf 1153049057485979662) (lf 7986798647) (lf 7986798647))) (node (node (lf 18144022454295) (lf 131948911968261) (lf 7969849224932702535736) (lf 18144022454295)) (node (lf 1548349) (lf 1080962874132250676) (lf 1548349) (lf 1548349)) (node (lf 52232909938767) (lf 1022418282294476848) (lf 52232909938767) (lf 52232909938767)) (node (lf 17249050865) (lf 1153043560330412052) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1187973) (lf 3473723) (lf 6789122479731647971354) (lf 1187973)) (node (lf 56628540203047) (lf 1026940570734198874) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412634141899923931268) (lf 9298122885732774887482) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175145161) (lf 720652912367501324) (lf 16175145161) (lf 16175145161))) (node (node (lf 11879456911) (lf 3391859) (lf 8191201133424225517600) (lf 11879456911)) (node (lf 1062946280492531852) (lf 8043618172535514284062) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 5302231113) (lf 9298185951520720978006) (lf 5302231113) (lf 5302231113)) (node (lf 1974385) (lf 6125039686479826386958) (lf 1974385) (lf 1974385))) (node (node (lf 10805780629) (lf 963865986695086126) (lf 1153029267886997542) (lf 10805780629)) (node (lf 101716973740197) (lf 8855355985369596788782) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061571270) (lf 1022408384944848918) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17248755897) (lf 7231844334202947633172) (lf 17248755897) (lf 17248755897))) (node (node (lf 34636696838159) (lf 981886982274367546) (lf 7231979464182001549372) (lf 34636696838159)) (node (lf 4228341807) (lf 9371981916323250487348) (lf 4228341807) (lf 4228341807)) (node (lf 1144036915530088606) (lf 140752723574840) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3178765) (lf 7305631311597431685142) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1138821) (lf 3227927) (lf 1153012774138593302) (lf 1138821)) (node (lf 105014032031887) (lf 963882476215304199) (lf 882809986743828542) (lf 105014032031887)) (node (lf 140200551866543) (lf 119852807864374) (lf 140200551866543) (lf 140200551866543)) (node (lf 1876069) (lf 140754334285892) (lf 1876069) (lf 1876069))) (node (node (lf 10403045515) (lf 3457357) (lf 891797394789285914) (lf 10403045515)) (node (lf 7046832169) (lf 1144039658738401380) (lf 7046832169) (lf 7046832169)) (node (lf 7047028805) (lf 1035940071326990412) (lf 7047028805) (lf 7047028805)) (node (lf 1941675) (lf 8560136003903971360780) (lf 1941675) (lf 1941675))) (node (node (lf 1220629) (lf 3506559) (lf 999887084515459104) (lf 1220629)) (node (lf 131403519221903) (lf 9298122870339612098590) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761491) (lf 9372081021903331885156) (lf 1761491) (lf 1761491)) (node (lf 958547) (lf 7010555459613533536270) (lf 958547) (lf 958547))) (node (node (lf 14698111123) (lf 918833289090400308) (lf 7010609521500759752752) (lf 14698111123)) (node (lf 93696104730988573316399126) (lf 9372080992216517935150) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357961242) (lf 1022424878290599968) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020088513050675216444) (lf 792714904452071444) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 172037) (lf 3162407) (lf 7010609507207108591638) (lf 172037)) (node (lf 270367) (lf 1144026463994478599) (lf 140750642446404) (lf 270367)) (node (lf 4094107681) (lf 1080989262411497526) (lf 4094107681) (lf 4094107681)) (node (lf 108203214782563847118798886) (lf 140752723886174) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1171471) (lf 3440987) (lf 6789149504627947126816) (lf 1171471)) (node (lf 3959775267) (lf 783713201815928862) (lf 3959775267) (lf 3959775267)) (node (lf 6107521035) (lf 9371972922318135263308) (lf 6107521035) (lf 6107521035)) (node (lf 7315693645) (lf 1153043559793541132) (lf 7315693645) (lf 7315693645))) (node (node (lf 47830836387863) (lf 86866653331463) (lf 8560136017098110894116) (lf 47830836387863)) (node (lf 16174686383) (lf 7527082325669036064814) (lf 16174686383) (lf 16174686383)) (node (lf 14094467220) (lf 1044959917515800588) (lf 14094467220) (lf 14094467220)) (node (lf 1859795) (lf 1153025967741452302) (lf 1859795) (lf 1859795))) (node (node (lf 12684845197) (lf 1144013270325116980) (lf 8191327243009885143088) (lf 12684845197)) (node (lf 94905178124558541550600218) (lf 9297996781644673400884) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369933) (lf 1022413883576811558) (lf 8389369933) (lf 8389369933)) (node (lf 141304358887647) (lf 855765299235373076) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 335879) (lf 3359031) (lf 8191327228716233981974) (lf 335879)) (node (lf 10773132748219717271556) (lf 139647037456462) (lf 1153049062452035672) (lf 10773132748219717271556)) (node (lf 8338874188302428700867) (lf 9371864826031473524794) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282128667113555558440) (lf 6789077436038792790028) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1140973581) (lf 3539303) (lf 6936804522011184791584) (lf 1140973581)) (node (lf 12684976269) (lf 918821190502891550) (lf 12684976269) (lf 12684976269)) (node (lf 129756131049668) (lf 1135032458745249870) (lf 129756131049668) (lf 129756131049668)) (node (lf 8523735143) (lf 7010438366023221690382) (lf 8523735143) (lf 8523735143))) (node (node (lf 3825410071) (lf 1144001175697211422) (lf 1153022670817132582) (lf 3825410071)) (node (lf 12550824083) (lf 837765193437495342) (lf 12550824083) (lf 12550824083)) (node (lf 135804653084887) (lf 140752723230734) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023639) (lf 6936651393026784149524) (lf 2023639) (lf 2023639))) (node (node (lf 18144022421519) (lf 138547391594550) (lf 882806688208945208) (lf 18144022421519)) (node (lf 8389107765) (lf 8855401024664405458996) (lf 8389107765) (lf 8389107765)) (node (lf 52232909873183) (lf 124806381666352) (lf 52232909873183) (lf 52232909873183)) (node (lf 3293443) (lf 7010456384819777716246) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1253521) (lf 3350935) (lf 8191075029336124031002) (lf 1253521)) (node (lf 127005338443943) (lf 1035947770123173978) (lf 127005338443943) (lf 127005338443943)) (node (lf 98530627489893313900199942) (lf 8855419042361449857082) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893027) (lf 7231862344203410636812) (lf 893027) (lf 893027))) (node (node (lf 792721505079378060) (lf 3252619) (lf 7305766425083811184672) (lf 792721505079378060)) (node (lf 1433647) (lf 9297996769550045495326) (lf 1433647) (lf 1433647)) (node (lf 7583948873) (lf 9372026971011221946454) (lf 7583948873) (lf 7583948873)) (node (lf 13577312605488510992432) (lf 7010483402019495477262) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14563942553) (lf 1026916381478387758) (lf 8560262118987189125158) (lf 14563942553)) (node (lf 99517816152213) (lf 981880382318821422) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076798002144061472918) (lf 1022425977131155478) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140753998905528) (lf 8191075026037589147668) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 86441664369572614550798358) (lf 1035930177802911802) (lf 8191210156016643063868) (lf 86441664369572614550798358)) (node (lf 4228309023) (lf 102259816349750) (lf 4228309023) (lf 4228309023)) (node (lf 778333) (lf 124807186972732) (lf 778333) (lf 778333)) (node (lf 3293453) (lf 8560009908611962896406) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138823) (lf 3195163) (lf 7231916392896497319958) (lf 1138823)) (node (lf 122606218043535) (lf 1026932874152804428) (lf 1153030369009254462) (lf 122606218043535)) (node (lf 139650796044462) (lf 139646433083446) (lf 139650796044462) (lf 139650796044462)) (node (lf 107598678076773038304280612) (lf 1044959921408114758) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13624369291) (lf 3178833) (lf 140747823874074) (lf 13624369291)) (node (lf 12416524455) (lf 1135033558995271782) (lf 12416524455) (lf 12416524455)) (node (lf 13490512069) (lf 8043744298613848326220) (lf 13490512069) (lf 13490512069)) (node (lf 1958059) (lf 1153025967607234572) (lf 1958059) (lf 1958059))) (node (node (lf 1243022085866012676) (lf 9060335621) (lf 1153049058693939232) (lf 1243022085866012676)) (node (lf 8781442908838841073806) (lf 8855419026968287068190) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14698602707) (lf 124807724097604) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 7010591488410552565774) (lf 974899) (lf 974899))) (node (node (lf 102815008776339) (lf 981883683739484212) (lf 8560136023695180660784) (lf 102815008776339)) (node (lf 3825655849) (lf 1026919677798301748) (lf 3825655849) (lf 3825655849)) (node (lf 122610245066955) (lf 1022439171941974048) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153060609606910140) (lf 6936804515414115024916) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 1220741) (lf 3408175) (lf 8560136009401529499670) (lf 1220741)) (node (lf 10805829777) (lf 119852807864325) (lf 8191327255104513048646) (lf 10805829777)) (node (lf 1441185969646010400) (lf 1135033558256894006) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 9076870068535266394310) (lf 5903597691702104670220) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81605370651179753903570950) (lf 3318163) (lf 8560036935707285307424) (lf 81605370651179753903570950)) (node (lf 1532075) (lf 9371729702649489375262) (lf 1532075) (lf 1532075)) (node (lf 14698504387) (lf 9298239989218691383372) (lf 14698504387) (lf 14698504387)) (node (lf 16175177933) (lf 6051198666989325418510) (lf 16175177933) (lf 16175177933))) (node (node (lf 84023517438318590189256710) (lf 981871589245796382) (lf 1153049058962374692) (lf 84023517438318590189256710)) (node (lf 16174686353) (lf 8855247898978539700270) (lf 16174686353) (lf 16174686353)) (node (lf 52232775720983) (lf 1022399588314824718) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566565) (lf 1153030365788028942) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684796045) (lf 112159112134710) (lf 8560289146082511536176) (lf 12684796045)) (node (lf 103916399648923) (lf 8043699249423435006004) (lf 103916399648923) (lf 103916399648923)) (node (lf 8523604059) (lf 1130507971215212582) (lf 8523604059) (lf 8523604059)) (node (lf 9445881521099734106334) (lf 1153029266679037972) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 598041) (lf 3506487) (lf 1044917583902113814) (lf 598041)) (node (lf 12148056227) (lf 1026938371845161046) (lf 12148056227) (lf 12148056227)) (node (lf 11953940559313576148996) (lf 1035930175722340410) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15638257893) (lf 1153003977374351372) (lf 15638257893) (lf 15638257893))) (node (node (lf 2214731789) (lf 3457387) (lf 828750298540867616) (lf 2214731789)) (node (lf 15906349233) (lf 1026907583170396190) (lf 15906349233) (lf 15906349233)) (node (lf 1062962225558880396) (lf 1135039055815114830) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8523735087) (lf 8191029986742780477454) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972893717) (lf 95666437537838) (lf 8191201136722760400934) (lf 5972893717)) (node (lf 33538930286613) (lf 8486340039101441851438) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415255) (lf 1022418280415428628) (lf 135804250415255) (lf 135804250415255)) (node (lf 17249001705) (lf 8559982885914686996500) (lf 17249001705) (lf 17249001705))) (node (node (lf 52229017165839) (lf 139646432886791) (lf 8560181064089500958776) (lf 52229017165839)) (node (lf 1548475) (lf 8486484157588052852788) (lf 1548475) (lf 1548475)) (node (lf 69825364418591) (lf 1022420481854636088) (lf 69825364418591) (lf 69825364418591)) (node (lf 3547567) (lf 1153006177068728342) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646745) (lf 3473729) (lf 6789194537325686030362) (lf 1646745)) (node (lf 1035920284480454790) (lf 1135026961791287386) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023044291) (lf 8855464078357723643962) (lf 127008023044291) (lf 127008023044291)) (node (lf 909411) (lf 6789194529629104635916) (lf 909411) (lf 909411))) (node (node (lf 1812127763) (lf 3375485) (lf 8560145022098342395936) (lf 1812127763)) (node (lf 61026184060967) (lf 8043699237328807100446) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583932489) (lf 9371972930014716657754) (lf 7583932489) (lf 7583932489)) (node (lf 141303419347177) (lf 720654011879129102) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 50031738740763) (lf 1080959575597105157) (lf 140748629180454) (lf 50031738740763)) (node (lf 846777897163571364) (lf 8043744282121173909550) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 5973401625) (lf 1022405086678351898) (lf 5973401625) (lf 5973401625)) (node (lf 1024123) (lf 6789140490831622602772) (lf 1024123) (lf 1024123))) (node (node (lf 88521357615247) (lf 1080966172666970119) (lf 8560172059089269456956) (lf 88521357615247)) (node (lf 8523341855) (lf 1035930175722176566) (lf 8523341855) (lf 8523341855)) (node (lf 778273) (lf 140754334220348) (lf 778273) (lf 778273)) (node (lf 3244303) (lf 6936714444521079078934) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p39045 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a6c38353bd87fa25da418c8f710614eee54a8a9701054ee6398869b0cd21c2416c862aa76f1df43c48d170f1633f43c68c8107e61ca49db87770eea19243308d0f19ae1d1c36b860d0baa1ebc48a88eb11a64dec2c18ceea76f0f3c34d870d064e0e643c48d170f1a32041f9878b19fa1a6c38386611a1e1b5c3d693b5a4e210f29d9c17901054ec62ea8cc8a75f0cdc9d6c6e706414eae1db93a30b394ea628f845309014e9e0c8926b87be49aa9d2c35706aa12e29a0c7890dda4d029d1c873110622f29d0c7890eb21ba43e0539f8f0a10149a9537d8ea24df23cec78b0f394e763c3879c8f5b1e0c2df87aca73703d412048a991f222a29ccc5190b4d2276463889ca72f220c439539590ba4e4e47588d2a5f31e1420292f8a7231e141a4840307651eb61f987ac90d32434434938f8f021ea438f83b2a71b4a8447f53878f0a0fb497c459b8f0a0fc40bf9387076a1a2c2cd538b8a1a16ec2ca53898f0a05fc2e08598a70f0fc493953859206230a981c60d26054e0e3a386d70f4d4e0607780cca6ff1a8439b85aca6fb04ec1cb537b88ea18d2994c8c526514de62328032a6ef192c37b532f894e020a932c4bb24c9499e3c692630796499c1aa8357265d207647d881ca5cb4b9403152638f1a1aa416482cb24c5219e45f8866a6eb1afc38348df8da21e9a346c8df0d194dce37287bea6e31b9c18e536f8eb61efa9b6c47524954dae3bf87490f554cb63c6873b06aa0d5c99685aea6d31e342d4873b07991f663ec8900a62b1e0c25786b926291f8639f87e111fe1e529b3c2c50d554d9623684d6a6c71cec29953618f1a0b1420b86ed078a1cbc3e3535d8d9a4d729afc2bf07be4d7605a82f09167243c45953298f0616642cb868326514d6e3c087aca6b31b743d653579202240c43d5355827641129a9c74b0f5523163bf890d12221f843ec88ff116a4d4a3eec7dd11894d4e2cc85970cf61c5c3c953518216053a9a7c6d10e961e9a9a6c51b0a3a00ca9a5c78d08321f1a2bbc13b081a09bc80545718aee1cb42b853498dbe1e043a5840f0f514d1e3c08793268b21149a1c7810e8e1b5c3d446398c1a18e29a0c4170f814cfe150829b0c554cf6308861504f9237645988dd0b2a1c84346533b8fc2237434653398d1a23fc48788dc91771f7445d53378d7216d499ac5d50f024ccc3c988ff0fc222cc486928ea667175425986dd0f021c4c38b87a724c21652998c90311694cbe260932d897e00ca25cc4bd097200ca930d2611169115604f8455022600ca995d30712254ca638e87a6a64f184c30a8032a64b147c2f285aea6471d242ed87a6912f23ac44b5321833e068c019531f8dee4c76480890311c94c6e93788e2a633145c2ba53178d9a4b3298ac9110fb222d448687e111fe16d43c987170b294c4e36893118f021ea2979c78d25e54c3e1278282a61b183c36392cca5db02d41774845a5de24323efc7df10891f6e3c087af12261f6c42d89110fb221ac159834925da0ecc985c43507254c26420930791f22342982c2b306094c0e23a8638a60305fc83b52ff91a623ac45552fd81e60d02976c7af25da0c1297dc0b505e54be61a483b28f4f1e043d352f7837e14ca97ac2b306560c12979c19107994bc645992ef921e23fa421c8eb10854bb642188eb12294bae06980d1004e01dc0a452e984f61bac13f52e780a609ec37592b0a5cb23843f452e3889a120a970c0410536091c135418b80a60a74187827a8313147c2d441098316002c0c441078212041c39e52df869e0f1296ec72f0e7615ba2a8c5510aae1cf296dd2db21860a6486952db852a0a5c87152d9807e05c404152d78c76128c96052d5a59a1aac3c581aaa5a70a7414d82eca5a3126c24a9104a59f497c243849f09ad4b363c682bf0d554b0602992c0a597014c14f8082a59306cc0db8f6a80030034000829104ad4b1e2d186aaa58b0aec36692c389761aaa960c27f0062121295fc5670ac21cf295ec0550946020a88fc6f5223d3dde7bd87bb1eed4aee30887890eb21cf295cc38507554ade0d681b107094ad636682ec905f23f441752b185364ac2959c17504814ac6029824704fd4abe07880f51cfd4ab6029829d05014aae4358903104d4aa63f088ff0f354a9e3bf886910e21f843ee88ff1176165c2cc87170cf61e6a2cdc7250b354a963c0874b08221eba951c1a50f3619de47f87e110d223b41d986890e4d069633b867d0e4e0ecc47888f910d906860d081a500654a864878868a4c31f6448851efa4c216ba749d1ef09963a4a94fc39b087d4a761a783848f471e1c3d1529b8d964a663c383e90f454a5e3078628a52b205c47b87fea5271e2c25d85aca52304c40e2528f8f021b7425987a70e3a1652440c7df11014a3693788c083ef04ec0fb528b8f3219f41d9528984d24a1e307846d0c5d4a163c682bf07954a0e05a846d0976137a940c781250149ee3c0927b0fc223fc93b886b0fb22444940c7ab0f5a1c4c33a8794a4ef0ed438c9276a4ff244493ec90310d549ee3c08869121a0ed438f87aaa4f30d1c1d95277876e19f43ca52758f0222cc45a87e10fb223fc48887930cea1e9a939c78302fe0eda938c87924df243c486526d82620e02935c2bf079149a63c386cb0f45499e2d6873b0795499628c85aca4c716b4930c5250a4e00ca92fc4510911) (q (ReplayFast.packedGroup 6 0x1d4c89084190481507ea0e8753224200fc020941f11a22572a0fc06500e6006c13d9415007e0104a0f88d1134e09bc8608419046e249aa0fc03f008223444c7541d807e010446889b6a24b2104021862900ca006c039827b282a4494a0e941ea4e349c421f541f8f4a01c41ad80730756107c3a083d7281e506c1cd91d4a83b01c41ad807307561d041eb941d12ee257c4bd86b507f24d12a0ec3d70e820ff4a0d839b07be4732a0dc9cb139a1ad49a2512580ca01cc00d827b282a010c314807100de1ca4892941b0ea64dcc890820f0481506e038835b00e60eac032801b04f627744c58a951c572a841fa83450736182c36d874f04de38ac1c9864910c218dc44188d6a24b0194039801b04f65054038835b07561ca43be941b13ba107c4c58aa107ea4492a0dc75326e6448420e821b283300fc01e81c2a82f0acc9c347978efe1e5a93cc2b324f1505633087551be1504e2619411859e1aaa977c26d064e0c12434c79525de21a244dc8eb1135503e1fe83f312c550362e887a6a817242c440843ca68b1dfc9a287948aa7154c39e484190d621029f8c6a909bd45361ac873ca24b09bc1cd914c8efb00f4020877c944700fc02088d1869e0f741c2486b807a010419b82bb05dd21065118661153a261c36d8649008618a4548860b0e5244944eb874f04de18dc46788d111a6240c47c88eb10d6210442e940913664fc44c3803d00820c9c18282af05660bcc1ed8a02a8130d141cd8392a80f1a7c38654058e7614d2a01c84310dd44961fe91250ea62aba9f8c03d00820bbc17a82af057e0f3c501938713ad288e51180411b6a288c0218629152238549dfc61b1c754aa61438dc8a2df4fc4031516d861a0c4c1e6514f80c64fc4054512787be280a3bec2bf0ef944961f583fd155e448637287c09c570104021912122aa186c8a74df18dc6190253fc5e926e5288e0218629152201c4037801900ca1ca45118aaf0ea64dcc37287730f8215ec53f8951048208dc4eb81471be204ec2c18a669c2f4a8443c4df18082010c7fb8fed0c363f8253fc5b90c16019400d801d0082010c03980750bce17a420d8a7f14ce294c240898704f6275c28686e10c7e2a7423a826f25fe449430d916c9447288c5294dbf8c16010402191270c6e186c8b74da594fe34f628c85369447172451186e70e0d288e36e8781130e275c3a5840f0f5e2444481886b130e00f402087070d3e0bcc51183cf14060acc97c46298c1e19a43144a23807a01043bec3df05e51ca6394877d007a010c35284db1a7a28b23bec729007a010c9df86610efa1a9435a873f09b600f40218789144634f451a4a23807a010c3c5878d1a7a288c4f18a1b07e616cc9a34d7d8b0615ba466c8eb1199237695488dc9a7b385c2658d3c95271b5c31a47e791ee1f9c03148a39146018a394c72915264efc338869b0e1a1df46df8d7d2782369471587710d361c3419b8df0a76f018c9db8256a8031cfc35a860b07060e0412a83cf0c3e1e549ffc8cb11f224126f8cdf10f121e3420f84311c1138ae39493c11b4a181c71553fd82d6020a9fdc30f04f94f069e68dcd0eed204e47d88129c474e4c45c4dcd82ea4f026bec6b5009e01546e687711afa388c9fd48ef920623bc3934e239c46139c6ac53fb8e66014402a87290aea28f471585411c4535f60288d7c9b9b01443c5878927f635f46e6838d1be137360298dcca7f727244e189e127f316cc99a53f789ce4fd62a08a3c8fd31fa4031480991fa20229f9c06301464fc63f887e49007213445f8802a7df03ec09f53ed8b7616f42df8ccaa7d74f9c9f4cceb0b86334a9f3c5c50b9233129f2c16d028d4f469e88c8f07fa2d8a9e8c3f327a14f8e1f68c46a7c31d1c3a78c46a7bf0d1c1a48ba4a7bb0e549edc91327b323e442d4dbf8d3636fc38653d78e8623c647c88f10e4d214648188508ff723ec3fd53cfa762342c67185cf19f14ec69e793b119d14f3e2e885db19a136fe9df86610ce21e243c68dbf279e4f561f983f918054f4e9c9886e9b7f0cdc3c4878d191e2e5c1f78d1b156236fc62352ff8e9a152497f8634a7a30fbc5cb47f191fa1fc29e7ce09066e107a9e6c177278303d4041477d8d361df471cc6690e0d1df6549869b27821df4658c2a90ce21c22549c69b0cde1c1a3bec69b0e1a38e43be878d152637fc1e989f513e632c2549ce3915222a4c65853c19c721df439487750ce219bc6ff8df1086e4f029e5c0b105e138e63be87290f1a38e46ff93cb0eee37c40bb84371b494f2e33483a9279632041e88be8a7970ea433493b987ae0f4c5d84e398e521dcc0bc87748efb1ca43be87771c724ee40bb8da4a77338e4394877d0eea19bc33893b92783369434d870d278203d404192bd009e388c6ac84e7149138e63be87290eee1e2c3c485ff1c714f263f888fd102933962df8ce4a78f162c3bb4e398b0617ac71c53c594e229bc0414dbf84de1e243c6841f1b7d4f0e0318259276f20bc3f24dbf850236fa97bd27d10b11df63be869b0e191fa63f4811b11c220323bed3bf0ee21ccc97b93b9277e1dc471583270cc20e649db83cf0d4a34f426e877c91471f9c47b88a299630cfc041477d8efa32c435c84cd0f322404481887b0c0e1112658c7890f1a32c46278cb707e64ed49a153c18d4a010c01e84db1c2e34f42658a1ea77f) (ReplayFast.packedGroup 6 0xd405240a9806a02a20a0c049028104fe024813e827b012409e411d806e047205ec0470179030602380c0817f011c05f40c5808e0312061c047018509ce025827284eb012c13a4271809609c2090c0370241118601d8460823f00dc08f411b806e046a23cc04d08f111de02684768f571e043d546378c1a18da463c90311911fae48787ea90af243c42b4825921e209200ac8e10029222e470888a9077238441d483391c220ca3fac8e10fe9224e47088d890972384425480191c22002444c8e11125220e47b8888907323dc41c481791ee205a405c8f710152186441886090ab220c42a482b910620aa456c8c7115920a646388288d1b23ac34648cb91d623a2429c8f910a5223e47c88ca90ef21dc44748a590ee229244ac877112922fe45f88da909b22fc426483d917e20f241ac8bf10691f4e47e87d2910f23f4443481f91fa207a41bc8fb106d1c9e47a87268fdb23cc39347eb91da1c9a031c7ed00c51f963f580628fc71f9403147d58fc6018a00ac7d500291f5e3eb80148fa71f4c00a487390e6220c48c87aea85b1764205817f076a1c943c083b70d161c7c34287af116b244448188b50b394d663c0935887671e141d943b98f0a0ee21dac78507691e4e3bf87928f371dfc3cd47998efe1e623d7c7810f5d16663c185988b3b1e0c2ce45958f0616522cbc7830b2d187e305861e8c43182c31046238c16188aa14c05528594f960279428a70301449f2485b8f12216a890c78922414d7e02793809be318446f847878d9a4d7a394c7870e514ea602a93a8a4d71e3493553a78f1a4e9a9d7c2bb275d4dce3c49372a6df1e249b7530f80a64c3a973c29b25cd4ba602992e8a67f183c99f52e380aa4b8a9a8c05126a14c8e36e9322a64b1e2c99241898f16062296fc78d25bd4b5e15092d684f7014c13d427d80a609f213fc05304fd0a0e0298282890b0154242448980aa1222241c0550905120602a8480890f0154243525f80aa497a3e1c7890f851f063c487c08f8b1e243e247bf8f121efa3e3c7890f8d0a0602982808b571e2c2d545a98f1616a21e6c78d079916be3c585ae8b4f1e2c2d345ad8f1616b29ccc78b27311e863c387a084a7185412944578c26115a067c04f019d034e02780d28c8f1844323414980a205220a5c0510295053e028814e829b01440a640d1809e0342065c04f0195033602780cc828f01440a3462b8c1e18aa316c60f0c59191630886448c87184432146418c22190231fc6110c7d09ae020826a88df010c23743c58f1a0f121e3c78d078d0f263c683c887971e341e5462f8c1e18ba3cfc7870f3d50963bf9424a83b1dfca0e52658f16499253ac04114e918a635d862890d71b04435537f8f164dfa99ec053267951163a98774a887026c355411980c6046440487e4a8831bd48c2543f890a184c229873ca87b1cf408a9436a8771a8c16582c90e7a14862908523006550e68798607241550de35186a101424c9aa1ad0f3239a10ec8d05433805e009c26154318dae18daa17c7390e761aac2ba942d88a2120aa15c72b0ee550a604d80cca84f013c029831ea84b1e0c3c28c78a847183c3158775054a2a52a0fc6690ee550763c187811a15449689280550ae1343e305860d1a1d506e3a3874919e5505679b82fd22d54e163ab85830eed4d0615f83df035e0bc28b2c5830ae144963ab85710ae6114c24151238b9216fc66850f782da05ac3bb4dbf8e5e2a563b9877502f20eaa546c5190e7929d6035802304d5269e87b84e71ded263e2c4877292f7183436d874f12f5257e159840912bd24069c2890092f709bc31b495f8dbe21a63bf8868921b1cfc35a87958efe1e5246ec6112829216e3a9912080cb21ac032484190da23e442d83948f531d4c9a040659082010c31487290f521df4395861100ca448454a940f1c0d01960328073267a1cac30883eb083e10749b98a7f0b72083c10d85e711ba25dc4e58a8d04de372a46ed3d300ca01cc99e86110efe1cfc6e588dd12be258c4bd896f283e25ca46ec77f11ba09bc4fb8a7522ca2982469c3cf05e51f8601f80411ac236ac1b08dde8f53210402186290e52449489188d30f4a019400d8073281e09ec20f941522d61ea44bb896312f61ad439f83d326891ea63d483d313ee09bc4dd47a98dbe1dfca0d874b04de1ea4546890d0d6a1f82469d123008618a4032801b00e609eca0a88d307f20ff44af48d380ca01cc00d827b11a625dc4bd895d0d6a1cfca1083cf2689234e4698a23134d234e36f87472686245447588d3131e50841e7941c931f26844c7826f1b7d508601f8041253950769a1891511d6234c3a386df283609bc6df916307ba2682a0dc9cb0e7e506a891d41d00ca01cc00d827b282a010c3148a950ea64dcc89085b907d6107453f821b0bce083c3bf93d3224625dc4af896312f625cc4b7873f283f0d243a7850d0b664a8a891d3d300ca01d400e848500e6006c13d877f11ba448c54689f714ea298439f9165869214342d987512545448e9e9826f22ca448a9e9c03f007a0f3c0e0516587c6458a891c99d133211d48ba48dd8efe272c4e689c7138226ec35a873f0db612cc1e982b30b66237254ac06500e6006c13d8041008627744c58a951542107c50383f50c161b6c3a7826f22ca448c1e982b30c364e1c9e98636a83b01c4037941f283a))) (q (ReplayFast.packedGroup 6 0x49bc2ca86830f4d529e3248772a577197c95d54479176165a95dc63f0c8a1a3c375933f294e09ea61ec5190a61274e05c875518364aec6228c3d0f1616e430885f30a3e1cf4a5694b11886511c2c189d2a96330dc57186b50e7e0ffc84c9359295f21143ca54ad8eaa197c3b985550c7e191434786eb267e51fa4e9c9d3270952ae375863ea95306742d654a7848e18aaa52c54904da11c432354a3868e0f54a505401889a120295dcc3d0bc602e49d087591836184495d8c37251e310c35a873f120650041a1851907d627544e8926502f60f040888c0129420f545d1819b26f304c41a893790a6d52863ca949fa71a0ed295dc7590cbe4aec3b9949d8dd21d6425084a90c7d4aee37487590cbe1dd431f8641053e1204229844d257618b41b78dbea937145c2985495839e412261ecc1b017217c42f687890eb21ba461e807b00fe020423e8647292a02e43ac86e90c8e4e845718319048208dca4cd10d09ce3c12a4ac0b90c22525261ecc1b0be230f42f6549584f6093ca48c5170e795226150827a987b02e43ac8789186212cc30894892922310c3b987770cbe145c4e9c9d308fe30f2a48c0b915c616cca4885612929525e4848792a92b16cc3ac87890c221dcc3bb873d0c92199c32f8c370d6a1cfc3c9890711fe2334459861d271211646008535069e524e0b883aaa92302e437487590f1216e4308863f0cbe30dc35a873f0f2623fc45985950a16274c9c2548981721ba43ac85550c7e1dc49c2547f849e09ea61ed44d08de14c24e9c73d0aea04347e149cf9106118244ed3310b2902e660d8ae328a251fc05c8c3d113a30c4a4084bb139e309c23a924b0912114c2d349cf80fe1d5c2c2851f0ae64dec2d7489d987a306c36c8ae328a251fc05c848b00fe18344e789d329021314a448c27029a1d3423a9065113a492c09b8a930c72122424f828d088e48e427d948f88b621dc031548d8d864e72a45c4a109461dcaa3fd48b188651fc60d548b8b7202e403f8c3d2912309c0a68589291631142f7938312221f64a468c0f0b6e1ae484c8798a91b14642348530a9171624040807f00f627445718753131e4af41208237222a44342a08ff8a91302e4a23c9d10eae1614040807f00f6145c4c792bd094e511a235c6c508d64a5aa43c8ef12211fb645d87eca90b025c06554478a6a15d4a22c103028d4db60858fc382d6051a05ccae328a202e49b68ae328a202e4a228c3d288e3f0c6225481981e13c460d544795c6516c60d8b4f288e02ec03b80d11e9950be15686728173511457180b9188a16e461e8fc3a706246444083991f8630c460d823707fe10fca409099879e0f5c1e98ba3180206741a792849f8730f49c1891911020e6411b83ff088610fc19383cf1f861e846214fc3a62a0f4c6078787180102e6a178c27288a30f45718c1b090e11d411b910d02ea053412084fb09e2415403c80ed01e204dc1d58f3f1d4e0d6c05c81e3014a42643f981ad101604847e154838b1a17b2a17d44515c6306ca179481988651fea269400a8630f741e5542f8bc630c42d98c1b09661d6c3c485b913aa51f49c485950b323004285817b0b061dcc15686730c1e50c439e82bf24d60d3c3de88e9285d51f645d890909e2303c366947b0e821cfc5d19289186d51ee36687970f260f3c1e983d70d6a30045d18c37016a0afc13482f2a8f30aa41d5489d8966143446788d526622274456859d09da078c2a754778fca20f4138547586420c8c161827ea8e7152445488b6a8e30b141e24873881621cca16546f812e034aa35d0490a824892a34d2f10f355116571945128d24db4a348ae3288a01f4a358c450bde51bc621939d0d8619cc2c5877aa8df514461e938312221f6403e858b278e1dec397867328da303c2db86b928ae1e643a083cf174604bc1c0546d8a3211b4298546ba88a1d4c9e347d38fa61ff2a34d4450eae161c3bb5467812e0332a32c6ed28c71d4c3df54618af61deaa2ec4bb0b4d5116571944528b9517e2d884af11d55176a28938526d9516e376936ea6db306c61e8c27090e4db2a24c5b12891516615d86aaa88b51149c285f2a8af16dca2ac6b90f254d4e3629352a88b4e142f68c3d1836309c23a848715c608dc8869445048201e42788673181e4a0e3629282a8a74bc43cb54518b96306aa27c6b90b6a512c9788792a89b1b249ce544b8a1a16d4a24c4af0b29511e5a78ae3183602ec7a680d101a603b40138097223a051c85081cf20c950c6362940189e2303a9fdcf0503b23b8a9f7c2370c114eae1558672a71712cc2ca537b8216051a9a9c46d252d4bfe35c85b7268d4bee28f85a6a5d71ad43cd52cf85660ee2964c0ef01a14a8e2268484a51f1b2c9ce514f806a453a945c77f280149e63c293aa8fb710243ed52778efe4a8a8f7c77f251545b630692fe8cf31e2c8f741a58cf206926e6c77f24ed2a4e3a6937a951b01549674a7f8baa4a3a487c60d2861240e3c58a8c91fb1e348b648fb8f0a49e247cc04927dd23de3068a9291eb1e2453f48f380a64fea476c2a91b9923ae3c1938a91d305ac1d548e180a24baa46dc6cd25f523663c09352919306bc96443b78f0a0eda30ec60b0c3918d6306863484b300e412c425b8072096a12bc03904ad117601d845c88b700ec22d445f8076117a053c035014d028e01a80a2814b) (q (ReplayFast.packedGroup 6 0x5794195936f0d3a516c27c850129662d9aaf9d2a12be321e421f55ed837a0bba9e1c6f524b9194601c86510c964f0aaf4c60524b1579627c850128b61bbcaf695e926de1a74af794b32bc957be88e85f722355796a5a8c9728b62d9c07a8341053a301c13795e50bee45faaf6d1c12bd717dc8de531f8d624c7aaf4d5e90bfe4702af4c23b046e1bbcaf48341050a0aa414e85ff047608e48f591830a02141421b804b229e484c16e8eb6abd303cc07785ff1d6e3d3427c85012b61579e0408340abcb47049569182abc74a7c9ab95e18d621d041eb8794abbf1a5435482ecabbb0a4401c804902ae4b92aedc5290e79576636684deabaf046c40587fe8223044439e55d581f6046a424c80b1091574e125826a8fef160c242405f80be01740308257106a203c3fb95d1823a002c05155cb80be017400680112b95573eade8256ab9b15740a555cb81465726aad811aab8f091412c55c581fa046aae1d5ad2b65570640a95bf9012046aadec835101d56ee1c6824504e956c604395b0ab731fc43fe55b7823a55b409f55b586a600caad9c087018156c605f95adab5a1ff2ad7c0ff030e04fc40b8820ab5b1fc405255ab8112028cad4c1872b4f20743f755a5811e03ac066538fa4de4a849c755a38e361c8cad0d3112b3f49fc1d9559d857e4a141ef834f06aa0bc4179959b854609aa98fd31f0f2556661a2839b06cd53fe2d985bf29fd565e107959581ea4aca997c043265d564e90485ff21d556469ff861cab1f1c7c1d9558d811602faac5c0e701ba3bc270cc6df056621a26e2ce191b8a18cc71355898fca22fc32d45218a4215caac3c74726864cac47b55858e5e1cec2b95583822a00caac0c2b3060d4a8e24f92a2aaff091412b557d8e822f72672cce519e14d1e39f9346aaf7010c01e84daaaf31f641eb8796a9a70f2ca6983c6aaef0afc1e455758ea20fdc09d81fb09ce153aab9c169029955c607680d0aadf0474ab6c809102955ae36f87aeaad3078c77b556790a60da2aa9c3f72aa554161a29504aacb13c4651556386c239a2ab0c2c52a41557e14992e48a9704ec2a5555d878e0f24397869f0f81556e3fa880caab30d1c1e883b4aaaf01dc1a05555858a0f32458d2e51161554e09d87512a9122c64588580aaa31ae43cc554f82160522aa6c71d0d061652aa5c4f119bd55261cd83450729551e15f83df0789551648b89092a874d6c3d586750e261e4aaa0c17f07e23732a9fc23703ed54f6630953b89e2314a6e6c3d31b99529e2bd94a6aa6722f445d9397122e54caa9cc41111b154de34583b8aa6b104c3d5553388164d6c3d586850e3e0ee2a98c4132a5954be1ea88faaa5b1b7c9ad552b85760bc2a94c2bb0641549e06f80a8aa4b1bb420b87c6aa4709a41c254d587ba0d3ca6a9502aa430f7496f551f978a13c45e7550387ba540a94fc3d7253d54761eb8bc4aa370a8c1a0551989661b842765517877e1cf2a8ac793108a1eaaa1dd43b07951a1e3438594aa271d4c3e15511811e00caa87c7550c8d543623884ecaa1709a41c354698d7251a2a84c2690c55541e995897aa72b4e541c955058c1a1d3c4785503869e0f1aa80c403191953fe46287aaa9fb04c429a54fb896612bc64c54f98e821e5aa7bc7eb11fd53d63f387fea9e70d249be54cf84de45aaa65c6a905e152ee1a483b4a8fb4a9c1da545182da05325d1c8550e4d2b8e14f828081732b8ca288ba329762b8ca3e8c4507fe30c405c8ba3046e533c2d88c0f0d92532c3d183e10842423c0d890fca99f2b8ca3e8c4507fe02e45d1922708420f84a67920ca8fb51f405c54f1833a1082a77c1310a6553b63ec8826a9d71a2c2ce54c18a2e14caa5ed05d0a824912a3dc4650a6138be05a8131039502e65d194bb01721f445d18c43186216cc57185c11c5a38bc05c8753046e445ca758c270a1a52f42d994ed298251eaa76c5b30b8223fc4598595095652caa75c5170b0614cc2b9816f020e051aa74c34f0701539e2f083ff26b14a161ef9284a0af415c0eb8f42a9cb05a40a354e390121f8aa70c26929bf1b1c31754dd833a499aa6dc4bb296553660ce929297472e8ca6bd29b18854a363d5928d0c1151f63e480b8974751f405c8ae30f1e2e8c3e85365857e0f1284cc34f0e792e8e3c585b913aa27443d98c1b174616dc60784bb0a3249949b2819d0336065c60093270e7a0d0c932817b298242641f894a0974708dc84c94d712121e5c3cc87410e7e1ab435c8ba3186e4a2460754d78a321f7430484f10af6303c9328533035a06d4876490192021822a6ac3cb29a70b1421254d18d9a02d427048a391461422a67c3cf24d151f6a3e85f0a88b04b4a2254cd8d6a1cfc3c954cb8d9205fc60083e10f4551f605c947d0f92310a9b2c6ad0d6a4d9461b54c98132034aa3ec0b90f7651f2a63c2bf25bd531616494c385964d32a60c7410e7e2e8c61b935308da1daca5fc1310a7152f6607945f289e1ae445d87410e7e24245d18c370f3204c41e783d304d24a74600547d95c630c42d985b9183612cca3e8599271205ec9358c00a577097c17649d38eaa4aea05cc0b913a652eea4094b989764e6205ccc310172274ca5a8c4518365204a268c430b664cd435a8c37296f197c9a954b58eb21ba43df54b38d9a52c605a84dca4eb49d42ca867b0d061e4c42287a6a95b) (ReplayFast.packedGroup 6 0x5c9601b815f09321fa2b91c21729095c86043971f89960292b5dc6c12d755c760b6954eae3700f40788082ae3356bc0c380592e2f208c3fa80a491231234224847708b6221c448571587a20fbc47d53b58e960fe41cd93b526210c5e18683170d555c4e10a954eae23150409f570f81fa0d8408e570d82da15640a4570b8096124c31987e5107a09d2b84c03902b2012424e955eae0f121c244807b0056033ab82c287048a096ab81c5170b0614d2b80c6bf09bd026604c830d019d500624f9400adff022c05e4dd1adfe374421d8ddeadff10dc21c8dceadfb025c99356fb8d465bea6d4c04f00ce0c941a04d61846e2b0a6afcd611b52377c1b18d5eadf70bccb7182f0adf3132cb7bc0e301515bd61af815d02395bce0a996df81f604f2954c49b092a384a6d9d6df255236cab78c01104ad5bbe1b1957eaddb203408d56eb81d6023c06556e9808200f417956e781be5b9604480a2adc7183c30a959aadc308341924d61adc235841ae8d5cadc30d7c1b08daaadbf0a4c1468da6adbb00ec01c8dacadb709149db4875901621d2b6cd6d90fc5574640495d0adb3202409056d7806e00ec6b156d586fa5a8ab69c08f019d5ad637a96b4ada35b446ec82891b915b4614b828d1b6d5ade25096b6ad9f206409f56cd81ae4b92b51c60f0c2a5a8ab65d2a1109d5b2630d8d96ad8f055409f56c5809a01246bb56c38c22185413f4e258c0e181471256c18c1e1854153826aad7f0a9c17756bd8b7614342cb56bb867e1c32b5cc8bf0fc95ade30886130aaa1212b5ac2fd2bd138a671486071b455a7601f969cad6736cc6b383611bd55ac6031887708c15abe488927d07695ab61b08d64ad5737ac21d8dd8ad5336a430d8de2ad4f36746f3843b1bad5a960bc808305520a94177548b8e56522ab51c2a504d55a866d18def0876376ab4fc2ad07555a760828091264d5a6e03f807d0ce55a660cd81970065588e2e28c668acb01242b28ee28c7b1a3c34b83208acb35646ab804d00963cfc78885650c7618f43b987750aba588ab4bc24f06b1518697092c18d8e4a5a2b2c04b1e22013479f8d591aae518413f802d049e1594960814aab9b05b4ae65461809a3cfc040807d28c23d142ae8485005e052aa30c04b1e220a7c15094608adb145c28e814a8acb15942b6873cad2b3c7421d8f24a58301fc03e92c0ad270a7c13f51438606450ab48c26b25c20a9c320568f86aa0b241e2568d8c8e522431f568b8a0213e45b356898d9a0bcab43c7630e795a1607884dcad0703b4a42568180a2013c117532d8e764cb233cc6a905920b2c33c567f8a1a1672b3ec74b262159ee37186610e0d59e640088228e231d242868710a8d3512c2da9468acef52bc3d3566f8a1a59ba388c5b324e91c3e388868f0e1d2a4e3068a92aceb07bc77a567382d20522b38c73b0b42498c1e6566f8b664bc63c992f1271519461498650acdb178c3e3566b82763fd2b34c16b02994cb62d784c12659599e28f856ea81b1d24a0656658fb21e52b31c6c705e1598622c861cab6b0af416095b4acbf4e5c48c93108f971f2c3cf565d87f24c42423c29701c2028c19887f1108d4fbe2e093eeacb74c4434283b2acb31d7431f56578dca4dba5d1d599068a2e8ab2ac4a708dd594e32f8778aca316cc9c5964f917624243cc564d82fe55628b6c47522d9592e70b843cac9311b43145647848e09eaa61c73b2c2a530c1e552898d9a4a22b22c4bb097e11bab21c41103ed59063138534ac7f09a436382ec91cb231c472563d86a604941c0563b85ea0bc412f82c1006558e628c94eeac6f192c30e56358e5a1de2b19c74107aa1e52b18c19d24c958be28f9292aa131b1ca84562d91ae21841cb547f8cce51fc323562b885e48aa087c10d021e58a63b2873cac4f078cad8562586c2095ab11c16b0ed258860a5961f821e043439e4805912a2012b0ec6eb0639586eb0687d4ac3303ec08e550f8d1e1a7426d44e1aa1e19ca26cc4e10d2a1362b0bc351075558561aa82c90795584e41a888cac2300c423782612c1f1b1c315560d902620dc09e8271039a0bdc065560b81be00d402480fb0fd1582634b86a909b957ee37487c6abd31f944268330ab5b0ff41f783f5180919460258039048a19441398837105a1f54329825896ff2dfcad695e9223957be22d95c390ee1fe2ad6cb7f0bfe57baaabc07d2aad516e09e801104e12dfea2d94652bf6035407a80f101da13e42808b7f2b5a17dcb018b750b8e2adaad6cf4d23823adc19580872b852dfe3a987c32bf603b428084f901e203540e6820116fe428475b8f4d011656b4ac64b7f8ea61f0c100945b28ca57ec07a85f716fe580e19591bc96ff140427c8b7f24ca2d9aafdc7530f7e1a743e1945b2bf605dc12081cd0402081c1059602ac0f0aac3ba56058ffa1fc40515603ac0617dc280850709f23d24830909f011602fc07f87fd103e061ca5985bb1921580e85090651e9a13e428385012b1a03fc04587ff0ffa202c3f8881f014a061475b81bd0372484c7e783d1023d57eeafd9601a4aa180492c55ff86820aa4155877aabfb14640c985a8abf717ec2fb9252abf3128c24355f78e5a14ca3e2c6ed08361f12afac68f0d3a1372a2cc6cd28b156ae0f3858f2b55204643b8810abcb057cae24b7f96fe16ec2e18b7696ff2dfc2de8b74a8b7)))) (q (q (ReplayFast.packedGroup 6 0x5664428843cb0671b5437b58318cbe60be3aa86409e533ca487681d7207560b620a981090a3214443d41138936044ac15cc4707ea2e5ac14c05508fe00cac13c29f04f9609634e85aea6d3192c68d518da31a10bc21890cca31b463421990dc845b0144027822c8b574da435485aaa6bf0c749af8324a5bb4b749c08578b0472afc1fa8ae6b0434e4c31c581f87f259f2c0ec2c5082a0f32c0dc3ff0bb21eaa44ed40d0a1a174444e8910b0331b04386581785660d241378393060a6056421885ca5df1b8c38592ef1be14aee15e92bab02705ac0a45811858a4b7ac07c103029160363a5926f25424c443429386b017243447f92a124de1cfc35a94a1076e1c7c3429310b0131ad439f861eaf571b54bd55807b0065a64c02c5a90b56149c2608032b007149425f85a6abb312ec05a95d8b00312ec98b57ff84be094abfec425083e5fee0c897f9869e4a129c8c795271a4e42bfbc6c12feb0afc17657f387a60acc486938d270d5fc61e9879511fe4a841f9874b270e1a14a5757ef8dce0aec19b86c1063a4b84176466b91fe1a1433557ed857e1b0496957eb85761b0435552798bb205fc9ad87ab0d0a1a0c38e9278afd3128c240537786564ddabcdc6db0c965eaab44c6df0bc202ecbcd87aeab371b34b44959b05e152bea579310afcf58cc9c6952eaaeb1774aba48af855a22baa1dc78d2875027e352809e8b03057c2c05739891a5ce2b6fc1572dbd5c2e146970a9b5301ac6d456518b7a5942a3fc72f28fd50fe02a943e8fb71b7c3ed565f8e96597abecc3d12fb15f0e24e97c2af571ac4bd5432383c60c8abbec0dd2ef95dfe06e977eae87037cba1572981165ca2415c5df1055588e2df9622ac4f035cb1356438bbe590ab05c1552c15568e33f95a290e7176443957e18dd25f82b3ec6d12cf95c3e0ae970eae570374b95571182b25c42b90c0dd2e415bbe14396ee99631b0465857e582b6046aad8c0d72b6158961489624afc71734a9c57cd8eb25f322afc16d0abd5f1615397c4af2f12f4bcb574981d65d22b9bc2a52e6d5cc62539730aaff0a1cabf52998d864a62b7dc6912df52a4e36c8a92ab67035cad9558b81d2562a487c747121d23e60a988f891ef1d1c47b48f58eb623d2479c29d11e5591e14d96468acb011c2b256d381d65b4aafdc7592bf51b2636487a28e531a4c39452e7848e4b9a971c49f25c5597e202965f25f15f863ac968c813f044404f81aaafbf0f4419597d8afbb075c0ed8f20afb70f5c195940b2bc15ed61a997b4a74b12e49d2819507955f661f7964b2e295f5e19b952aafab4e5c4858796a6e71d4c9b957d3847e08f4041466ba5420eca235c66b08d55f4625d85aa87cb0f943cf57cf8cea19f4ad057cd8bd257ea9d9c2a92765157e2af814aaf9723bc42c8392ad970f44b65452d8a5a1cf2ae3c04902b21f9aae1c28d0c36571a04cc0ef019e0264a21445d8eaa18fa030c06100b602a4ae1845caf93003c06040c389d207c406157c78432519abe2c62704d55f0e14c81650fcd116e360870a801300ec44187e70012116abe0c0ef29095efe17e96feaf7b1a3c34f82ecaf77009423757b990165712bdbc09f013a1aaabdac35100655b2e1a3971525ef5b2c1b4439786920e5c97b83b2af671d6c89053738f9a4dca84cc78d21315ec6376841b0f815ebe94292cd2f5b06640ca9326af570cac37b57a98e5a1ddabd3cb191622173c5915641ac82332c2eb8ceaac8317742e98cd286475c9c07f964086370c8c34f831a860f1b5418357a592324d6abd1c91124fa52eabd0c5ab0b5a147c2f9482bac8620ac48c92a4af3f4c9c226873d06aa00cabcec907119a188abcdd79b03f158de3579636af3720a448b57998d6258cabcbc0af058202827a1cf4309ce48fabcac5ad0406169abc9c5e70f855e460c3978f903a201aae0c0fb2b8157560a995d48ad315a40a4571b85ce5c6abc6c7f12ed55e2e03e80790481573eae7811cadbf0e94b6f813c82275ae432b411182260442bc4c4cd250f021cbc446c58d8a4a1abc4c0d701495da62249768af0f091413857858076125497257838892123422d57818942020ab95c08b2e555b9e01a80e702aa01243f187f12dcd5dfe2669626aefb07a4b95577b841a5692af7c4cb2bde5c7a17ac4a92b7d0bae175869705e95c6e16a86aaac834a5409e55bf82ee5c6a457c7712c8209aa2c0c5812b7e22babbcd2c104d55dde04380a2aeeb05dc0769773841a0902b8fc0e32e3d5dc60fe8146aedf038cbb6c4cd2ed702240525769891e11dabb3c5190b595d960bb976381da0902bb0c17704815b7e433881aab83054cae096deaebf0a7c1d5575d81ae132c27495b0aeb707f4aa7575981da07fca33575784060902baac08701ae02faba9d61f02915d463b4873cae9f1d84b0f519b8c0a466a42dc7cd10b55d362508480ae97132422d5749ab4a1054b6952bd854e4af2ba1c7f1110e5d0aba3c5190b515d164ad895701055d0e267845b001e0292ba0c0190042020ab99c24b06b1085610a9732aba31fc4ae8573f899e0292b9ec07700f20db41d5573b889e11bab9cc04d0892523ab9bc36f04d55b1e0ed96c6ae6b056cae240938126025435557338ab25c72b98c62708dd5cbe07380dd1de55cb618180bcae57139c05f572983c60bf405e572783c656323f4c0370fd1) (q (ReplayFast.packedGroup 6 0x1af43d1599b8a1a0692cccd27d0fb24e1c33e8794a4f3102c93c4cb1867a32c2c36c78330d94d9e3c69366a58b1e2c96252c38f164b0a061c0dd01855df6045977cae53036cb9447118b7e1c422edc7490bb563a63ad98e88d671ac4359573784965cdab0dc04b2c355e7e02a979eb32f1b1c1f1813129c209a4179952308ce02acbda5995847657a2cc9c603087d66460ad87e8b31f2e0c5c9847516f564ee1a4993b282d63563ac98d4b31b0b0c20e46c38d86634acc5d38d282d62e6305860d19fa62e468155b781f656dacc4c2b30765527e1e9949f0f2d661e9ec98f2b30b4ffc3c95983866e116acc0c64908b565fe1e88366aa1704c4a85597d889a11baa9bd27d266254dab70c20f2dc165ee27c8cbeacc31c2c26b86492cc165e69f8935cb2ef16fc2d99514a85b14c42998469285954dea9b859cb2eb182c35b9970b2e711bc29b59718f0a1b7c159868cb2df13e42808c94b2db14045dd596b8b924d62cb4c4a50a6d659e0bd98eeb1ef656c2ea98f6a85b04bc04143e58d960f9293cd42d24fe49e2cb2c2bb0dce0cdc18e5963a72e246443888bb0a1a17443d786830b396586373831eb2bf16fca24595d8a7656ba9cfc5bf273d656e36e85d50f5d176e36e85db0f5d655e36f9956b1ff0d2420298feb2b30aec18f59578dba2deacaad4010c85198e331875d0dc611f431f5953815a12f426e5663857e598aca8c1670295653e05d85e11e656536be794aeb2970acc3cd56598dd65962ca4c6e30eba197431f5947821a053aca2c6c10e111e6e1d9938d0f35650e34e831eb2830af4be2557b8d7e55eac9fc6b10f2553de30594f7299906a61ab81a9078d64f6028804f0449559eab3890499630a94bde8cb0b27709bc43693d907251a1e48288ff11e222cc3435939ac3e053ac10d821115564de1508280ab43102436f82b32b4164d647888b70b2964ce3548320b26302dc19258978966625a3e1c5ed0f8564be34f82f0b25b1aec94b592b8d820bbac94c8ff324f49bc950965ab24b1b041785923881263f2beac3d52fa964861a394f72c65647e0e281cb012206aac8ec4072fcd646e07680ccaf7f036cbdf591984961cf2c8bc3370e1964560c98188b2270fcc93d59118eb61cf20c4c5e50311643e8c691ce86e70dcc39e590d8a3e178c2d7590b8d5216b2c84c041007e0e12b36c75b2cd9603e0b3980eb20f0ff4c7e5905a18e40740eb8f16b2071cbc3e3590192125152c7ac78131e963febe797f0b15f1e1493e98aeb1fb1b7c9884527a6fe149c2d658fb8f161b9c96258f987a649eac7bd261271563ce43698f2b1eb568c39388f1272e63ce489965aab471a24ad157d5afaa23ea9b3c6e726cd5fae37397eab1e3128c2b858ef816a071ac36c60d096661b2c76c7890dda4d9aaf3c07b2bcd63ae3c486ed258963a62f487c2b1cf06442f6536f8bc64dbac1ec5e70832069cc1e58afb15e23bab26c3f12c9963961f198deb1c7179cc40c1932fa1149e292852731021aaaa38c34f07ba51c2c70cf312086075c87d58df866e637615d935cb1b70f8c1a782bf2f5e236c12f93a4b1b308943dd8226b11303ec0a9988890af215c43c5829b0525a32c6bc2bf11b551c620b9470b1ab1ba431f5833865660cac63c75b0dda17a4c6358d38086010431758d1846e0fdc22158cf8eb615bac66c23707ee10fac65c419274d632637698c788361f1ac62c0b10395630e15d952926be569412382eeb18306741629430b17f1e5cc5ec855121562ee3738424b1731974a8458b783221092a81c1912a0519de193870a834b0f4c3bf83ed06921d440d286770f2962d695098aeb1671a8439e58b1af6a1cf2c57c6890e460ecac56c6cd016a62aeacc843d04aa0c9c17758a98c920e643bc58a7986a0fd45c558a596460fdc61a5431869e50c2c51c49b0fcd628620a83c8b13f0d3cc0e589d84aa5662c4dc72f0ef16266198884b1031625e370868cb10756340b09882b12b0e6c1b4589380a6015432358918d520bba41dc27110762062c47c32b0daa61ecac081d1088162360e795aeb1170674bfc5889aade04f2c43c0fd0239621663e95091765620e24d94f4b0cb1834c3247d7907a1f5a9d1d3a32ab1453601780312299620616382c3006561fe26084bf2f6a00ccc3ec25f06fd61ee1f782b3076d61e69c98a92b0ef0f8cc3ac0b52c124d72c39c3ed297561c630686d90d1961be28f873cb0db1b6499d586b886a10ec8784e8b89923a2ac34c2af270d619e1f79196b0cb1d344785309860a4c2431b564b85660cacb2583b2afff0d44bff58638dd21d6432057ff857a5ffac30c6950d520bcac2fd5f329756176020803d05d5616e0ef8f168d671acc3578cb4b0b304440d5585789963a32961c6bf258561563ae8df0b0a70fd422044ad895a1342c28c1b305e5613e12f82f2b09b3fc40f88efcb0973bd47f481f121dd612622784c2b08f2cbc1958abcafbb3bfc7f981f1222d40c6818903d03be3b52818c1db03ae3caa43ac87521c23f9c0f88ef290eb5f7481881df1da50f6643a83d8a98f0f6ca63584589661672c21c1df1da1610620b983f858a0f2233cc679265a0f2ac1ec3cd0d3e1aa43e3872d0b5d60ee5968ae504de2af226ac4d309aa1aaaaaac4172aa960e63ab8572b06f56e4ad95189a38a462421c90d8b06b1a3c34e84d690a3) (ReplayFast.packedGroup 6 0x6741ef8678a7974f2ccb19a27033a59b2d13da273453172c2e18b14b44f2c342e38cc6b2c74f2cc1ecaf50b9631829e5c5b90a321d4c9e55825834e60f4397873b30495a262099688b27705cc0818559029564c626684e92b615e0621c843323f5235e02a97808fbf1b841a483ed0ea209bc98188cf11ae49f43ef8861282e4c2e9859304b21b06749355815a6fa6054184566db21a1a74b3657cb84da64c2711c4b311d6388c98157c9846e684a390c7832ca21c84c4b562d80c61f9c44a87ff2f9211e2a79c39b2f9518e6b168638a8071b6ca0148698dbe21a2201c40329e562d67fa87bb1ff10ee62e8850d32c654dc1dc89110d0a1ebac59d3432656243ac58c3470e821e6a1cbc13b072d4c0e3a69302b0db1e2c35084c1316116be3c598b30b5d61963a7993aa67302b426f43b18a1a1e14c3283b130d949de3c28795120e23fcc5a99da8e47182c35a933912191c6e39087150e361c8c93b59f18c46223c482890cafe367c447f559f8e7e5fc2434c869344e1c64acf5a27a6221c4c4345a25880a59f2d11c6b10f29688648b887106921d2cb2d5a1f9176245c45e939733cd6876323864108a25fa2a01c401282e09bca018304b4370d5416483ccb4333c9c87381d7206d685e82081d71e5d68562338536a6071b6498152758a1a17443a49274b4270fdc94f57db87ea5f6ad08c09100654d1e35a9346b0df1e2cc37594d8e4a1c7438b83d30cd70fccbe7994d0cd61e52d07c041007e0e0ad06c19128614fa69f693e8b4173bf40f78ff0b41316ec2e18c16b40f4b4c14052b5857e0f6c95a5a059e4a40d40eb90e4b407012cb6d53758dca4dd2c12d8250f8d665621f843d05126652d00d35731995436a868646b3ff073c21f52ed8d9a4bb2cfec7250b3967ee87d99f9a2361eec88b59f78946120abebc6c12fad67d68d8861b2259334e2e58cd2b3e7172462d59f1a4de4d22cf7c3d318b552b645994acb3db05eca6a590b833a642ca1841f982fe07e2cf5c3d3031167a61fc88d8b3cf0fccac759e58dbe0ff49ad55318b9a54c2cf1c6df33c321149ad59df88124d6aac7d35b0f561a14ac759dd8bce6322cedc2b3312d61e63a587aeaadf03ec0a9956eb0b320cc4325821b042153ac05c3f330155ae6368935aabb3192c5495581aaae4e6aaa2c5d32895550619586d50efe1abc30583d307de0acc486890711fe242c42188cb0d1a4a8444093052b0260ccc3d843d08820a3406e84e30ca656340b094f4a9ff61e445c53cba7961f1aa73c74b31fd51b61e98e18a797064cc12528d92125502380c7010d5538e62e68c7c99131b4c36a8b7c990f1b9462f4659ad72196263ec23707fe4a3263ac4a109092ffe3ab877883132ffc0c494db18e931ae23295d898a316c498a95450f5622ec38e995e831306245ffcbff18a1317e35d8e3897ff13c462f4bb38d824f2a5afc5830bd92bcebdb9858831306242d9946c831332245af818915e608dc2e08bff07ee1f246438c7d1212242c3ee888127de4a7c2bd8bb329de145c28e8c6b029e04ec82e87bb20853226644818915e608dc2e0858d18be17c4a7384b30dba445c4888917113a1f643ee8c6b18fa4fbc28b8c870af61b248bfc1bb0a652d7e0c48af30b8249645af8c8907fe10849144b5f83122bcc11b911b098a53fc28b875b16be1bb45ff87c122fe41842ac816929de09045d9807907360eac8f3517fa2fe3d240f1909f035e06b47598fcb250e556eaad95d4a2ff03b418c92b322fe0e348f34b5f98be06245798b5f017655c47a454ff83122bcc63594ff20c204ec5ff54ff83122bcc11b95732235525e462932929fe4d6c45d87130cea525acecc10b012e06aa63ed4cd18fa675e23694d0b10b3d340eb9064990b1af43e7879c93f31f24ce849f78b8a1d2446f4189a536321cceb99d918a21ae40c488ff299a27dc3c98c7d190a1d043349884831327e4644818918d649bc9918c5eb3b3321c4fc8c89031231acce28c750e221d0439f8bb3251231f2cebc5b70b66314463a99c5832649924fccc870ea6671464287cd26e6676435686b518fa19a4a84942293ef27dc4fc95e1299a675acecc18918d627dc4fc85b90bce317c63a85b30a1a594497883d70e7e675e5d995b518f9671e2e7944eb3831744a274189831251b694d8c868313317cceb8c51338e32240c4946d11fe22cc9378a7f18ea147c2f2945ca8db160ca6699d918fa4ccca368c74831306242d999c0b3b353343c98c7d0d62592464259d7b3ae3224ce3c5e926e6671acebcc5f266e645463a59d58b665332ce9c7cf33a31af49ce59cf84a20d62b2ec74b2cb967363ec8798b397145c2c18572b3930e6cbed59c7990a671627c8c5e831316cc0c48c74b38717a49b959c1832631d2cdfc6bd0d7e3152cdec7530f8d66ee44d84ecadb70a1cb6d545b902e20e4a2d59b9810e02f2cdbc14d028e1d5cb0f59b5894a010c02780ef276566ce1ef98a0b3630d5c1e659af886647523f6c78328be14343f659ad802a208c0c258a1858a0644c5053a58d9a0afc1ef88db016a11b413093a509bd66ae0988384b16f551cc5b9284b3530f7409894e8b20322ecc8059a78a1a173c9c559a5b0124ffca6659a3822e14daccbc6830c6956d61f1813129c2665ca9184672b69668607d87e8b3330f4cccc599f85760cdc1f1963eb33b))) (q (ReplayFast.packedGroup 6 0x69ccd3448d38ade50ac0d1861125c6234a6e2c2a90d421cdc34884dd0a6603cc96c48d38fa23714d3a83270552234c54b8e2107321cdcd3d83ab02e214cad3dda7b0e720f3cd48838491a7183c71081a307321a8c3488613351a11bc03f83ab11a669ead46c6a10d221372d3dc6110c1e344462086a328160fac1f69521031169d62b78e1d8d321a443854dc58fa22a5cd4d856f1b8a3874d4d856f03461a64348870b055269d403f83ab0e6e53bad3ac04311da181cb4ecd8b0c66368270ec7d10ade1a643488e1d05521c2a70ec56f0fa22a5c0d180431c3a5a7434c86910e1623b43038d98ad3b068c2349a6b1c35387670e807f2c720eaa70ec6a10e6e183c348861308de4994299969d09b92a5e0d19a9b0ade1cac34c87370d46183c308861300da01440278055152e2a8c23786b50e7e69cc3b7857514da295c2e184752cde370c70e8a892d4617cc932821b064969ced398e3a9c431cac39c81a3351a129439886110b0650fcd3a929b00866a6c2b78e3b1b9638d47108633154669ec68d5a8db4ea15bca155a758ede5b54d16579d8d6a1cfcbce94ccb45b1cdc29954fd892e127470641a3b51a53f40d1870929171cdcd3a470982e268b20d1c56f0d22068c34c82a929161c22d4ec6110c26120ad4dc6110c2a5a4ad46c56f0d22068c34c8706a9fb1a8c3489a8d02e25b54a7e83ab05520bb2a7eda9b29f96a36d4d9a8caf5f26dc1e997aeb537068c2b786990d226a5e3b78706b4e7372c3198e20b3ef1cdc29856a393c22a8c137898c8347068cb51837d35114da6307861126d1068e0d1948b8e6e1dbc29841a38346184430a82a904fe15bc30786131c7638546da8dcb0c3634443198e212916120a0d1c56f0c1e38ec70a8db51bb6186c37a8d14833f067c0d19326ab2f1a8c39c869130a20f2a9f4c6a30e7269ca714c3ed140d15bed4b876d0ee2184430a82ad04fe1a643519597063a0c94077856f256638a22b7c6990d460c9439587370e7267dc71496e103fe16bc2b793e8b51f082c9595597b53a1db43b8872b0e6e1ce47149a8f02ea4e6cacb820135366a7ad4eda970eda1dc43088615055a09fc39586990e6e1a8c39c9a5d1c524accb709a9d04026a7e2d793e9a7d238dad4bdaa10eda1dc41569a9f07566a94d519a97354f2d4c1fb8abeb5476a94d509321354656b2990c6a30e721854309898b16a626341f68b6526420f32d52c76d1c0e6a863b68771055a1a8c20f9aa108496a8e35182ad0ee21db4d50da9f341a0eaad4fc1751c516a763b687711c526a6e3958737041e081c2b95a978eda1a8ca9095ad1c0d389e71886910f461cdc30286011b42389c0dd9a630a6e1294d4b5a99899a34b2d4bc6a10c1e1a4430984dd08dd6a561e88c8eb5270f5c1e98bb8b52300f40558125264d6a3e34c86910e161db438657af8d321a8439c8691177226e4bd75a8d8e6e14d2a7ec73729f96a2e17e81fa9bcb0a8413e4dd58e6e1a8c39c86910c2a184c17781bf015606dcac14d479a86351c21b8d489b6f379421d8dd50c6636da6f2cdb90c663792d44c7370a6d6a1e3028e1ab50b1844309855d09096a0e07a9a60ad930a64b6e96c902c2369c0259a831b5e039c3198658b507186c1228e0b01ce5c2a6d3cda70c363702d40c5ff088169fe11c9588b4fb1ae42db8798b4f76964d345a7989ba03cc9d95a7780ca69d63b78534a817502c4865a73af5a0f2ab64d6c91b1169c60dc81ad286d69be2d88d0aa6d34da468b5a6d8e9a18dad35c5b30b6e32bad34c5b31a094af615392bd09521382d2cc6150c266962b86c21f2e196616cc2861cb4cf03ac0415a65868e0f541b35a638d2206f43d15a61840e0902d2fc72b0e6e1ce43988207040250f2d2ec60f0c22696e03d80790ce567de308861333ed6966b4c937ead575aac6d05a578b7633fad2ac1b5024e06fca1b5a4b8e72692ad29c6f51bb569460819436b49f37446c88d8f086a3632d26cda10dea3632d25c1310705692639b9a47894a14cad22c00b2fc9690e3bb84a927555bf608596fcb4831cac3078611054268fe3bb9a3d895219cad1dc6b1266968e61fe832b235568de88d85ff24b168d688d860724a568ce363865f0c5568c62c18772b45f0f4c3cc5a2d86f60eaad15c66f0ce2020ad14cf4709ce49128b2d24b09ce3d32502da2922ca2814a269a2b13d145968b289f1118e52e4d14c9e509e227a2c1ec75b0a3e60f28b2c9e90b66231c02a8051096613e4500937314121b7444e916513d9689e3ad85173079231e46389e893eb4e0c0c448c789e2279446384f92c922802463c9f5344e2814d14805311ba0624d1687cd09e227949ba86bf0c92231c4678a930b0627b2463c6b50e7e231c3ec861d299a11642d984d7097627c2d16c5b914124e0c278891113ca1f64a6685b30b0627c4ce285f2b44f689cd15c7cf345313e45005a27a89a13c44f258058dd21d64c4941a1b0060684c0259638cc2117295ec041257954ee2e285bf19cd4f2e3a583f928114cb699693cb2a7560f602880550af159b65288a4f006554eeb36953b0b922c32b36c5cd2a754b7639792dcaa772cc42e58ce0a7974f2c0d385b92e8d4f2e9968c8d0b923182996d3cb265a106463085b9310254ea996d83d2cda16e4cb1894f1296067499687533452147c2d759638b9659b62dc8a51149e) (q (ReplayFast.packedGroup 6 0x1e7c0929aa711fa067c13f8b43010201e403e82411af6693a0cfc21707d61a64351879f024a6a9c19289db0192067c0d1873907ee19344ab8ad3079a0e6cb7e8d71071e36e24edc6990d4626e2092c79f042e0fac34c86a3264204944dcc04f00a60c9247ec6990d46184495896e30639049610b819f11fa38a43cf83eb2642032494d81a30d321a8c30883ed1772323c1eb839b1bbe049418e83211b9e4ac42198dd5040a363a47ec21707d61a8c39c92f28f3f067c1fa82168193067c10b83f50192085c1f59321354d19de2c1877881934a6c10b83eb0d321a8c30880c925620c7419b87d11a8d04963078c832536323c39f86b50c2206241938337191a192c36786f7263a688a064c1a30e720e0cd07819f042e0fac34c86a3024a014c5a183211b7a0f34064412583461ce41c19a0f033e085c1f586990d460c74192804f1b7a23f4064c125264e0324326c3f707da2be20cfc677253619340cf8aa116a519de326819f1ae62d4a326c6990d2219343088c410c1e30ec0d182170cee192c3858c448cef37ac2178dd88c9b085c1f586990d4623cc18e8b53033f27744f0821707d61a8c39c95ad07f60f340cf8ae6842f1a44326939d0c1e085c61d8c470f3e19dc3268dc50c92243448388cd301209540d18dfd2d421a8c34895ec8f3f193410b89dd13c21a441e7879f1b76311a33bc64d1bfa085c70e864d03461cac3ba864d0c92183c10b8c3b0e7e1ad416c8b43064e276c4ef81a31c0e37bc6da8dcb121a0a44122890712162334440861d088212540b080e70fca20f413882f707be107a326c611042e31043078c3b0c9a192433b83cf2536311c35a890d120e232c4dc83270e0a35dc62249b98d461a44307821718764a6c623864d0c9219dc1e7890d120e2334c04825505de1cfc35a861d08b21cdc3f0c1bf0a6d19de32682170cee387432486111882183c61d873f334a09543f083270e0a3114367931e8cef085c34887a31372311a326c611042e31043078c3b1a6e192c62287cf188e19344dc821713ba27849f48217188e183c61d86b50e7e1e4c485888103461844620864b188a30141e98df30cee107c19b8dd08c9b085c3088c410c1e30ec69b864b188a1f3c623872b03461de430983cf121a242c44089b90cee193495882d90fee36da4dcc9dd13c226e2326c217171e2e9c3088c410c1e30ec69b864b188a1f3c62382170c2231043078c3b0c96311439581a30ef20f3c486890b110219dc118864d0d321a44309870b064e2d0ca0592d30fee5b22969c4590a5e5ab4bce46778d321a4433b84409a6f085c69b8e1da536311a69bc2170c1e30ec35a873f1c3a0f3c4868907119a602430e82551a6e183c61d81a30e725acc9458ba69a6f11643508691037e38c469b84df099e304a70ec21713ba27846fd8dbb87a64fa460249b98b66696461a47e18d461a4417642179372085c3f08d73866e351e0d18bef8e56183c3089a430ee92d0e3088615053a09fa550c3370fa11f863f0821725362a8430787d116860b645c7c1a334952d0e19383cf066e2e3c5cb8b430736502a10bc7e103461a6439b86a30e72185430989b9284e351c70e8d731b762fbc21092d3063e085c064821d0066049c08a52d38842068c30892b111e65aac1038dd49ae71a6494d86910c9235cc6e24e218a5e1de270eda0f136d37866b581e31a85351e94d8d471b8a1f446a38e1c9b8b068c39587749a8f19245f78d469b7b00fc30a8613012e04140194dbb8d321a8c18e88f31c0536060bf85c10b6651f26bdc6a30c1e1a4430982ef037e02d42379a889ae71c2c3e84d4786b61f844dc839b0d461a64a1381a30d2237846f584212d8223cc177831f007a08746ea49b993722fbe1ef87e093732a843f081a3083e37841cd83e316851fde25087f691e7184430a8831854209fa3f0caa1137237cc0d18ddf1af620c447987e127d123ce0d188f31bbe35ec4db93e891e71ce435183cb1bbe35ec3089a0f06fe0e040cf92b117dd20c66de8dc51ae6068c6ef8d7b0c22185421081cd0426081c10e8d81349e36446a3808b11e603646dd80bd0ffe20c471096e32afe36aa710c739341e0dfc1c082db34a137160d18ddf0d461a443088615071a36ec969827e9b7b068c1cd8dde9af701440298e209373068c30786911b7a35ec53a89b91abe1e8c55883d52b2e28226bdcdbd253635ec5578bf307a24fa46474d7b87ae5eba6bbc6cf0ded35be6b78d7b0c6635da6dec1a30e7249b25f7d4451c412a86308861505ee0a0c550841f1b7a09bc6e28bef1be60f4ca15d29b1a352fbe308861505ee0a0c550841f1b7a09bc0d18de107362fbca1583e71a3550ae308861505ee0a0c550841f1b7a183c1378d112fe63712550c739250a184430a82f70506068c5508db91b7a10941de82011b7610dc6c54aa185ee1844b51826f15425eb2710cd73071a36ea6e2c18904de2d9254bc74f0db61004c0b48d380fe02041d5456f8e7e671a0d1d29b034615bc39b88d31562388454b8dc500fe0204a7783aaa6d35a746cc4dc58c1e184c0d1846f0ade234c5588e21152e1a643488dc50e152a5e021860f0c26129454b846e9c4334743e893691c752a5e34c86a10d2269e438548d38ade1a6434888d3352e068c46984a5152e010cd4d856f0e561ce439886110fa238d42c1943f34b2) (ReplayFast.packedGroup 6 0x4b8c2738d98824b001c308812504ae4b8c6cc4d978c0236724efc18d13bd360e30892e2842f06e410b4d75840e3f0a6b9c16f0481358e0a999a09a9b163c2a395ae9a8f05dc2994d3b83620bc2696d2b3278e0902695c6a12965049612b81251b39095e00380b7042e1a8469541258d4211c405b8007024a095c10b8d2b837252cc64a4d1f85261fa264ac7370c1e184cd23846e842f1a8430786910c261374237806d3492049c10b42579afe095c64a4c978dde19ca64ac6a10c1e1a4430984dd08de12943008d9a84af010c34886150c260bfc0db8d6b0f46095c52a8d472d32063458781f103de367c6c98c431b45095e30a86131b46095cb4c85b31929095e308805304ae29343b59368992b06dc6c88a452f5a67ba092c6a10e6e05ec2d681250b6e16cca598c92824b1cdc350817b0b5a0494620d29b19a1049630085f70e6e1a840bd85ad091e03742d881250a1252cc30786110c2611bc64b8c951936129c3258e26824b022c0bd80b701ba227c45087fb0fe25cacbbe80a5039a05fc0928c411a5634d469d8c438f7617c2620c6a30e7206f4d3183cb18c504960e681251b36367c2ac85ec93b71ad439f934491e7694c71d48c781921cac39b861125c615e49f693e68f3f1cfc35a99848e4705a4bad42ff80a2042c6a342579b36014402a82571ad64fdc6cc4007800e67da12bc72b0e6e014402a8574814303fc09f40078b06001c6b180a126fe06d40d981312df5028612b80a10bd9059e53b85b3153d028612b80071ac600fc35086a305fe01440b3810304125c4c110821f264e365c70080a1037e10b46fa42ff9aea1c8c17f8d828e47095c0038d63007e0414065818f04364c9c6a68e0100a6276c6e0879f071e258217fc257000e358c01f87370d461ce40bd82ff037206ec106820f1bea0f2c70083af024e14c44639436898f013ca8842ff9b2e181470742f982065c3212bc0071ac604c470782f91c225bec0dd825685f3384470780071ac606e412bc5f91b2d032e0278dbc800f001c6dd8de3022e0a541488dd31a6e36b2003cdbb1bc605740038d7501f6095c69682f9023a2034065883318810be66dd8de306c20d7c6d682e31be9095e0038d7501f601246dd8de302ba045c01b8d1f0d32183c34880e3019604741ad836106be36b469b92e12d82374c6e08e1325521c2c94d838d0dea453c61b95e91886131c17f82f90e45032e07d80491b76378c0ae80370c22184c403880d10264b9424592a9091e382c242853b02820e344798dc0800f36ec6f1815d006e35cc6e5880d0196001c6a680470fc620bc12b8dad06c25bc408e4d478c2a184c01e9a1084af032c01b8d731b76378c0ae80071a9a011c3f187f11b96203402886150c26010412b835b023a03e407e80331b0602446968d47250d095e6dd81171a6e374c0238de302ba00dc30792e12d823704b5a8e12800f032c6e5880d1ae601446dd8de302ba00dc30782571ba6001c6d680412dfa360c07e811d06b60d7c97096c11bea370470982e3105a34b43f88dc4800f372c40680cb1ae636ec6f1815d006e0d8408e800700224eda12bc0511b76378c0ae81171a6e36b41b0970f023a360c07c8db72df9032e6dd8de302ba035407480dd01c6039c6e98d4d1a5a365c12b808f040a370418880ca9b9720cc6e58c4181d203746208dd31a9a37046e7c29d06224cf26e5cd731b76378c0ae80370e564b940268e0b1b96128425187789b9700dc6b98dbb1bc60574972804d353a382a6b9c48b0932123c6b98e0c9b8b022407080a29b77385408b948a9b6f01c4108814686270c4cb914d7b82ea51e26bbc4cd0151351ed4c8e0e988303a407180e71ba634b46cb81bd05b637d4b778dac971f08141204b4581c61f8a416c04b051a1f8a12bc0f504ae0e341c48d751a7e380212bc82d1b5a09141458b45074a616412b4b4382ee1de2416c82d05ee0a2c02582a305b65b8c696835b074a219470a803501ea0d0438292a901c64b92416cb8f105a05440b081571b2e35d402881031882085a416c82d1a8e2d0c145804b1aee0b6c69680350fc61f543f8883704e200340514d77809636b4b6e824528ed351e5a18b8f007e0a2c02586a10d460e341c48d751c0201440819445264e351c0e6821d042602846cb8d4d1b060b6c0b08d772dfe5b74a7a4b438c1e18442458e1516864aa26bbc0d901be3534696821d0626023c06a80ca971f0e6469b8b8f071a35d46b18dad06c20574b6b804b105a3854b6d860f0c22122c6bb8b431c2535de24594fd092635ced428e0a9a7f05a4d304d378e720b641c096e2971f358c0ae828b1b5a09141b08271106e218c1d2411981f604625a2c35b2dc636b41b08d3e905b0a2c5a28dad048a2e3c6e98d37105a365c41b8aa104e235d41c48169350638026a3c38d071235d47008169040e051a416cd371b2e20b45a28dad048a55fcb128d3f86ba358c0dd8df49a6f10dc06f8df505ba34b2620c20527352d165a28dd3171f039407084351b2e34b40de8df4968b0e6439c82d905b65b8c6fa8d2d070210dc21480d71b2e38046a6816f04164e6a5a1c2ab0e0a19ca550c28b071a09c24efc18f264d23f61fc8b448f3f184430a82f706060a0c6e04217807e69c20d1c03f34a9067e3959a410ee904966f081cf03a234fa064c0c9042e0fac0d186110c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x14c02786a90d3a0c92690cd210bb217845224d219272175449f4c95893e65f241dc035008e5b323fbd6252b7a5c3a3f4c1e92dfd16be974952904f515e61ff83f116c9131e06e9784828b0d847d8405d80ba039c17f81b901ba350c093814485ff1cdc00384590a6d051601e86150c26131a02ec0e300b9032eb7181311a6d032600384590c36369cb54838d1ad902b6003845933ed01760738d29015a017410682fe80bb0174697872b0e6e184430980c91a6a1cac39c87310c2250fc25085fb1a6103263fb8572815b017469780551a4a039c6948059000e116439b86110c2602b401f81ad1a66349c29881272d6e12849938d35090a02142c781e732b902b639b800708b2017469780ad1a6a5adc29a40ad80ba34bc0738d2901aa1cac39b85b9015a5d842b940ad800e116439587370e721cc4308943f094214d202ecd25000e1cac39b8471089202b469180fb019616e42a38579019205142d78d2103e213ac02e45af81aa519a0a2c0c90a8e16e400384490e561cdc39c8d270b5e079c02e85bd162503262a385b9000e112423880e71a521cac34c81cd00ba36b4690820b0f8e172406440cb815a039c6948d3501ba3484106814501ce34a406a8240815b34940658547015a34d217fc0dd1a41032e00384491a4a037469080cb1a4e03fc0568d3509ca079c02e40ad81ba34840738d2902de0354bb9405d80b2017405641258e960d241dc40ad815a04fa091c83b027902b640c888908ed001e6a58007024a14bc05686910fd102b60568605000e04946a480ad02460bfc6ab9735101a32543fe84a5350a6a1c026816d00a2056c01b8043091e085c9728d51050a699a091c0ad1a92056c01b8123024a35544068d5b1bae35e42ff80491c5a38d4b5b9a87091e4b9414b82951c621db46f34d5b8c0a02b26aac0ad0c0a3524aea8d78992b001c0928d49015a2024b9a852f192a131446395d51aaa355c17f86051af1355e05686051b09355609280ad1a66349c69285f9042a34d2463c7f11012231a6a3c1d72b611fa664a86a109b9048e3488007024a14bc64a86a109ba001c092852f015a351c09181b7024a02b43f486050bfe35446c28e2d2e6a5adc4039a870ff6085a3f4c0ad02b6048c0db80f3000e0494252852f00861cdc39c804f011e373c99380f9022a05b4d42808302ce6a1c1428d4b091e1fa2091c0f305b6001c09284a50086352409193b300aa014c0228051015a039cd4380ad0c0a123c6d88d791b8e0a1c6b14123815a35240ad8007024a14bc16d81231abe04844068d4b0c0a17fc6d88de71c5a0a44b5b8e1b009a123c9724d5389264b926a5c23b015935260568007024a14bc6a3c6051ac93516b6882db1b65350694a96f2862703bc1894d2baf1a1f8a662c0ef2f8d231ed2280a484af03f43f4421783a25caa0b3c04d0096370a092ce250159048e01b80391ab902b60038123015a04940b381bb03721cdca7796fa82cf68b4092c0ed02ee0904021852f192a1a843488d4509b902b612b8123024a001c10b81451a56360c05641458e6e351a056c0ad2536059a056c8c704823544021872b0d321cdc35187390e6236dc6a080ad037a697ca1e94371a960f340a282091aa61f1c2c780c92c4617242029a09198902b66a08d4f1aa2325402187370d461ce46a483cb039202b49938115040e08246a58d53075e163c2728c5a9a57231c02186a10e6e1854309937f2f2a5a644efc0690481231e307861300f6355212bc123000e095c10b8d57118d095e00384a70c1e184c237812300861a8434880ed04ae277c0bb84dd1a8a09024efc00713be048a12bc4a70a5e095a091c007118e04946a181231a56355e3b59a2c8247183c3098d2b094e11bc02780430d421a4430a852f1b36137424c80eb011e00cc07c8103024604a46b5932f2d82056414282ad05420aac6c48d8f1b16363401c838d048a03a4b0d4d2b9a5614bc6cb8d9a9a57368424d8d5b1aae34a40718d911a5605740af8d8f336a366a695cd2b1b12373c6c5824500963684149803900861f8c4048d932b8a35fa6c9cdcf1b1603bc02786150c26025cb7e80331ad603e4b0d838f0626364a6c8cd571a561a8c34882ee9aaf356c6ab815d02be363c3b78d9a9aaf013c30986150086023c01980f91ab636846958d890526355c0748d8d1b9e362c12295cf1ab636241b182dd1b21355e6d08d2b1b120a4c24d8d57009e184c30a8043011e00cc07c87e91ab5355e39b804d009236646b5849f350a14ca695cda1009e1a843488d2b1b1e0a646ab8d5b1a6e325401b815d09ba03ac6cf8d9b094a36340749a4d1b42126c02186110b06162c95180831b320a6c02693690cb1367e395857b0ef1355e695872b1c4134aeb6a8d2a918f04944638da29aab11bc35086912d09351630a8613009e023c6a248c7918e001a6a2c0330e6e1ce410281ff0229277e25382578d421cdc30786910c2611bc12b853282cf184402780531a9e35546a88d450c66059a463c0430d421cdc39c86910c2a184c463852f192a13746ab804f2b4a023c10281ff2b05231e6ab80ed009e1cdc463816f0a65231e34c80430e5609044ef820d040a4dfc3df88c71c6d095e0dc84dc824b001c09282571b3d34ae39b85330c1e184c2528d2b08dd36ee0a995b69b6f277c1204dad9a5e13ac69a4d9f8c22) (q (ReplayFast.packedGroup 6 0x641e783e912520accb2f89d69253006489348d1802e006494d898690d70fa4c2e414586ba0512434c3d30efb10244af40198efa140400c477d80321ac401f8043125a5c0c29b8a150e7614644fb8a1b12221c442d987d90e821e644ca83cf3211136e3a48a2c8033005c00c89810dbe136c01f80432e06298c4a18d5b14f1006601f80410032234400c804329c21b0426d86b9002e1df4434896313e61b7c1fe873f295e1d2c4dd486989b61ae400b940f07c6010ca7080172dd221ac157886912ed1df63c7803f0082010c1e79909070e1cecd3b401989b61ae43be8019125251b4360894b079e5ba415f83d71325252e494801909b61ae43ca88ff13a2279a494c73f0e82268200cc77d002e257400c897707ae243447f926f13d6005c01f80430e925c0c4b7477d87e61b0400b83fd0efa258a26dc01709b624a4360894b12ce26541fe8019143e1ad400b89670dbe00f402097e713c60afc17783d7064e4ed44df494b933200644cf86b512960ff400b896a933f005c9de49998d82266433a86b51342005c00c8977148e17249ad891124fa27343be89f2933326b44cc93f91296267a4d6c03d00821d044d689ef12221f643ca83cf30c255ea4d6c043007e1d243a39703003a01d42408a6112e71b8ccb1492989b600fc0208043144e26b436286cd151e1ad44b989290e925c0c5314973802e0ff44c049298e82005c4c086df2fce52bc4fe83cf057e5ba226dc0170082010c49486c10c5e136c4b38a1f07fa1cfc35a8973079e0f6c70c89e292e7508443583d313c5136e02080430d8200f41f1986109b525ae4b593f912e5257e15988689253005c0378073144e0d0402086c5151e1cfc4948017130200f417592b5079e257c4fe49a180322682516c5c50f4d27be00b98fd13d74c4436e896a93cf49bc00b940f0dbe4d6c4f382b307a64e3a4f3c5c913cd2746360877c939b1024a9749cb84de4f2a4e3c34512792116422993e933b4a8493785cd0816563a435c03f008261741c383270732502a361c74b07a663fa2cbc6d10ded005e00b807100de00fc021807300ea21acb8189c70b2e1b0c6ad8a5d278a29bc4968a1f0a1a005c4ce9448938f010c02089cb0d8a18a44df850113a1165e43585970082010c4e394df1521271e00b807100de00fc021807300ea1ac44e2981f12221f64af089a1144627ccd1785370a3216cc9e249c580860104a6f45978082010ca6f8596938301246b149518eaa19843b9486b90d6005c01f80432e0625444e285c50a7214dc2bd850b0a32271c4e089d113ee24449989449125a26fa4e0c017138a17143a486e713d6658c4e69383122622a42a48475138127ae00e80750901267645d891733d1254600b874b0f022544488899d1a4e00fc0218da5008600fcb818a672662517c4968a2c933b182c01f80430e7e533448685b3079e14dc285873b0a3223bcc848345133d254600b8043007e5c0c697895092af1cfca2b4951b3d2005a435c043007e5c0c47f926f002e25444e2886b13ee27424a8c8ff254249bc00b874b12a21014d1283492cb64c441e7867510d63494acf8aa692a3005c3a58043007e5c0c47f926f10d60fe43d59313265a298c2e88a78929700f402184bb2e01250e25785b5113924c62e486dd2ced006602080430d7618ba00bc03f008634f400b803d0086006426c8a348033005c54280170032349c5574019802e010c01f970314d6517c45d89090b62006435c9551345e24c4503493d8c164f5a00cc017008600fcb818a6b12ae0064038814900de090411b8d5b0bde352c4ee459790d62a3a00bc7531ab6165c20d97b13192216c3e4801714a62a9c49684f3145924b601e804309b1005e00b8a4109f229e2493c5b73399005e49485b9008600fcb818927125a24c4511801692531ab435a86b131a62a3a00bc019002e006c00e893d0e8224a4b36966f14c524a63a0892909f228ea494c03d008651a4494493d9332267449dc50d2ca124c61e798a0925b010c4f389fd13d61ac4b3787410e7e264ca7089f2924f00f402183d3124e24a626c8a0d142a289c28686b12ca1249e35c85b5345e23fc459944b0a02298a2cbc94b0b72356c4f7893d008600fcb81893b00e201bc120859712a21b0c3e489430f5251343058929125a24c41a487510fda1d0c1f289268b2f27bc02080430b66165ca6694df1285165e2d9850d11fe22cc2cb817b2831252e4f78043007e5c0c49d8d5b127a14343a9804126e65194a92892912961f2449689510b6616ec1e981a50d621cfc3cc894311fe1b14459944b126135fe35887989af307ac0f18ff49adb3c040f38eca9acb42a41b190d69abb1cec29b4d558e5a14da4f7c07100de07344f78241007e00f41ef81ca94b30fdcaf149ef808600fcb8181cd00e201bc1208d550f9a1f2452c89eb140627f43588d3d007a006400b8043035627bc9e985b30f3223fc459945f09b2278a52ccd5500e201bc0e68241008600fcb818019002e356c0d583f1046e29640bf85c120e61eec83b4a59803201c40e6814914b2271c09d8d4b0f763faa6adc043007e34f26abd0732ad23faa6aac043007e519469e8043007e5c0c0e685ec9a97171cb354d498d9a0bba69ac1611f4534c604380d72c0a66e2537ca5d0ba229ba697c5c90b8a28ea693c3e91a4b0aec36596e89a47) (ReplayFast.packedGroup 6 0x289ccd497510a65369633e868533c21e4a6cfd9e13445366e37686e904f9365e9fd81ef03ba3fe26c9c157027936462dd966e918f037c4634967868e259a6c1c3d531610ee63a483b89afb1cec96e4d638072680a628c5bf18a1356e3c199da94df1cfc53746cf8d5e1b3a4ebc04d13ad131e02384c69a971ad4acf4d3d8e826992326c3f90c9934be0769a8e9a571014d104d278d3a6872692c40130c934860a99618991303f4b7a401d8942007263ec2872f0d2abe20c9824954f1b446444a9d81ae66e2548c1ff2d052a3e2f1983c950b1afcb304407880e623a53cc029318529be3bf94f68d0f1e0c34346cf8d9e4dda535c34732fd104e209994e94cf1d04bea4a638f06625a530c3f93019027e350809e94bb00ecb9c4a5380a636a23edc74b0fb5293e00b84a905564f3200dc4cb00121fcc0528005001e006a523c1f102a603ec2a384772d9d28d68798431239928b63ec927d068e58cc33e83b2944f005cbfc83db0262066494e825f26991b16bf8945486d71b1c23686c504aa09841b599a3002e11b428e934d09724ce2335c7490cd5288e35183cc93fb41840f18f4892b705fca99938892a7145c2c185328d93015402887570b064c621f0c3e114ae256c2e586c887c30f8451385c9146a28b428c8953144627f24a9c9330b6e4a6c4a94a418be652e251dc055009e014476584e71fdd28d65208a26945b0f8428c945d1447288c2f94a27944e0f8449c8a49145a4a6c52a4a2d947624443ec8957148d289e1f08a35145a289c49c899b0e8228ec48887d928ae291ea6d8a1094771734a9c89c2944f0f842e48a470c0a28ec03480670be6289a523c4f10b9228b451a83e113fa17cc5239283132d291e27c85c900aa1d04a6d8a29329228949c19579122128b65238a2d09e224e2516ca35148e28b41f084f10b9a27a420598f902f65e84354806907c658fc098939b0389291e1f08a4725062842523c3e114824a0c4994a2d87c2291c5298a110b92293c03480671459294e1a78a350c1e0f8402a80510b6e294c49c85cd14ba17cc51e924520ba1d242a08c7c94bb1d5cc374a53946a16dc1f085c913fa293e2f9851f3215291e1f084bb033a5e8251aca35148e254ca4687cf09f2253a523ca3514831724364c3e100d2019c12082370d9217cc51dc51f144528d694c8a54945b27f43028a2784821b22511c05500a2160c50fc7570ae9281e2668e5887c317c450383e09437139c8284a1583ba076476f4a0d80d2019c1204a079a4201a4033929b0482281c49c8a4514aa08dc2d99116940f27f430286c8940708dc364c055009e3c04273910887c317c403480670042007c4ad8a8914ae16f44fe85b10b6628e455886c907c209040d58a09046e4c024fec055009e68a23fbc2450fed0526110814893e71564a2849ef95d216dc57b49eb82d6051c0a6856b2c3d279e2e4850d31ee18042a449e38d7e59ea4eec5c90b7a2c8a4ebc49310d5274601a8d2a9113073c09f44779002222405f800f08ed273607d971088bf1124246845e938b0a7c0b889bf86e20eaa4ddc4950076039c0b087e2936f1124ba549b3806a035c3ea49ad8a2e1d5c6be49a1a43a139c798499f81be5daa4ccc495093648ba4cac037006a39124c9d29b0fa1262e94d8b96930f1d5cd18498192ee440421790e492ef10eccd7496f8d9a0b0405782ee92c705accdb494b84264db2435c0392abd09261a9838480eb056409f40738cf61e62038c2eb05e20924135406f91664a842cd4065836606e48384043802e020c9d99606808306ec0da8224807f1aec334862a807b005c02893fc803b1574ae6802f0909006e01d84cb092a523a00cc68f0d3e0bca00bc01900ca005c03780730682007401e4019803200f4038806f008601cc03a94e100364eea00ec3e330b9006e00d801d0032281c00b898b2fe6277200eca230079006e4358019155e00f402194e100360194553401b90d6005c4c3832b0dde005c0378073068221ac00c8aaf0ea62a443778017003601cc03a80410ce61ba4b46803f003a010c03a97030901010643589d700e6005c00d827b130e00645579863153a192c1379146807b258c01e8a0d129613e4513403d802e01bc039894b068200f4020804312d71b349f882ee92cf1d041ea994a92c713c44a58501149d257e3a0993e92bb07740f78fe4929700644a58065136d252e02186290032005c038806f003601cc03a827b075623744a5806513ba38ac9dd406590d601924a5c01710d600644c580658f9a1b0403249438566500a496c7c10d1e4e72468c32b21a905160a291cb06c63e9a435c01700de01cc1f4985d333a0d023a2c26f2605006600b806f00e61d141a0886b12861d1400b806f008201cc00c8341125a44b200cc0190e8a2a9c19588d0928700643a28aa711a20cac49680190e8a2a9c468801700de00fc020804300e60d041fe8f9d128626cc1b18361087a271443f8a9111961abccfa85969287005c03780730e8a0d044688019154e68e43d28a23083d24b63a287a50fa124a61a395a08e8b24a400c999d30ba1b0419380652dd21c143a282bf14051d16cce88d10dbe006400b803f0036010403984090e8a26cc1c3827b13ae0e6446e874b302e2a723a2c8d10566102436f8019068e0f44b8a95a110de1d143a3884325de2a72494c8d10dbe))) (q (ReplayFast.packedGroup 6 0x139c753528f8f924a3aabcc4cd09ce589aab5c49500352dd6663832b16e94cee159933aa9d7119401946e184de177423a86e0a2db1b648b654738a1a51cccd3527382fe22cc95094eb24e555a62df99e90e9636b4488495b8b8216c4257895a990f1f34643555fb3022a4a98bc4b9262d55363a092fe824b05fc09255438c024442a9ec8bd2a670fbc9cb9988aa0f541c9a4485d8e9217143d546e181761b849be981510ba1a2ccdd552f8ed25cdcaed416582be058c0b28f6888f3139cbbe880508f1025e04b809d0641157e0b6829f11ae09fc974855f0c7d2256246844909ce5c8423c88950ff154460859812a9fb03ecb6354f78a3614d29d1c77f32414e261f8938902fe4e8a335c34707a21d0433547d787de0f443eb54f58dea2882a6ec6eb306135e60e88d78a27344e48e883611f6d51b6014946ca98b093c13f479d8f3a1a54bb34c258e961d1c3a48c24a98731c42dd8c7aa92f03bc041548ba14a3bb47f09069071a0c8aa3bc0e301ce3912420c3490e962104a5d4229ad0208bc11480ed010551b601383588543014c1508082a8d316fc2e28bd4a8cb2f942dd8bda8fdb1d443f6545d8eae672aa2ad53d289f1404a25c4f91891512684286f521452c4e58985cd2c812c4ebd385c50b7e2c4aa23c75731e21dca4dcc6970d1e26e273bc03b007200d473b543f8e960e4aa1ec5cb0b8e332aa1dd3eb1622170c58c53eb8b9a17242e28b06a1ff4fb49f550f5a1fe186c87a5437a1b242b41b08f6ca85b00bc0188358a84f17242df85cd1611508625799748f2319ec38b87910b29506693388bb32bd503e3a083d529cd50362e696b8a817102c2e6817f292d500e25f84c100654ffeaf99558a7fb55cc82453fb81a60344014807904f54fde832966923d54fc62f395fca7d305ecbb353e7868e0f441d94e2d897e38b29ebc5b727754de62da9378a69b4d34a7753d3af4668929e6c75333b94f1e03b83aaa7830fdc1a287830a1a04ec47788592a914ef69de827a88c7118c2c48534a6771b5499d53bd853e0a843ba533fa67e09ea9ddc3f90e960f4c1a493b794c25f3c47f9a2ea7671d4c89093a1347e1dd29d2c2a7055a0e0a9c7c73f289d4de61e989f78d72593ca2f422b845608bc11e814a908b21144fb53779842352c633534d87ba378a9a2c347127933462788cd0a67b097c1c2533987c649b2993d327265637440c780ab03914caecb48532a64f38acc628082a6430fcc988927f2ab14c7e1109444a63b0aa415282eaa60303ecb7a52f381ae5b92977c03501c24b92975c0e32ed549c61fc927133d128b61ea8a2c8cff1a0c33f9934a5bb03fc0f18186a5a7183c39e52cba4ce16fca2352b58b924d6a954c1b512a5048e2df92670f564d6c45d954c80170a24a2d87ff017a002c0068122a53b0824c075299841e4e6a94ac50d1c4611d41c7854ea4ef1024ab549e7a4ce22b423a89e6a4cf16fc48b87ab0b7e245c9ad86dd0e9616fc48b96b924ee499c60d5277922e24242df85b32a85499e48b85bf26b6674c48b85bf0dba236460e52638eaa19944c752458e4a0ed2917c13112a5385e1f78e16a43b1c64d114e1787a649da63ec3ef0b660f4c20348fbaeaa021cb0247d78882385c47d468d80961f5c63e44e387b65fe415f834f2a461b1c1349850880f1c6c159877f0d621b541958799120e23fc485884311961a349508881060e0c14c19987b080e110421e80dd09c60a34c4151ef816a6184a5951cd8b6a5542805c6b5201546b636b940ca24f1d4c3bb51098cd2542272fce5f1d5a15047535071854a0eaa725c3d307e64c44488927d0fb2370e3cb871923dd2a6e1f7964a95171ad48388dbc94e70fe4c7b4a4b87f24d0a510ca9326564c8a4d2c40f1b8524863e487a0895b12b494d8a9a895b12b451080b5006a00ec49089a507ae4424545846d250629cc7504921895a288405a8921006a00dc1f181311b4e67ac72544ad9496248401c803b0d7216dc256979d112e2a2c48394570e82389c4d251098d6a2434838d3ff20e112b601a803b095941c601c803b20171cfc3114a738b6629ca7f7c3d707a62ea27d1c0ff03ca0612742c16b1c77081ccdb4e37adde0d8c419880d1a41005e00b9a589c63005cd154e2d802e61b2715c0172fa5235e00b88d68343005c0d04e29802e4e92713c0172b69389600b942c9c43005cc144679802e19e2293c0170a4d386600b98da9c2b005cc3f4e13802e601a708c0172f69383e00b93b29c1b005cbcf4e0b802e5372703c0172d31380600b96a49beb005cb384df3802e58ea6f7c0172989378e00b94c29bc3005ca1d4521802e14826efc01726f1115600b84549bb3005c9e04dd7802e4f32476c01711d9375600b92629ba7005c93344b9802e12e26e8c0172699372e00b92ca8067005c0194083802e020a4efc1ad13bd371e6e384cd099646b26e3ce8509923a0a4efc1b113be03c41008dc72fae10926e3c2011b82277c3e696ba93bf08040d889df1b8e1f343a992b30ee9371e10081b108424acca7449df802e08044ef9a2b075205dc1c094e90e5e10843e6877693bf08044ef4dc384de176a6e0c6e5317536f639f92ea9b6f1e24c8845dba6064cac2ed4db385022b8c150877a9b5b182c3a1834511dd36a680987bb20151cce39b872d0e6664e26d3c01707b64fa41a7878d0262) (q (ReplayFast.packedGroup 6 0x20343fa8ded139a2704147907b1b8a39ea4e6c49909fe3aac975909a902703a47278fc91eba3e1c7e284cd00920a3c0ac8499229d18fe3b794ee8adb05d42b640f980021dbc0008eb1010a3cd407c80f1037a03a40ba813106b653bcafb85391cfa1cec28d851d100e0e1440982a51f1a3d7c7dc82890c7e3d648bb463fa56607344e6917325ce18fc9584fb981f601244e09725091e49027afcf8d01d23f7482c80fd20a601347af4f8d80aa127c04140f98ede03e27acc0ab1d2d03e60ba856d29dd02160008eb102ea04c40d780850dea0d6c75c8fd101c2496c26680a90fe6202c690811f20ce03e4bb840858dea00043b780849cbb14144e0408580023ac40748f351eb206bc0d8813106b653bc73e851b0a3a20343fa8e5d009203ec0428eab1ebf0cb4b92408581d23acc0548085099a13fc74b89c1051245f272ec0e91cb93d6609889530e453cd63b781311f9218047e24eb19d621bd488f860524b53cb6a6292b107093b863c4814b0f6a587a72ece5d1aee417a75ac2a507093ac6758876f00013ac637a8e9d9d3a444c30091189d3b181430392509d2f014c6a94e7d824234840af90589cc30e9c0414e3b81f60502138c95304e1124e24989c09c0b500424084530a6d380ec6480ce9b0f036c6b4c0871d65354e7088033048e0e1269cc15f02a63fc20b1c15502c63d625a1d7ff01563742000c6f500012a86070964a88fb01346a94373ae9e003218cc497138109c6085814a81871cb43ba409785fe1f443a987790b16254c3c49752802306dc8f28e8f099a549a000c3e300020044871805f8872472a008c00130d500363bc858b0b06052a000c13106b600340008fa7002206f40d88e8f210e479407080fd023e20343fa976c802304c47d3805324da0e1c39d829b002211f48198e8f01c23acc04380891e465d64843400181860a54006813106b61bbc04b83e7037a06c417f82710632575407d8807101a20743fa8833065e27042458aa129de0004ae58dc500be41ec6c390a30ec20dca000d4ef02620bfc0d881bd07ce0d6c69c8e611d623ae43b087d106e61eec73d8eb50002163c0f3818695431cec396851b0a2e0e0c97392b1090218fa18cc6ef1c9e3d7c7e480e11fa20c647e687bb0fa10c6607f95aa812f030c0068053026249b4b1e83870e5e1cec1a892e705364ac4b23863f08fa025c18c8aa12baa20343fa832f086a3a5cbbb8f2c954310d47d84097864e04c404b82719542575440687f5085e09c223ec131265611f2550c42f1f71025e09880970a6e113401942719d3a371484840c3801a66a4098835b0dde030c138815d024220343fa8aa107ce06f40d882ff16861e246b48ded02d266da6f6ce5d1b8a3f726b4c207041639747ee92f31dc12d0e21082070fa2419a550c131002210d481f447dab7e53ba138cd671ad2596c7ae40c3801a0d6c061815d0242201c3fd832b065e10bc21a90471c0a380c8fc8169171e06c4cdb8f3521220734b7f40c382623d741f1801182d2014cb1e8387028e052c14d92b12c8e08fcb2c847d01050036cd4832702620d6c8a08ded00223e9c8aa95d5100e20343fd87f5001a474c138841d08420bdc06181bd03623a3c6e29086818704c47d395d5100e1fec936872f23da1eec8f48aa101da030c7914aa196860902138c2010416421cb948f22802337b4193914106b6055c00895d5101e219c197843504e220e61c683a484e345840de81b11cfa41f40448eb2802337b40ab8327228266a40988f8d071a0cac197842f086a3ee47d88fd1037a06c47278f5f0112028c3f988171072516c00881e70f763f32008c38d02ae108420f81cd05ee04f40088aa0801b57544038837071e0becc44827103ca003484381af1d1e03847594ded826237b46b38d691f4e3d740b4842f1c763ee26f6d9a906b64054b278deca02b0cbc1ad842f02ba10d40908807101a1fec3fa901522d240fc0de81b11cba5b947ee516982d2598410387530cee053280ad9a922d24054823966f084145a68b48207084145a60b491691c0a380cb3599b6971f05a40768b8eacdf0734100820b1fba5efc770566182d21e248b48e032cc259ae0e6820503fa3cd4bdf9090acc305340a3875b06a652426f6cdeb1bda474c819965b82d2081c210814d028e1d6cb0f564f88560cbc8e581bd03623a3c843964badca03f43f9880b023d59067bc89c11fed51a6ada87f2a8cb51a4a32556d91f255b4aea563f98ca16fc62d563ba5c614c2669c5c119a558b663d83ed186958960819950900b139cb9588052ed1443e88785fb222d586687090d1086a43bab03c207288958160558032a3cf012c0238eeea28f478c3dd91e6a283451c8a08297051245528a0d14722820a348c9514785160a6414a9146abe70a3414c90b6abdb42fc14590e2ab9f1254ae6c0872bdd204635585a315e51cce408845e8ac7158c39955c5808e139c247962cab6f05b446b55b58532628aa55c8d7095252aa6bec3571af9567e7eb907303ae3ba26bccd7903d2074c0f28eca9af3355c0e881cf1dad002e17e800a9adb567c6bc8d6cab3f3b947e981f120ed48de1059570948f123c2728a4696bf5d9c5af4eb3aab6028a752d2371d66132475252378996133491b559784a63742ac1c7bf041e1f02abdcf1d09ce46d28b2d16509d2139479f4ea79c86) (ReplayFast.packedGroup 6 0x365e6cb8f372202075c8244fc78c0e3f1a823c607244940fe098903e89c31cb43b944a7894e3254270465589965c7c00d87f30caa273a81fc3e3070940564e08fc51fa3011c7654fc98dde5a2ca2a850109f265bcaa08c9a9f8b00dcb6c4fa98e5e1dda69ac1651a693e5e15380829f2b0c0c6984f93892a57ba743c15d02b6054c7f34e81abe657b2724c4371d010c6673f8e491d0e3a0c18c8e549f23055c00d4f6fadf2028c0438f3a9cf73c1473980871cf53b2621b8f909d83013ca4b47239f3639247c787231f2535b6029808296873e3486492d121863d9c96d8e6702ba006a4ebc4f90a0256c218cc2990631204e73882991cd11c8e0b08299092e006a236d2d11ed23d447228f791ede055c7e842cd8e5e1dd2138cd792b3e07740ec8ec8823f08dc6b640019f8a11b4a8483e302621bbc00094ef0a722d0c39d851b13ae0e14936817504be0f8c098811f30ee11bc036807b264e090208fc25f02620f8c0e4939b059a08049938a5300da57d423740019f8a05dc1f1813100021c8c4098f9d023e07247448ec1048203b41388f969d8300043918813023e3a2409883e303923e747e281ff03fa3e5a08fc131000211b439188131f3a3b047e281772a120f8c1ad81af01e251241208fc901fa097c08f9327100e013c3fd8f9490273b043918fc502ee11b4a8483e302621bbc07a83412736235c15d8fa9039207fc101820103261f147e4825f264e01b40128a532bea11bc29b8ea51026145c9f68a1c9f930f8c09891ef1f913ea61f18131016a0b6c7e44ec187c604c413283a7070d1c8e7e2817708da54241f1929b000204c41ad86ef0fa21dbc7d489530b121d84936838703921c8c39d82650a6e4054c3b8c9508de635401294c50106450406a80ed1d82390280ac17701ea0d046eb939b059a1bb402996e131913f16236950907c604c40e58fc5168702ac05a83e3026253bc29c851b0a3a3a5c237806d16853f161f18131039602c405a846d2a1200047d48fc51f920b6c3b34fdda1aa46847e6c43723293f261c283870e7605e47acc53726563d627e2cfc90ecd3ea605880b507c604c43b785890b1649b41c3873b04ca14dc7acd7bb01053c6e30091b89a9b079c6a64ec19d82038c7e2880d0fea3c6c7e6978909fe27048114f1b9e363d647684f979f521fcc40595d520513b067cb8fdd1d813fc624d829913813f762668fcc9fa30a6400d4fcd806a011c94387f310163f147a98f9b1f1e055cada409782ee09043778e871d121dbc04b92af053239027e4c2a305520e1a7e2d5d50242057480c4fb9900e20343fd87f52eaa13cc9434e419c8239227d4cf1d2f1246f2720ce411d0e395406e8f589f2b05dc46b8241039a3c74b9591b49f1b039c0718e669c7f039c71f4f7b8a0213e457d4e3f81c6037471f41159ba214dc08a94ea9ebf41e478281e31ff13d6e8698fe51eb3126c4e04f55808e00dc7288ff71fe63f9cbc4815d28d13cd6bc4849b0092055c14c916e9d6b18147ad4eb183ae076c78c4d1f81f6126c68f4e7d806e3bcc7658f0302ba012469082990936538a448c16102aa3d52275cf971ea63e647c98f9509d613242a388909bb33e5c3028f669a7311a404149d782623ad493644eb9f323b042758f948ce704844eb880c8c7f3bc47f281f121a111b600081310dde254c1f18f3503960724391846d0ee212a43b5858b0eca542c1c3926d054e1cec339863f149e020c06a80ed1f3a40a47448eb3010e3c7231fc3e300ce34e431f834088db0f8c0988f35039653bc29c95f71d621cec253846d274a49b4a178e7d0eda376407a863f2bfd3cd61f18131016a02c475887710952162ca85838724da0a9c39d80830a6e0094b2a4eb1826253bc29c873b0a365cc41c24eab8c0646e2049d8050dd2024c0194e91a32a435421891aa8ecf4354042c6052379000637783270002021415687670ee239f61f1813129de14e439d851b0a3a129c1c295232e6219cc05a935d0d9a1a7cc498df29cf739cc7bd8eb31ff137b6253844d192a197c2414085810a1cec99c409381265edc0e1408587c60212550c6930d4a13724e6c90d0e7e56422afc32b2d150216000855f0952021419381310dde49b4b1e83870e5e0a9c2c5938502962734a8586731a72020c17a80d5154134e6098802531261a7c9ae9972954303b455084351f663a648208d691e5d2a867d490351d2235a479249cd810a16be19385ae902748e49258f4d1d6e1124ae7463f8dd6624a2d7d4350adb10e421a90e48abf02143bb872f26710216000876d07c602122aec15b1a710b1e1639443063d0216000926d0e760212124c0c7083616ba07cc25f1ba102163b594ee80030c9c098808501f2512400086f506b63ae45508fd080031bd475880f1037a021419380f9289200040ba813106b63f4407e811f101a20cc445856d049203a492d90670abe0a9446b924d091e26dc4e0923b051212942ae455fa42a3f441c2913f0e765bbc995855d9b965102124c56d06b604c407c8fd1010a0c9ca2480fd023e203444588331d6203c40de800100a2496c2ae8249054a56fcadb84a5249a26dc91d4249a42a3f441c28249227e0d44b77855f288115762478495249a48ec2ae94008adb03e492d860124ad03e637a80f91d620004042813106b607241bc863f0ada1dbc07488131cfa)))) (q (q (ReplayFast.packedGroup 6 0xe40b0880f01ce01240a2835d04b65e1440c86052116457479480ff071a364a12dc60523f905160248161101e02a44328839086e18148ae40a981ce1414972409f82c220e421b915a802700043c4818b0c5a027c0778d6d101e004c26c80a921c642a486d861b32dd02a631680010152055c1d1846c815339dc968862d000202a412d8507028a394400d8fec84b7398c85780e30035051602492d106ba141c32b87e500c61f9c41e88770fe6096c87481b50289096e00d84c91cca1184738864b2b750516735976d20e902a623685070151004e07792d1037e004c86f90e3215242dc86d861b099211844468065906a570a009c06502ae004a032d2d11fe63fdc4cb84f68027023c0d992d1028a265c0248065216642bc8529069007613241c680ff0a0e586c009948e80cb023c968835d00ca43c485c90ed21d203fc1c682450c361324b06888508c10516968850701523fdc7f08fe31fda00e4122882d0c3620bc12d40a9809202a485790a52f0a0512054c04925a200e4aee806310ca21dc41c90bf217a204c85d409f80021e240c5809f073a02a414882992169062eb7182a332325de2054c8670c5a0e740c583a30151219e0248fd0873b4b4486f8e6921c639e485490db099a1fcc30d89ce831739dc71f92d100c61f9c43b87f314a6195c0c5839d0036398a32bce6f0036440a1cec813031739acbc48ef8815339dc71f92d10f1211b4054804902ae0e743f287e7053a219c45f87f32d860e94529873d0716531412786310316195c87a90ac8153136486f8e6921c642a405490da873b055c3f28867073a20e400d90ba88db13647f98e511fee3f847f680a9899a186c5e0409f836603cc16d82dd31b235b4316880f30c6027c4cb80a920de3bcc86b90e32152436c0f1861b07ae2c9a054d1e725a2055c05480dd08da00e41ae806321e243b487488771027186c264846081533bb41ae8ef4813f18b400080a9013d203e029829d010502a631692d10002618c28380a902ae3fcc7fb84f79fc23f8c7f682450c36132412d961308c1027e8378fe71de6438c854809f21b502a68f392d108da00e405487e51fee3f8c7f688350c365c12236d48b1dda139c24390b08153577443288391dde41ac85f90bb013f078c30d8aca80af162c3b785890b061dac02b8ec1050a0a8c14e809f015213dc23682dd03860c4c4078ed3062618142189138901f224476980e71d6a203c2188f82901f5774432843110723e2a236c1c5062611b227bc4950936123c7de94011f8111b627b846d10260d742188faa89ef22440738e5308db3e7c2168fa081533d447b48f791ec63d940ab8039071a0914054947708da5c2ca008f7081533da416e81c51ed60c4c2148f6c813f3b0414e82a3050a3a1c04f80a909ee0b740e183130a0a039c4e0880f06c210c4800480f81ce00dc8198e57200e40bc41684cd118d13de0738e5d1d023ff41b1902a8153039c760829d050a141430289c11f8a012c808409f89ee02a404f880f01c627047f383611fc1203eab18e62813f3a1c01b8121101e2024433839d01c6027a1cece511cd220e473240a99d0e0b741ce80a889ef4b4424d848f2802442a1cecd6506be0d8485540a9806e04844048507013f2704b20882d1fc5015e2c587610ede16243b580570152027c0e582d9073a224427b8d47132a00e44648ec31d7638f42668049229d232602387e70fe623226a3cd471f4e0a4c7bf4d4785220a647c344f789fe126c27b8ec51eba351c72749959f0a3afc7238047006a45bcbc448c98a0218149438e4c873b02a47ba89951d7a3d447228f691e6a3de204fc6ef05b60b740e2809f050a0a741ce88c91da6204c1ae86051f5923264648f6906ba3d8a1cec39d1e06126c7d884371f4d3c0e1ce88910152394c769c6051f49394e4098e53086e3d5a729d5dd10ca20e421b8f88902710dc7c0439d81523d447b48f791ec63d948f38157093621ac0a2c865107102a606e80e71d79015e2c587610ede16243b586ef1d0e02a40a281cb1c7e204c16c85051ca6015c1ce8ed320660a4c7fe4ed3abaa20347698f2310d63c1a769c1d71f723b363028e8c873b0a4414c839d200a417c7844e53806e27047298361205e3b4c72b9789008e45ba729c9c1006e394c7669003099a011c46387e2902738fc40995d5101a1fd45298ff11cf3437c73497891de5294e88c8f032f1239c2409ce3f1eaa3b2a0a2c0f305b60b740e288131cf2027c1428fff09360514898835f226d027e16d80f305fe1e2497e808305a20b8405a960f0dda294c3558f590836105c28c809e9fff27047408f1f8c0a40ba740c35f06c23ffa73ccd6d132e270424d81452169265e7f08fe706ba3fa2409c0dd2e5e039c1af8ef481531dbc743858b0b121dac090880d0fea265c0e58e3f10261404282860521460b640548e7905223a3273ecf1f03b23b4a409ce3f1d0e048440687f51cfa3a0480a8501250e204a740c4ff09364a1c73849979d0e0484406800101e6141c74085010a0a18148518285010602d44cb50a3806e4b944e080471db93a067438d6d0a0a40526b6c2851ada3a02848d091210207bc7ea509b9e3a42140f19028a12307a40f1901ca0fb5b9405180871dcd016e02d80e31c8141ee86a8f1d03ae40a282fc1d72b81416628084f91421414e30385ff236d) (q (ReplayFast.packedGroup 6 0x21ae002816d0f12160c3b0886b337a1a64b104885a89e5a2c7e483ef009a012c8b34877967a24345a0486b90d6160c002816d1dc2052c39b81270a6d21ae3b08583000a05b43c48459000e5882433c741344520e65c68b930e8658da230c02908c120be1e09732905b5de4ae988389027513c1f7968a8fcf0a7ca6247b19d0e3d440ab8f688e471c8c0e981cf20391c8e84081d91fa919ce14a89c08caf13e4cb6465581d611ba283c5e90bc606aa054d3612a4a06d46aa400f88b2001c3c4973b0152003c35544f7806e00e401a8e4688db123c4cc4271910a0a4414c913c812709c40494461805a06aa1cec51d0a32647a18cc5b10b6e2c82149c48301d7184c8a6408f81d6023c70195a480af012402b40658092019212bd5fb028b1bb4a3a40939aae35e477281ef1fa5017e0e781d903b6423a00dc15b1121004e2178fea8023116400382e305d20b5c315973b0d55003e3d895da80135ccc39e400580021dac3b780130022001400d805f01d2003c004401b852e0a3c14a87e6801f1dbc3b5801b092a003a00dc00f003610ec37a90328037055400d843b0dea3a3a007c43b0dea4762004c0110ed64b443b5876f00be004400280e90026002400780930dea3fda049d2db0036055c1ce400f8dea39c2004c6f522090016008805f00261dbc3b580011f1a001473f90c3231640648c9918f006a01240aa84972e86095c3f140058026017c7c6809300221dbc3b58001028a371c1498161105a001418c81b509ee00ec004948f0fe6003c0528e48800b20b402480051caa409c32a901e863305846e3831902c220ba18cce8313a2420a149ce6721923f949688f9084af0a4c12b40938022017c009876f0ed600047c680931f1e462c80c91931d0e575424b8049101a27044358257906a44a2049c01300be0044000876b0ede05144168f8d16860c6439181610125051641a85068127270400d901e8023017c00987610ede160c3b587890002116429780070396070caed83bf0222095c0a28093073a1bd432b90332ab60042049c29508b2001c3c480e90dea11b4233960f0d8e098404992a308c111b637a80e9052a3254230c43b2c82123c8854257ae661b34ce782ee828b1dac3b787610026017c29781c30f12116400395db0396000412b81110ce605149a996090d9a52cc177824b14ea12e20a2c7610f12116400395db077e1d8422c80070f120444aed973302c2039c297876b0a0e583c64a84611ff6409c7a981452041118607384611f3646cc24789c088c3039c24d846c84af399c96d8f6701c63d6a02fc0130ec21dbc2c485830ed6095c295852f037e118402f876b0b0616243b787610026095c295852f037e118421d88129073185439e48138ed6160c2c4876f0ec2004c12b852b0a5e06fc4098460906b51848a0482d892a126c8d74813886e466a283c291053244aa27bc4372331118696d839d09ee1e247f28d8d219e01240ab873d21a6432424b803b00021324283806314ba523c0c588772196111c8538461090a092c30b86e92d211f9e8a094612261096e125977884af004c3b7876b04b60e7412b805f80be19ce302918e84af0b8c32b8e87073a039c12b81b70ce6017e37a805e8ce7406489491930092347a32bcf8f0dea3e9a12bc39d1d0e095c37a860523c9095e07390192252464c83f80490526126c12b439da1861bd4871425b873a096c17186570ce61bd476446578ce6039c37a849b0532195a12dd2db05c6096a339d86b086e467a32bc9c1086e406a12dc25b09ef1bd4c35439d873a039c27b882d0dea126c14c8f7d13823fea27bc4f70cae10ec81346578cae10ec7cd46578522039c72e44f781ce1bd424d84f70c0a408a27bc29108db27046ec439da5b6096c07486f50a0a590212dcf670a0e3d6a0c5c0390c36125cb58414586c219ca054d42d08dd027e4d987fb2b650196026804b201d015e02580471d9d004e3e4858b0ec21dbc2c485830ed61e2400080570a5614bc0c58013028a03bc760880f050a019404f86571e3e1254073815500363b3204fc0e702c2027c41c816101ce412c8068e59209a281c1ce804b093627440da8fd8813f058407388350c0a204c1898431242d0196077880f1d820a140df809f1e3e039c02481550cae00ec24a86050fca44bc8f2806522a1027e23681611d820a1407780e70092027c01d84950c0a140452e948f088e120421b9202813f01240b0880f04b613dc01c835d0152219404f4145802600043c4818b028a1f9c4338605110b44bc14991e490cf0a4414c882d8c0a44f23f3c7e71e3e39dc073804902aa195c24a801b00c639d47468e8f10ee186c74584608fcf39dc07381610fce20b441cc4950036181472d482d9db23964826904b008e20b23f3c16101ce1f9c41ac495105f006c21885ff0c0a3a6c3dd8eae8fcf01240b080e7105e06d441a87e70fe614043028ea1250e3ce241ac49b086e47fa417c605102748d47508813212920b6ada87f32f11204e24d96e6828b004c00087890316049c37781b301e60b744078145050a351497e80830e7a61040118358828b03cc0a288130c0a44ba409cf1f0072203c073804902aa195c24a87e3105e18148a895c323c9195e30291d6828b0b740a28605086e44d227bc4372265051616e80f3028a11b6302843720750e7621b9038828b) (ReplayFast.packedGroup 6 0xc6458185b315fd0a86282914720c219cc7e5425781de010a008c2570b1616243a987890bda146429b8b5f05fe576c26084bf00224e6c16e40118ea6001434e86a90f120b5c46481c3019a0044150831f0abe1d9a16bc1bd2ec2023cb9e97310ee9095e00085e70ea61e24c65889504ae083c3de81c301560ba416b82ff0d56130c28d80ea84af1d4c00297b10b1616243e0868f0d3e095c02796d31109095e00287530f821a6434f868f31965ec42c58789111a00042c58589046206f444282571409225611f88c89123199c041488dac420892442c0830086380417782a70ee921fe0ec81dd1da921de2d989f690d73fcc0f78efe9073431c0f2906c8f63055c3d8483586b25314161831e8d430674c7344d78d221a8426b480f885e43123ebc6910d42137a004c2c300111ee625c94eb08ad1ece2808ba8870f0e041c387392e35097e12f80328f630e3400546f3861e0d02378c1772ead1b3e1a883828d5b091c6cd46558b7653f227bc2df282113ae1558ec089bb1a4435182f288db1464c0194b932e50dce16882e10d550b9634886a305e1045634a94ca81531a3cc97401b80361ec204ec4a1090d026e00393691a86366444a8d2880230b5c26a8010812f1b3426e40658136034a007c64d15aa0fcc57340058ede160c00240098dda0c7a002c00502ee1dac00780090f120004032852b0a5e06e404b4065800a05dc004976300c9025e96096fb0ec209049cd873d00f2574c175406585fe4a6c00281770ed6003c00483730f1200042c487611c0a09049cd807900ce03c417581c9022a044404e8d5d28c25de441a890300ca00a42f681ab015217b43b5968b0cae11b40bb824101e203549cd832b012e371c275914f13820e8c80c409d85d6576cae9824b0d8e119c019809d05e10b565e385b3177d003e3b5800e822b4d4ca5984d9011e574caed400f800a06c4118837300120f3c0de81bb02ee4e6c120807901da0f7c94d858300f60b54c6a800f0f765d1c3dc83eb0ec20bfc3c48001083a0aec18f826d298a4ac4aed82ef09b21ab4a27865705ca0e6c4cc86f502290b967bd82e5088b13e460e42e5868e1d0451694a110f6233c0bf8441185e308437886f534d9095e4ca8656801f000400787b70bda54a428c9293132d003e12b99bd2bea265a004c7890002003c3d985e90ed60024a4e98d50902114cc6580ea85ab06ec70242d3a05647141c7914a845f13e42808c0680b713e44e14009800a05dc00785e90ed61edc3d987bb040608fc0e6837304620004c658589090e08bc02d8009016a265a02dc1bd00b508be10695290576203cb70400980025bec2c4878905a60024377929b0002203c1a082a323de14a473b888480b717a42c48487047e179cc65820d040607340bb82310f1200041e781bb05fe0b54a94805b05a6121c37a822f02290b4e2c492c12c1e098413395db2e820d62117c487253600044cb84d908b210bc3794115a3be47947919033210e55e4747405b80b654a417f83cf2536000411782d305ca4ac435591411c8241f43f787fb088a0454960935304c2576ca198358888b3c5c8d2972b210108be000822e85ab06ec17f83cf0b12121c94d817704620004193880f05b20b3c192960f09ee136422c95db068620e408ac1150caa111416a465596c60fb45a844458fae0fd46014115822a0b54173c4f916710b561fa83ef1731045643389071216232c440844507360454114c4f9169104563eb81890d9e2ff2047c6953121003e3b085890b061dac3c48001001e1ba4c6a934b0902114c075400f822a0014007876106e6023c3dc808f0402632c3c480012e8e002405a81b905fe02ac3c4822905ce0b5435598490986146c29b4229b192157c32a400983920bacb7d852b024e0022047c7c70d1e1a7c04782f0822b00140dd82ff03625d1c0de85890b06121c11f800f251e1d843b5837302ee1e2400098cb04521ee408a92c126a6583c36395db08ce0b4c355946d098504560008177047e121c0de81b10376632c11483eb079e6324118822f05ca29d4715825d132e1364ca9811508b20d0c43586f38de61bd419588771682273459e487790ee663c5a8839b23bd21de4e695e3169921ae22c8838845f265cb048d48845363240e687c7045208bc347869f2bea033c177802b0536099c237886a801f1d84c648005047e1bbc19383410546003c32ad8cb319208c400091ef10ed14a6294865490ef1bbc43b408f835e023c117400f800a1bbc3b098c9037a632c19382310002003c26c88778cae231ca2a400f8ec263243b58005047e05dc2c4880f30c61bbcc65928f03760bfc16782df037a0f3c1a082a32c1e0c9c2c182310f12000422c95db001e0d0cafa99bd07d620e6220887f10f623349c988cb24fa1f6444688772bc220e2446d98911225784446437386e600142c1957286e71dac1b94999a32217dc8c74373800a082410387890ec266f434c8372932f1bbc32b9455132b5a2c19587d689ef06f427b8884800b1dbc00244578066374422b48bf8dde195ca2a968b06560f44c33486bad161bbca2a832b07de221401d91a2800b001443585592c4a001443587b3117e15640b6814b0a3a14da464c0b10385231e3eb968a917f1e2422c80072c3e1dac00642dd83860b740e24891831231bc64095d918c522360c4979b1761))) (q (ReplayFast.packedGroup 6 0x3abc26592328de333942e29a568dc34c4c98d85968d5b133474546a1899a1324751431d8d1e1a5c18e463f866a0ccc041462582c2055481745a1832206742f74283ac8e0a0c1a8837e8adb5ccc1ac825105d913761e08420884f0f0421344d5a8065d9a1e1c2672c1d0e1e63183d117a10dde0ef81db1dc50db6078976085c303740748f1c85a309744ca41059ff244740f88f04801300240028b7e802318fc7589843204900260088009036604120cfda1721e5041600481730022001437782d10ee20b843de810506da1a443519a5d17de067c95e82ee86db0014008800905a21bbc170810504361624295875302e61e2439e83c106da06d417593ab05566014041833508390db61bb82a72ba5041600880090a5614bc3a981050f124b4ca70882f29bd0b8616887710b1214ac3a9878927421f04347869f0d321cf417093b327565afa170c52f020a5384a6f86a12e650b463a987890eea06d416896d509b90b4698e852b02e626fc39e42a19c220e1207bc537265614a200dc0d901be390a005c5b70b622e22004c6ef000a004400480f70016006c3de858b09521d4c3c482ff0542221417082d10f522042150c753001200443c482ff0222001407b800b0dde006c0db87bd035e1dc410a82a10b46240cad2838707825a5c05a995907850a863a9800900221e2417f8111000a03dc00586ef003606dc3d081af01221dc410a85b9035602d405887a9290a562c1b682d705423f7200dc58b0ee212a43a987c30f82168437688850a6e06dcbde82a71119002e2c58753000a004410d80090ee20854101801b04325ec40e680f709521bbc442958b0ea61f040db97bd054e1ab44e7800a87873decb45832b20f50db6a1a856d20f503de07b836d0f12004400483c309aa1bc400084a90ea61b842d085370a521d4c00486e107861ef4008878905fe135437885a10a6e03dcd0a862510220af482c8e068de30ef40e544d581ee0db400484d50cce197c3a980110f120f0c17f81110f7a1bbc00086e10b42240c0ce85372d2e129a370c0f70bd913563a980110f120f0c17f81110b164a643de80f7000a13543d497650de201e400085ed106a240a26ac011078603dc2f6875305fe240c1e0841c8787162c07b80090ee21d4c00880050f121f0c3e088d10b421a3c34f86990dda58a4088801109aa1a840009733078513569cd8d3a801743547828a071ff2002c86040f78ea60014008821b0f821a3cafa80090d3e080c10c87712f62162c0c880f70002072c16c83c38cae204ca1b8605227103de25480f705de41647cb43bf881a1b82004c0050ea60efc008800901222cf4529878905fe04444e087bd036e0f0c0d5839d0002240c29b8359331a13524e0c75300221e2417f80050eea162c1df9353131e002437787c113821a3c34f86ed2a5e22140db82ec877f00143a9898f00222cf400481b70122294c3c482ff02222bfc1e181ab00020e7448183bf0a6d0f0e3a987890eea0f041e1873d00022a5403582a5053e565a57fc75300221e2417f8111000a2cf44c787c30b42240c29b86a100020efeb08835880132cf4004836d93ee025a004ca53039600143a987750b160db459e80110f120ef400082ff022217b4481973d2d2e1074a3c835928ce00221b6ca53039600143a987750732004459e87c30f821a6448186ed077e0db457f4b3d967a02d459e8011000a086c3a988d0967b00143a9877500225ec40c8800107322bfeb45944f2fbe195a529c011000a1d4c00086f100f22a52503d0e51ff20e348604145a74205124fec94704de24aa4fbc4bb0bd9273e4c08fcd2869223631393b280230044932888d0bd92706c1a8d550f8126ce36682f0911b0044446852f29a122360088005111a02d40e449998dea48b2446c58b0ea6223429781bf09b1223617f888d041e265e05a81c2911b5ec43c487c12bea06f4b69888c932b1b3415e82ee91a357d43e048c981e257d2346c2450d19231e1c7838d23a922fe8249017071240d2317c81f030d095e1cd97d8802318bca2880050022095c0e395a505d23dea12bc753117e4dfc481862f000a095c3de858b0002004494c97670d525d94bb0806701e2374c0e4841d024e5a5c18f48bf8c5e17b244aca310b622a0a339cb710b662daa317c58b0b121d4c00880050dde5ec4317820f0832071c339888581e64bf403580428ce70004002944f2d16195c19583d1234118be3a980050f821a64008955d2f62162c3c4862f038e0714b69810702960892317c58b0b120004377823f117e010c03583408b5f27f484f455f8b5e3f72282c0f300850be617c90791ff2079488043199d121bd475c42f985f2424c0ec8fde85f3074ca4a42df83a23cda12bc7c10f861a74bb340118022001418c86ef0b1214bc3a981730262049c16c82572ece4dfc48186950d3a18bc3e083bb28f25a5c3ba8d272755095e2f681bb026214ac0b987530f120b7c3e082570d320be444642df8ea61e2416f947917de1cf212bc1bb0b1205ccc9e825700810b7e39c87890f7a0b7c20c946d01d6504a1bdc37b0ee90c6600883190ea600143c485ed16be4dfc34e8903020e1f041ba81bf07765ccc0474319802200140dd875306325ec4b4586052c050c6600287532f622344b4542e99ebe0ba477581d71fbd0c1e195830685d307440e78ee285af) (q (ReplayFast.packedGroup 6 0x1a743608e310e160cdc04c9625083e08924f7c9ef085610a486149efa31210d486348b58c0a180488a439d81220e7425d95fd1c2600b49cc97470b4a22d44178d4727d627bc1e88ad2916b38543b18e2c905f1814aa144bb89761b04a58439d873a34e2339d55728f1024687f80910bd616869278607222d03e625988b532b5024604890ff1a75024607c85a10ce60e7469c83d71d020242339c5a107ae19cc048c5b70b6602445df4673905e1f422d0c0f9279e168467485b1194a39dc33987d08b434f3c07c8b1319a21f446838d390bde1684c5081c717120cac73f850105b6635c6564cd1962620bc6688cac96272c4c3e88e789d031684c774e7f9d56435273cd3cf1cef17ac69cd11d0c064952589c5b101f22c4c3398cc2962716c49e780f9105e2c4c1f583ff274e0b5a589c7490a1a499c45d8c9b0966279c2ce8cbb02f625cc6f194010a6120be07c86738f0e02d419e833f039613640968d3884bf517c45d926681f319cc07c8c7918de143464793cf105e39dc3e8825f32ce39e212fcc5528be22ec9ea926681f319cc9e7882f162603e41e8825e81f30f4407c809117b103e61e880f901222fca07cc50d07a20fcc93392cb117605eca2f81c701f202d45e3482f8ce620bc63c8c8f18de16c42e28c55191e1d2428680b5038e05ec73c8c8b11be2444998859d0966318a73cd8df16c6318c1fe84b324ce354e45d859c905f20bc6a98e2f8bea17e48754d53905e34ee2f58bb897ab18048754bb9a1de180c904482f8ce62ee45ea85bb105d2f5633983d117aa097e5f18091a9de04c4948873b0a3a146c0e583850122097a5eac6731772143407c85b107a22fcc16a83f3016a499c0e38bd1117605ecc224bb987a22f6467485b11c5e32921cec5f50bf2445207cd4ef02624a4439d839d070a063c07c46738ce62f543398d3b07ae39dc3e88bb918ce31ec5d785c50e924424639873f0d6a5454634c3f917f52ee63398d3b1cee1f441eb8c6918e2530c5dc850d2212320c39f86b525e23192634c3d72c46354c5d6910918d2533447f926f33d22fe26a9c3d70e224ccc5d594ef02624a4428e839d0a3605ec0c788c51aa646b446e81889cef446c92985fd0bd6496269dc67307a62f5690390ed0bfa2c4e2f5920c8ce716cc5898c670ce631ec2e28bd51a761f44b248c73121a39d647f926f33d22fea5eac3d71c5e2eba589c5b70b662c4c65783d31a761f44b248cff121a23fc9508bd517ca4a440bd987318692f5647f92a12e2a637c5c54b1387a60fcc69d87d117aa2c4c73a4bd587a616cc73b8bd50e82539c6104e7787e60f4c2db85b30b8a19ac9b582d5122259243ec890d17b934ee905860321e52c4e5899291026253bc0bd818f0e7634ec6e8838504c61bc273ad27b02f64a42738cc6309e23152735cf0103de3fd26d7c6950d3a1c320c5c007031629746d74e6992de1ee2733d2e132924ac26d8ccc109e23382312c4c9000d0a466d88de70522001c6ce8d330c4a35b2732c6e53031398e82a90670c66405a72ed24b24ba18cc8c14673989a16dc63c400b801619ca72dc6bf32a6347a72cce5903b2075c7984e59a086077476e4e57894a136224bc007092e123470f4e5587e228b443d9a129ca7178c9b94e51a72e5e9219dc23707fe43f219cc3390676020a727c33d067e020a039c5b300e5393691585ff2201392672485c10b96333a724cb1f0b7a2c32723c3f107de2aea722cc77170e505c6184e4187e60ff455a4e3d8f321e443cb4e0d8b663832539c74b14e538ee33494229c431e043a394872705031e063952880e765341f985bf0246687c48885950fb201ca70cd5f50e1538461f799889b7b36f435a8d5b120d3836999879711fe22cc9378a7e9c0f0e6c9384e039222048a6efcb0109e22c3218bd3e5062d2a7694395b915391fde7dd916b23aa44ec3fb90929bb305dc9cd4d9f8a0213e464e430f862a0c3c323430b86160c543554b3dafba2cf482e81d71e8d366ea0a82fb06023c426ccc1f303ea3b8a480c9010f3111e624784789b1b36346cc81e503d23b8a6ccceeb03de3f7a6c6cf372092078c8494b5fa1222d7a6bcc7fb153923e61f192e088ef23e423b8818933f1fc44cf488981fe22226bbc7f12e3d250e56c85c915cd0dde1958942820b04141bb988493bb2774a138b109adb038cab54d658da2367a6abd031309535560718d7685072b8c14146f3853a1bca69ac15b1a6904962028124939b1ad44e64d478b9a50f26a2c5b32815118e28d84629113055444449b7891a26da6a1c2872b7534ee1e9980a84230844cec466d82a638ea0b1c15b02c50f0e33683c2955f179c5574d1f8e76377a4e8c0df13a133963ae8e2099a71e347064c818d9a38625f7d1ab210a07b48e04b5f9e2e3b440f28ee69687430480b81d71e212576c82895d1da207647784b3d83b6077c76e4aff9f2a46aa529d42719a5291e1fa83ef15a9281e50391a88af30fec2bc4a07b0b6431a442da370bee2212352c6930d4a137a4e7d1ab20520e2c8ca4213842626064c08e9093831e34a8b49bf937e17242df8b76937f2e2c2de8b7c91a3414483186332025223604592dc910b181488e4835a3d658ac8e0482fa762342a409d3c32381149ec99852690233f2c7a49247237a418492c80db148d1ef602a80331ba2113429b46a18d42) (ReplayFast.packedGroup 6 0x2465f8a290b66005c65543798d221a6441e870b000e116426b872b0c1e1dd44798e3506f2189439b8cb2907b02b43b5882d9c6a18146d14737800e4efc6da47319bce10dc6fb4167907a373c0b34379800e116439587370e62183c1528379105935ae6ed84391bf9353e2f684190bd5350e2f3841c917f0884b34483d809a011c6a747cb854e68f235ec6bd0f951f966c58d6b00ba001c01d96c50fca20f49b48d428e031c046c781571ad51c060aa81611ae11bee2738f8a87171bec3804389917e0e2c1c446cfac8e1b3ca444fdb9ba214ca7ecc78b258d27be4f781dd03a63baa7eac5f12c5e17ca41cc0a905d60454986826a80cb019435547238e4620e47f247038f1a0afc38186aa9dff3bfc84e48c7a2d6231c8244fd3a41e18049054eed9dda48927e8cf27206e078c8444fcd8b0600227e5c6e50be13c56175994105e10c061808f149f935c0c6f689ac908310144204fbf851a11f2756c03700763efa1c4c38f22ad0b4e1c482d3206e0e348ac4e73a45617ec9124d9b9b3646ac8a483031e3920167398eac8acf46d478e91b1100a42122b0c697280d0a4e2b3856105253dce2ba8c950a610e26169838b0712402233bc7570ced379631d8de489a7134cc2445738ae61cec6f04e518c0e439a180c2fb06011d768ac919705fa3c9a2b8d5930bf639422aec5710ae61d74241416382c615727a8d959083d14862b880550a41156ea2a83f31d45050e0a183aa8aa7156c2a94ec589ca13a479e4d358bf643322aec55d1d8a05647a841659a6a059486e815d02c23dca7e0c891305d161e2c3858501053b5602480471da93c361fc874b27ba5972448c665112115b6083856c86030c0478648fd87e623f27dec29f25d10a4e25182929f73106442d4f15a2863c527d8c6572a3d3eb62788ba89f4f01e49e340718d9a01c27d2ccab09e2333a7d0c3f518613e7e19598529d9317ac7644f5f868a0e6c7af4f9b8d1623aa7cbd27d27cd3e561f6839b30bd3e467c88c910a02331a7c8c4f92ac93e3e1a483929ca3181c877440988123944cc44f8d89e265ea343c50d0b761a1a7c5c48f11453e2633387789ecb31ec7b28c34890b00c42424f8787fa0fe45a549c78ea2271a750c2791d413e1636c8f8388ea226c9c984ed2f964c0a7c0c2fd2a313dfe2ce926126b13df6375845c9e6b0fe45fb4e8d8baa3a32710c60d1c4102f63e980bc9d1b12cc79a42c385863a327bcd3d527c53dd69f0941b1a3509de13b8667305d0c1e15983ef060d3dc673087769edb05acb1048fd87fa23f279ada1f33fa3cd27b5c86f1c213d1e32f8f4713a53da637582790c8d3d9e1349a329ecb505c5c54dbd8c1636f2063c6eb018d3d8e47398329ebf1d4413783f5272a4c0a7aec39b2fb5101e1f784069eb722ec48495509eb3146ca3d4f57844665627aac349330e50fa7a9c74127453d1ea0092c09e831d54b2948f18ea20d244784f398dce0cdcc0c4f3587e65abc9ad4e9ba4fe3a6a799c8e9044d259e1f789669e5728d48fd4ee19dc2586278fc24f2779288e511873b1e3d288e795873914453cae84c8a949e5329841cd95f0813f011c04f47b181b61ec200ec75500393b2687f920c933326648d54ebb9d763b2487e4ee19dc2472421d919c9e4707b483981f31fa5004e7f380131fc90c8e06b83229d8b058c2ae8f729567022c06e8ec5111a13c4b8b4a47948e2ad41f68ab29e3f37bc1e64f09825a04c41d54d79ab8257541fa8d79100d3c1e6fa85ac9e070a5414b91ca9e0339dc0008b2f07a62bd273bce7707a60f5c5614ddf9ef6377a77fc60720f139ce3038e729df302240458e429deb1a5434e870a9d773b2475d4eef9e66423c0f190449c331afc70c4eed8c0248a2772d90f231a43e421d91a683b30764d054ee1887210dc8c84edda33a3cac17e915e9db31e8c3e84ec99d92017c7ed81e11fad3b4e054845a9da31a5c34f870a83db079c0f68fea9d9f03f4bc8988693df41e478281e92201203e4f790e7101e435a766d781234210b48d54ec983a6073c8224ec581ae3b0e44696792e4d364e1c58d929d7f3744a3d80329cb33ccc82281d721f921ae72c886b31c13af635a873f33e13ae675c8f409d7741dc0f28ff49d73181c77f4eb5ac46530a758c72d0a613a6e20492ce9cf31b3408a935d09be0b0415e94ea8bfb17f473c456d8ada1cf2747ce8f1d353abe3af873c9d5714642994ea9984a1e9a751cd9f1b613a863aa8d269d3702e4a808b309d1f02e42028e9a9d173a3c3008e8a9cdb39b43028ea89d37104457a41d983b2077476d45fd9d3617f42fa90fa9d3748842fc90f89d2330943d54847810e211a747ce8b0c0a43e2746c279063d3a2e910860721f520beb2a870a812302b404845a1905e1682743c1a71ba53a0ecf48c009d031e149a24cd1832616b21cec39d19a1024693480909cff0fc46024e79a1fa488c3019226812302443e888b49cef2bdc1e88ad0916b22d4d1a426184c200fa730c3a91cc138bec4d837e8b43443c2ff85a09a8f38c43b9482f8bee20ba5ead67911190e763028bd481230244705839c99a3481c30390ec873b33441ce4d3b857a00ca2d0c607249d0e761ce85f30b4234e66a3943a97731464589c5f30b510e760488b13073a38bc2f98bb8873b0e742f98cd181222c4e0c981c7016207143c59767025a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36694d8ca5060e329c06c83e931962bf2032c06516d10fa65de83d7046e30241fb839b319a578c43d8ca30fb224346438ca081b32ef4652874107ae312c06c83e915fa08dc72a8c0887d3106c604885b00de688c6514307860e0f6e6e48c4a860f2ef494d8ca507ae0c1c57e82370b9a381c60443778b662312183c3df0e820f5ccd993a716d20fac60499c90dbe4d2465193b512261b041938853313a5fd2032cf9100ca27e465240659f221f341f48afd046e216c17b841d1812321c65087530dca1e2436082bf00ca0c1c5de83d734264d5c486430795fa0d3c1ed97f91b1e277c6ed819e81b303646524113a4fa1f6490e8e1081b3312c1e98b690566285c5098c0906924e1c43793972542210c465891910f232446509349194e321c6518a9b06ee3e7c18397ab073e058406c8112992330245b497f318950fa63a997b119222da46f585e7193e3e4442d8c87083230246508c4b2fe63294cce82b30c160f3c9c3886f14c61ad41f48ca49bd72dfc9b98ca29bcf00046514ddb94320f4c1eb8c4b177a289c4164dcfa9920192037cdcf193e16cc0374dcf91fe4a84a0b8b6930e605ec48588810ea6373a037c8ff2542505c5b4875300de2bf4bd887cd1f21373e50c851933ba16b457e8e2d319a0e6c5de4dc9981237241e9929b194937263a5840506922864ad197cf25363294ca68d4b1ea632847138bbc8fcb1d5c3f2439785661d3413783969b7316cc1e994530b2936de7d2850109f2324a6dac35130f93616ad68d849b570d1c3a083d52ace5e626d1c9132a7131ae932819718d634ea6c2c8fd1b0934ee1608d3a8b571ae435a8cb280bf3aec2d5805e9b4311d40644d9d86161c326c7d4452cd20e02398c6c10e610a6630587430531362e1eb8bbe9b130fcc79a4d8596a60fb45b24c6987e631a26b8c3dd29d135be1e983d7176935ae66f832b16f5001e0038fd88717001c1c54065800e0192381c0070e05154e00385528adb001c2b64d67800e3db26afc007327135460038eae86e7001c1b94d37800e5a1a185c0070615270600389c09a67001cba944f7800e13da694c0072c41347e0039316858f001c1634c75800e54ba579c0071d09258e003896293d7001c4f54a5d800e36da502c00730dd27be00399b693cf001c57949d1800e4d9a4dac00731f526a600397b69347001cc764903800e4b1247dc00731d523ce00392c2912b001cbf5483d800e6002296c0070a5902660038098905b001c84c4111800e04423f2c00729211f5e003961e8f47001ca2c410f800e043a3c1c0072c511cf600395da8e73001c4814107800e041a39bc007257d154600385508e63001c966472b800e4b52355c0070d551c2e003873c8e0319249ba46a38dce660a34cc0372bd11a46208967c83171c940c5468d83ba40b2340d4ff334d19fec83965d16a118f635d870a8c4b1d0439f8bc08c370cac22143838bb20e0a30ac13b26a23fd2309ce972ffd0c5e964800701de0c5a308d7f90ce507de1fb81f68c1f183cc2681df03b63b6a307d05722210756003834f2d0e53a202fcebb03aa3c8c02f8fd68b570784791458587d627ba294c3d11f29102636f84088a4f3c1c2d5433b8b9a0cea0f6d47f08b9031e19a80c683ab07540f644d781ae23ea269c3d3322501ce1e98072819701fc06540ad8daa02b224bc585288d101e04a84d285871bac16142778dd609da1c1c5b5262a237c38984af0e3a64042ca437f894a14a21bdc63d0a4d0de63a8929485ff1e0cab44249866a0922009d8b500250b9606e95c485331d449e042918d0219fa0d1c3d3080d062e3a6982082cf0d4c68f40cb810252aa064c5cf28e502b61f792f4813700e4346405d8e9a279a003c69100ba1e8c0034017912a16cc2db8a1c800f026c00b800708b2135c05682ff035a4dfc06488950b66189450e40c98136015439b804f000e386c6a88d3308925732056c0c9002d026e0b3809b0196005c04d805d0e720dfc17f81b92df5026e05680170136059e02e801705ca03260dc82fe81371624476405d802e06ec17f401782ce068c39c801700ba0dfc16d80ad105a1dac1bc805300aa013c04d86050e61017600b8167034602b4416876b06f2014c14c8055092e001c01d804500a2017438087e31012032434896e30f46062c1c1837b03661894148437b8d461ce41e5837b14090e0e24b82990e02363c3f28d8886f7015424b800700760114028805d0fc6221cd43845f06f60f4c1e889b486f7001c6d5861b1bf5032602a805300a21ce430786111a6e0e0c6af8991134626a40648d6f1bd637ec9808d6686f30bfc09880172df60bfc30a8613024e581214cc37905320a346dc43799bd60a2c6e441a3815a1dbc416418b80ba001c30886130b06297463a8e1f2d8a062a0b3c0ad02ce005c3b79a4e82cf005c6b58da2802f001c22c82ff0d320bfc1bc929b015a005c17f81a305b21844309858318ea059c0df876f0ed6125c1bd862502620b543028d8f1b4234a407182990746062a1bdc1b5000e36746f382711a6636140b084cb13a1068e00b82ff015a05cc39581a30eea0deca3c41a3815a1a449ce801705fe05cc25484eb1c6a18940da81a326fe22542d98a1c8e6f12540034699837e1f5a1bcc1b526fd005e3488699107a1c2c003845909ae02b42c183790ede5a9c312929b0fa2) (q (ReplayFast.packedGroup 6 0x1d9a03ac17120e100e60e68059205257ac8e08203041a083c8428f1d2356022c01c9149071e01d43ff87fd102e207cb798f9d14c606ec8d04075839a57ac8e0820d0406421410791ab0072452478e830305c25bfa01cc0750a76016481495eb2382080c84280ff041e46ac1068f1d009204f40e68053017e051406280310486686c161824d048e4eb4190912d091200e48da8541237205dc0fe80831192156a062c053027a38ac05f82f700ea016481495eb2382080c842820d1e3a083c02481cd018a46e42a091b50946127c8e191b105c200ecb7f87ff2f8646547de9528818b57ac8e0820f041a04f405f814500ea14ec10190851e3a022c02c902901fe073425091b52e5617ac3fe858d0c5d02fe02995eb2382083c8d5820d1e3a080c842813d017e46e4062827d0c62061425284a102d10316af591c10406083cd0d80c483fb022c25291b12e5611243e940c5abd6470410791ab027a03141404169a36a46c42248478817f57ac8e08203210a016481480ff041e46ac09e81cd017e20646c9919504f62b8cd0d80c4817f01d429d8059205215048da80bf238657ac8e0820d05c25c24b23912c818b4e846c240bf8946379431d848480eb57ac8e08203210a073402c902901fe05a48dc8075102a083478e88191002022c17080bf09e203120c2c13d1c5505a60e695eb2382080c10681fd027a05a402a8e2a82d357ac8e0820d05c2016481482031e3a07348da8567030a123c23b816883fb12942508566827b084c842813d03fa3a240d781b70732157a0fec1fd064640a20fec21303fa4212191c213210a07343b381ff040206b478e91ab1af23e72062c7f11012207c1918e89250e3c74106820b01890c8e0dc95e51f39084e3b3813d039a0164084902904263c74106820b2356364c40a8809103e031474481bd037246846448f9c818b04240bd80c52379084e09e80592052055c0848399050a073404582131d1232848e0820f2356273c6c98323102a20643f8883b09de4a1a109c0592052055c1cc81cd037a06e48de91a11f3a0d7cc448ecf139e163c10943af81123532109c20f238107f609e839900b2084a062d085011203120c2d1b52af6139410691c0827b465409e876682d314bc7ce413d80f2020403e8dcb2292073409e81ff035e080478e8aff1d1104f60848059205201e4040807d1b9645240e6908502d206ec0de8f9d1d1246f40a98089030a47046a0858f1e3a061c10588212356205c09e418580b240a4106820f1e3a46ac06b8a1882d3016481482a5225a01e4040807d1b9645248d081691c6e3e720b4c1b92639042602c902901fe03ec6489084818b42148e08bef0b1e061a02cc16900b2081c5298b8f00b234fc78e80f11d1203143f992f2818b04247ce8ddd00b22bcc8ca815d2f7101665c78f1d02123e740b491ab0ad607340fe8209210a470407e808b1a8246841d781851042208c405880119124654274808b2b1a031402c8303310e45241ad975e8ad72e3c78e91ab02d237749bd8147048255cc84280f11d1235d48e0856b0fad35d60f48ca09a8307340de8e89194364c48de4109ac0e46ac0849195037610a48d04109a88a040c6ba91ab035a421410282091e3a470465098e9039a06e40dd9915237a3a248d0858f01ae0ebc084882310025bfc17b8f87314d32860818169029532460d68f9c98135724bc440a5899a56a40524a53a6f642124dbcf49136e3cea50dc0e31edd236e1af828b1f891ed650d8ede8e574a6c1ef8c092d1e1cac3da98df082e1f423dac3df1c163024b47961503221cac6218787057e236c05a824b25360a8c26c87b50b4203d465087cd06811ed694d878d0e7a1ed4650472b87be382c60496150322324439585b928c62772395c3df18125854366819100521e1c3c68c91057e236c1258c4b0e56294c3f289f694a7221492c8dd90c0249524eeca5313b9329e30391e0994b01fc9cd4ca187be1f44c6f98b6993f11a426c4c918d3a52ca625c357032a4a12604c2bf07be02d4714959a977b1d2ccbb4ba7884a370418f4ba1974a2e7c5d389db17412da60ce84d4906320c4b49877895fb1bb43e04a9ba562091c974845c94c70ebc7d1413d81fe0e3c09e4a1983de0e3c6a0972c942f1b6c137930894273c441c68ee291970cdc3e686e50e19212669680f50e191c5687b8d328d7b3f0cc4d465f884a49aa147c28f01ca0cc4424973487d33f54be843e7a54205fc1f8924524e50f6e1e982b31c2e1c5438c8a631ed50c1e3ab865f13a615543b94259868e0f441f986d1073629849e98f0d10f267fa122c51f1c5a4c9206cc00118a501be208874b0e820d141eb839b00de036448687950cea4c447868913123204e442993d9110256641b493cb253e0a3c12282592b7a5f9206cc4110e96241447f890b27b249bc44095492a72076c94f406f87360f5c3a093b5087a19d4b32887a80cb0364032806f07ce0f6c1838ca487b7329c1f48c9f31820f6a1f4cca715fa0ffc2e685b300e6048c46299ed18950f9e0328ca700de2bf42e680d916d254c448893311b92312c1f38ca531165fe464f817b0b664ca21f3c0d9060f01946538dc918960f74cce8de680df019465380d91b925fec625406581b2019465283e70d7a379a032c065189603641e98a191c4e3284604806f1219019606c947100c9) (ReplayFast.packedGroup 6 0x3d0c3b0876b0ede1914277935314ee29c42ad9303121a193c2a491dd0a22180e1c683d72dbd16d62788a1c8ad7295452b856b0b3629142da86c9147916d6388873f0e822924884899a8b375d1c0c983e08ad7295452b8a510acf0004364899b147a1d043888845148a16dca5c8a108ab7014c027863309ce3c3a277c055009e49242738f4a89cb29945478a7a814f1bbc033806b05ee0cac05344cb844227aa251c19d2e8d124e2f194b90eb61e2c2c1873928ba26b43eb86bd1bda30f2248c4b30e321c942de8db8891b16f49c544859d8a68a223ec5ff1a6911e6cc5879688731b6c21c445f8656117cc548a9688ef1d44224445f8e9e0cac4bd8a17260e19f47b144498b661a1a21cc74f04de18e21d7d5d31aa10d761c7838709e20ebc1e8835c87cf02440d68eaa875f0e3ca6d8e70871f0f5c1e994db1fde13c45d5436f85760cdcbeb95a527590db6d499a9486c36a4c5f9435d86ba536c5e3435da9b63fba191cfef178d0c865db8b41174a2f645e887df17d90b8604e95f90ee50b7e35d8e3a858f173426942c388ea487a145d5450b6a3d6a13ed2a704f90a062de84b30b661434cd38db9117a1c64a99424d8966093213ec59b11764a32126c3d302fe0f9c1f888ff1b9a688c43887171aa505563978154848f411c8804243a2020b7c84940e5a98251140724213838a07240b4c0f104810556a60931f01c905068638f1703a2420209fcdcf058e0332084c3f707da2bd2072c5171ee5021645c891514fd0186a7295730eb61f5a00dc06b010a3c9400d8f2f01ca0424782823702123c1411d80608213006c79780851e4a015479f80531e2201447718067037606f40d88ec71c863d247758153075e3d3495981cd041e042400d8f2f00a23b8c0dd95c11d8d03963848ec680c301447718155006e021479280551e7e014c78880511dc601a403583ab06b634846dd880d0a823efc7a287711e9d006e00d8f0500c206e476380511dc603941ad8d21101a222c02a8f3f00a63c44012806d1c6e3c2c13480b508de26da072c01b1e0a01840dc8ec7010a3c940298f1100a23b8c0348e3720e23c2a030c1411c86021479280531e22014477180691d8e38dc785806120e201447718ec7004a01b41ad8d21101a1fd4072846f098a5bda072cec700a23b8c0298f111c6e3c2c0428f2506de0f3ca91406180c20d6c072406180a23b8c0298f111c6e3c2c0308a7481cb01447718e431a4220343fa8a1a80c33cec0288ee302a603ec02a8f3f0c2e1ccc08d401b80aa3cfc072813f1e1629d430b82471c86006c0b48ec704263cec224824309960182121c0551e7e3cec24680512c163b8a109c0531e22189c7a7828d048505a653a861700a23b8c0aa816904263cea0b4c0551e7e05a401a85650892117c44387e300c2133c7a44247827e3c2c16d84390071090e02a8f3f00a23b8c31384931e9d084e29781fd9e92180c7a2413f827e3b1c0a0c0851e4a01ac784413f80a63c440288e371dc503960298f1100a23b8c0988ec7027e006c072803905b638dc785413f86b6014477181311d8e34844068809006e055411883cf010a3c9402a8f3f00a63c442b28fbf1e9e04fc785836f02821f8c1448039030b0b6c0e5414180aa3cfc6ac848d09223cec7a287650e7904fe1ad80511dc604c47638d21101a20cc029957f1e2104261c78f36810b014c0288ee31426042409f8141010a3b1a0b4c48d09223cec2978f44828304c409f805300a2284c4c8413f827e3c2c0a082e305b63cbc0a2c435007105061ad8023027e3c2c084805300a2284c788828b1dc6055c02a8f3f0aca390c01a81411d8e19b41af88191e5e0b6401c80e125de11f42468f4f2f8a3cea0a0ce430212014c0288a131dc6055c7a481451e0a06b477580ff028220543f88d54828b051421b8f2e828b04fc785839905b25a5209fc10900a23b8c0ab836106ba3b1c79781bb037e06d47828e431dd60ba47a48ef9111256bc40a85b1133d0426084880d00a23b8c09f95d51d8d04fe0288ee300aa3cfc2a08f4500a63c4414581570aca14bc79d89b7110e35b44dd8e4303723c12084c0551e7e123c02980511426246c7718f110516055c2b292e509f6270a06bc20f1419029e1a08038810b55bc336405986c6348201cc0d70072021486a810900b2029c84d80ed1ae5042604290d500b2029c06b909b205242140f391c102125dec74441099f3a021486a8059014e035c842909b01da00e4bb091bd2372579440687f52edd035e04290d500b240a40d681af1f3a3a240848f1d010e035c7594109810a435401c91bd2eca3c6a062c1872f1e046a053d1bd1e3646f4053808521aa00e406285f7238213340848555027e3c74abd95b0827f021486a80392ec9042604290d5014e00e408492b2827b4e8404e4109899a17dc8e0808521aa0164814803900f603b4a418f1d156656c4842957b035a3812053d195027a468404290d500b240a401c80a71f3a4c0440687f51aaa0db474440a7810a4354084919500b240a40ab8039037206b47449085011205142c785b12382520c29d813f102a1fc40534145810a43540dc8e89035a42140448109030e208c29787f52e3e46c209ec08521aa0164814919502ae021486a8039037606f4bb28f9d1d1204246048f1c818b3a2407892b2817f040c7e140398072))) (q (ReplayFast.packedGroup 6 0xde44ba428180da067c1f7822d87d660144b281892a2627a41fd892f0bce63a44f8837913d9067e036819f12ca029c500419f80da067c1f78988833f0fac3a9892c80db0fac3c48d2313721bb415d86aa808b067c036804510b6295c1fe896d1a4626e44e883f313d101160cf81ab00aa487c247804f00360374029916b00a24124116806d0dde01141408fbb006e054c18185090df6228414482870fe200e489d928705b63a7a181c5b724510a060cf81ab00aa487c247804f00360144824806d0dde0c0c14092190a5e3bb2181c0dd0a12227c45087fb0fe25c9c943909303663a7a140c4c9245108b603681ab050101b60cf81ab00aa013c028801b076201b40f7822c80db13bc224804f003601541d8830309ca216c03644e590b61124027801b00aa0ec418191650bd613940c98d232ecd01b6034806700d601b4ba289251a4626e44e883f3125d13bebd98449009e006c02a83b106063ce4272c98d07f225821d8c4e7243d08ae2e7850d0a91067e0d5819f00aa013c2dc9165045628f4b2b8a570b3616fc522422b8b8a171c2dd8a570ab624e20cfc1ab033e08ac140d9d114a908ae0d584490456067c14098051e72674c54f898904de2762140c1ab33a22ac20cfc22b035601a4033806b00da0a040cf8a57090a5d120cfc2810356067c79c844900aa25cc027801b00d2019c1d88925090b09041bb43b1817627f20cfc93900aa25cc52681ab00d2019c029804f00a2067c4f487a912da270c13781b784822d0a0cfc9390356013c00d806900ce01441e9824105d2067c11b80dd036a06dc73d428180aa25cc1f581ab090a1b949b988f50bce106420d8c5f0502270c4f4896d2fe62922140c449050206244de826f12c90a061e982810c161ad448683b1120e27246ad896085030f4c034806700d601b452f93c5050225e21d8c34907a61ad4486873f2fe6528448288ff12e225d41d8897c890b08ac0d58a571e7206ac224805512e65a8a224c04f0036015402984e722e90dde02780552932006c02881d7045b139c82a422b87d606ac02a8053009e25cc11591650a9a29344888e5d0fb219a452499d114aa1e94cea859b148908ae3d2822d035608acce8848484571e9422441ab835613bc3c7822b0fa20ddc224c0d709ca11222a6d38326b22932272c4e507c367141f044e589ca0fac02a89730dde16e436483e1043615342b584f114ad15ae2b584f1149915ae9c1954d12221f64aa883cf038a04c4278899a8a9b01540228a39144a2844032891d268e288423a85db220e0a3427a84fb34fd13961f5805512e61e3c2dc860f07c217940c981cd338a5d9c2db8a39144a284403293430e8e288423a85db12262464324828d0c02181445488811dea15242a683270a221104301844286ef13bc3c7822b0fa206ac034806706ee0904272860f0ad616dcce28a388c1f005c116c6c9045915ae0348067048201544b985b90bca67142db8a25142201943a3938308ea244c48888a90fb218042a4990d0e2e65342b544e5835608ac22481ab09de08ac3c787d106ee01a4033824100aa25cc272860f149a1d1c36b8e4b274e27a2307c055009e26841f983fd00a64e9ccb2896489cb06ac034806709de08ac1bb82410bca16343c787d1040601544b98053009e01445518a6d14ae11d44d09171209e3cf484b830301ba2f543f444498d9217aa1bbc3e100aa1e3c3e889730b7264f40bd819303220ddc55184d303110dde0bd85b906ee2a2450485b307a64a9cc3989e086ef134c9c1837713e108ae0d587bb045616342f385e30f9a1124004806900ce090427284f912711396027805110d63a2c027805103b318040ec444980d2019c120980500aa008400f8023004a013c54c966d129e139411b8475134e28ec0f78efa845706ac11586c90bd908ae3e681ab0f7613bc2dc85e904550de623a874d008a16cc71199a7019222e445d857f0afa4e4c4848a93299a13e427d828d12465622115c22b00b7016c4ea422bb00a0de45288a45149a28f43a7822b2bc21d041a2844886f3183c30a837909f2299230ac4f914f5183e27c8a9886f3015402785b3334e22dc4548379134115aea2b89e489df4a6c2778aab09f22952277c1ab0f9e1f34364822d090b28c42788a54845b0f84ce285ea845700044cd41ab89de4a6c0278051090a29541158939141a047c0d589e9033a29142d98b3c8357014402780551272047cc028a4d00a6008400f83ad03562a3c51e85c7138604ec30a88d10c0e1dac307422b890a4a6c52a84ef344e28f42b5822b13d2156c02a80510b66189c0bd96bd117a22ec459939712122304317822d046252f4304462f87d63732313c91f008a008400f8023004a5a0420d896d18fa1f34b36422b8042013c20c8191045515ae2dd855ba7e22912242c4ef090a156c2b584f927e229ea2b5c7cd09dd156e2ad893f09e252e4499455b8b9601a403382411405121694d84ef09f212142d993731555121602a804f090913be94d84ef0ab615ac02a804f0b3b16cc242455b8ad6156c3648a688ab72ac42ea84b300aa4c8c286891126620f842ce817b2d020fac3e8805d12e62a7a277d29b09de166c54144ef8d924a6c2b58055009e0f8424281cd0ad6166c54490ff14b6005c9918749122a244c488939311521f64300804f00aa01443da8a5b00a6) (q (ReplayFast.packedGroup 6 0xc1c890841d19160c1c37280f7337e645a1b8c6690c790c1e3e687c9191503de07b87cd10750a4e336807f0c4d03de07b829303121bb43a987c12f62518c3c484c50bda0c1c2c1815582aa1f92149c6ed28c61d4c3e097b10f1218c41f285ed0a2e4e144c385830fca132c2ba829325c60dc4b8143e587ca1bb49b7882287cb14ec3a997b10f1213143ce8d5f09e2318c1f285b720c120ee26294548f3b14ec37694630ea65ec42f68c8528a90f96575813b17ed03de28c8789098a1d4c41d87c912420f943ce948d036a03dc755483b898a20ec73846d98db261c41578f8290771ae428c93f10f1216dc249883b09e22bac3a9823710ae00046af84ef17ee3184bb3813b10b6277c7f9485797560e3c3cc890527b2554c5fb483ba7e2124c411c4f118b117862d98e3c8af315e441d8b5910ae208c5b099d316c6178447f926f116620cc5b285b314fe2d5a2f0c82316c2221c5ae964916aa1784a2b488790762d642bc99d510af64545ad483b90662d942e2929b16c61d2441d8b6111be24443ec885690774a6c5b1883316ca17843888b5b0af267145aa84f116ad17863a0873f166a44245ae457996ae15e4ce9883a8af32d5c4198b650af22ad42f08b6326b224443ec8423110e2d5444585f30be220ec5b196490b062d74486963906b9222ea5c92270b662d6a42bd5e110ad221ea2b89570e8214045ae8b3522122d82419c83316ad21d620e885a906720cc5ad883b10b64dcc6438b5d10ea2d8c35a873f083a17a46c88b5890eb27e441d485780022cd2419d3f1083a20ca428d3f1092520ee27c8b609067216c5b0882389f22d5a410c50d0ba238823c7ce9b0f1d15e62bc8e40903f17246034341857a613a013c02b004e02ac1a0481989f2301a008c01110ea10d46ab480987a20e6c1f688509003041c08881c08fd30c9cc6e45fb93ba17c4770406980d243742fd90e08fa73b94303880e8f9f54ec68485bb19ed1ee6a048857253d1ed651688588347216c36088cb0839044e1e983ef03460cac089887b0c0a1102089c3d302251e3e36f99de8ecf0d1c1e884088e670d241d9472bb35a1662384c0d70f450f9e1958038802f005c1f346fb802e1caa365c0171d7d1b2600b8b68848b005c1224687802e31aa33cc0171a7519b600b8f708c9f005c7ed4645802e3f0231fc0171121161e00b85868ae7005c2b94639802e288a293c0170a4d18be00b8e868c4f005c6a34615802e3982048c0170121183e00b8e688c07005c73c4339802e0ce22edc0171cb5173e00b8e4e8b6b005c31f44d5802e13521bdc01706f5141600b85048543005c1504457802e115a2cdc0170f7115ae00b8d1e8acf005c9a6455b802e289a2a6c0171b4d0dae00b836a8a83005c5274043802e010a283c0171c6113be00b8e2c89cb005c71541a1802e0682264c0171c1512e600b8e24891f005c33c4485802e320223ec0171c29115600b8e268893005c70943e1802e383a17ac01705e90de600b8e0086ef005c6fa4341802e37ca182c0171bdd0b6e00b8de2850f005c9974281802e37820b3c01702cd076e00b8454836f005c6eb41ab802e23b20cfc0171ba9041600b8dd281af005c25c40a7802e3742041c01725b100ce00b803280db005c041406b8c0239b2034c5ff194d016e02d905a80cf3f1c7bb405b8c0e3fe202ac57f04721822029c3ef07da2d22028c47d21a1013e0ed8ef6808b405c8ba854122f100969ed89ca80431b7c1828435287d007e998967e80376714520401783560114028801f002e13e452b401783560114028801f00a6016c0128017148a01cc4f499b30be2159a00bc01703560114028801f00a602d40278055098a029c010801a804b005c05a804f00aa005c262805303560114028801f014e006ca268a550043459401085f1039a2a7200bc1ab008a014400f801700ce009451886cb273a28c200bc1ab008a014400f801700cf1404508401780a61e3c00b81ab008a014400f9a3b0b69016e02981ab008a014400f80a700ce01ac1a0897500b625a4012896c80b71e1c4b28073289a2622029c05107c206ac022805120b2007a012c1ab008a0144279801e80471d54322402180aa013c753401f80a62aac010801f00460094b36944d09e228a2029caad0042007c01180252cda014c02d8a7b09e26714514405b80e6383450083d703225fe44d8405380d2019c242894e80a301140d5805b00da014c5288b7f01ae01440cf40d78bd224e2028c06900ce09042f4800900aa014406b9049243e4fd4912405380a601a40338021003e013c02881cd0482294408282e90a0e067e00488b480b706ac022806d00b60154027801b06ee459406b83b080b706ac022805300da0154027801b076201540279165300a13e454c8a01129e17a420d8a65130a1f7c4ea4053836e067c1438281050e601402984f91499014e0db805b00da014ca674287836e067c02d806d300a014c54c94cf130906de02d98050832105c1438a99130a09bc4a7806900ce014c0278051036d0a1e0338417083201a4053892504820ddc4b6406d850e01b402782db081a270c05d801a85b70fac9d39805128e24e4495826f08910a1e1f5806d033e2614140c4f912d908b63a987c0833f348c4dc89a280db067c03683eb045a0a0414383f112490a1e3a9896d300a25f4c74979312e2) (ReplayFast.packedGroup 6 0x49b405482bf05d6598c4d99925099e139c1e5841926c2591c3c68011035a5e2c0ce8ddf0f7e1f9425387790e7a3f3405c8e490d4232cc5e28cab05320192253c76b094e14e2008c0a9057e0bacb3189b3324a133c27383cb08324d8428f969b34b64deca4280111bbd147e3c681cb0e1614ac3bc44e788320f041a795d32f16071a267d90326c9132ed359a6f198512e625c8ccf0b76331a25cc5c30b7a339a24eccdf19aa5fcc60d44978c161d0c1a294f2890b065c0ce99cf000d111e24e858087630ec479b44018b9e65121bac4cb1d710b063f2837512a504a620283490e964eda059c7490a1a52b447f87990cea19ec44e40af9eb21b3495d80af058219e4094864e815f1b3495d82ed05e2099405780b3014e12e21f2c6472fd219021cbc4970c290e2639f86c486f70b8482a43538f16147a142c78511e109363c2933a8493639431e421f8bae093210bc40d072d07563c681d4842b0eb47bc41378e9604da0f3c0b50c0507961a985da804f0f8c013418785362a6a030c78900c105263c683e4819701ec065413d890a1bea09bc4051ea904763c5837a821b01e412440ff8f1a27ba07dc5890b1601b2073c1990065038e3de859a81af035ca5940d58712231a064cfa90e5e15043ba40a5828e0534291810d14b9022e2df99f281133f4c00ec11d003a41040448fb301f6054c052808b042a2a440d78f2f1d323024907408b814a15ec00e904101123ecc846808b21e6073cb9a956d2b82201c3a886050ff620740648f2f01c6088c06a91fb02f228d2071d6eb03810356879822323f63b341fa8a3507da51e4bfd85788193073c0738217111a0324ac6408ba11a0294071908d003a41040448fb301f6054c08d95c1100e1fec40e80ff041a083c79791fb011603542008fa281ff007482080891f6603ec0a9811b100e2074ab6853b211a0724b758f2f29062232071c01d2082078c0f28f2f246e47ea06ac0dd2dfd029617b8215014a007482080891f6603ec0a997751e5e03540e68203211a575cb7f40d581123ecc00e90412ec203c46b48e98814b039c87980d501ba5d841068f2e8113133c405908d0112035410a80f5007203b479780f11d3200d4052920b0932038c03d84e7240a1204018801d2082078c03c80ff2dfe5ca417b827b22c503fe10a808901e23a64267880b211a035407a803901da3cbc01a80a52416126407184e7240a50049008ef91aee1ff2071c01d2082078c07f97270ffe205cae39711052e0a24902921525ae458a052c80b211a085404480ed01e23be474c8f2f099e0074820852f24023a94b1384e71f264814223974c8113022479780dd1016423400e9041241e0294909858f09d23b0a052d20f01123cbc06e880b211a022c7e9801d208214bc90080a5043e3a64b9f95a71119029610a80891e5e202c846801d20821634052977f0291029610a8fd301123cbc26784e70bda17ac902820f027902267e9801d2082202c84680ff099e085490780a5041a06e42978e9924021364752808901c61254b8f80650fde1fc440e8137030e16343d082d6826f08540dc8e99006a05bc00e9041009204dc0f287e323f60a1494c8d2f00da00e42548f02814b483c00e90411016423407f82152426079c2c781b9014a3a62267cfd31122480410a920f0ab2155490281ad0372423474c8089099e038c441973e8ab308542ac9213241e2244900853b042a007482081b91d32133c04480ff03ce163cb8c48918a5e3f4a405c1ad042915660d6908c843f06e410ad20f0c0a43ca0a4c1b91d31007600e811da42617dc907401d803a08244f98fd2803b50e400e821f13e5007610a908d02da15648798f2f03a20074902993b1f66056c07e8149117e47ec21991a12e561ffc405811d06b651e20a4ca3523f608844f9401d8ab237fc448801d02da15646ff87d702923caa448c7691acd220e3f988832f0515662ac943891170df4a49488782be00dc24c8b44836f0a8c0db485785560a1a14ec29d036d07ae777885703d6079c76b48579dd207c47eb483b8f9a3ce2411c5c3096614346dc479db06e4a1a1dfc33733660efc3ce8823107613c4630483ba5360cdcaa5833709e233849eb8c1a90474a6c65f8cc11932314c1e983f30dba17249ad89110fb228b44868bc508aa32ca3ced9b325360c9c280879d11fe242c93792a11102512c41184f9193a0f4c1f99a8133cd208e2ee8cc319360fcc95a479d8a0266cc94d833710461e74bcc800109f22eea411cc552bc21f260008ba88bbb1b443698ce2877f4a6c19b83bf0bba1e7665f84f919351776278850119bd0efe9e698c733660efc28098c73366019427c8c93189216cc28685bb07a635fc47f88b3254216542d5c68b270e301a1dfc3bf18a6328c64c8cab0a1a16ec1e984b31b7259443a085ab08aa2f121dfc0f709e2333c9bc8cc683170efc09d85dd08ea062a2f2d49b25c64c6228fc51f2cce15d42f289ea87470e8c11c843e814b022407180a48cdb0aa4474463d816a6594970836d866e0aecc95436186da0d82318c3ed073662aa00ac0152dd915261ef97f6899718043028efc87cb14741ab870a860f0f9464593730b721b9418387530bd25ec42f395830af231e463184f118c631bc60187510a1a322c62a99bf13c606243a2847511aa22b454685490c0e44321f2cc8b0ea6)))) (q (q (ReplayFast.packedGroup 6 0x1bf438181ab02d6041425f85a30b4a1574048425d807a06743b68ed1007a0f2c1ab8163ac2a1b22067c20f256500f63c587630eda00f4083811111a6033c0d581c4819f3bd4bb3403d807a0cdc01e86e70eda116a01ed29b06160d7446987cd0f161d8c3b7876d083e36148fc91f309320c348cb80e9052e00f41ac8d37140a359c81b804902b2116c37786e31f7a4ea48ac91f10c6612b432c403d805247e48cb829701d247cc24c88d31f4e1bbc360845b05da097437180cf0a8201d4958803d1daa058c7d583010d310c3694d87cd083e0d743b78d8523e6234c0d58e5086170c2c15e889c86174a6c3b68ed128f205ac46981ab06ba1f343c587630ede0444185841f1b0a227a185c6a90d2e0c2c1868225001e227e72891f2913b1e2c1ac8d370a4a19e2448c9430b96173460f488da5360afc02b820f0f761f440b49924910705bc0dc939b324921ae07a873c817f081c05f89532cd1017e470946f00bd20e694d983a901f0bdc0e6823707f667ecab88f3118863d22242c48524c91d1609880a70a6d181e94d8b97188e1d1468d443b87a20e6c97b938680a3414c02844319a1200045f2404d809a01242a7442d820e5ccc38543758546574a0eec80f03ba10b4218843b232d01ae0358d3106e901ae0358e6f0c0e39b240ecfad175519367d392b28213042405c400f8c9a003c1ff8e7e82db05b4694405380a615e41fa8bf6902f31a4b164811a70a261c1568f089017171ca9f47ff869209bc36d930a8ba708dc2e942f99b2e51bc17c47fd873219da3f1c1932ecd076674581d910d51ec61a398ae8c370fec30d41d783ae3f9c77981ef21b11e861e8817f07e24ffa3aec6e71b391ab6356985723ad053ed068424829b1d346d0407d87c60222017c14d029e01f4017802d04f60f922e9c34907ee14342e9817f2a6e209c0fb473d8dda546c00c46eb81f614ca122c75704891b5636e8e8c8da704c41f181c88d8b03dc2bc46ab816a072a346c45519f519ee22a8b2486030c043ae44338daa1b4c59c442d87320f3c21b880e83bb203c8c4842d0866461a0e9c1dd03a63b9a322ca070c8a07d40f08ef08c8b3c640ee90d083af39f40eb868c88f71264ae3411980da0eac245835b023101fe332807f00f61bac7be864508f609e4019445d8eda117231ecaf501763182301cc7b0b7a31921f4c6030c7a0fa2320d7fb0df518f633d8641184618f4ce18c368cf70fa433d8c2d0c82308c31e8e53186d19ee33d8bfd15be09f60bf85b30b820f4c13e467b87d218f461b86e5183213c409e8c0c8c83190461c867507d30fa461d4485890a52e233ac63d186e1f3435586750cf64fc411b8ade8d5718f461b86e50c8230e42d985b7185a303434388f28cf71d4c31e8c370d821b9433a93f11092446a33ac63d186e216c3a986c10dca190461c8c2d0cea21240d183df011206141eb8b9e8ceb190461c98cb083630645fe8b4d334e0f4c248953c8c8318f4ce98c368c7b13e460c4603a53630e22edcf090a65175e1ff940c87d3175c5fe8c1907d230b42d993371c1a68ec60683cf186e0afc37d813d25be5fec6e043e99832175c5fe87a5033a13c460699c507d1175e2ed85d71819176e2ed99c500e630b22edc7a515be17346a28c2d07d205ec26945d789e230622c7d4b3016a023a0aac75b0f124dcc42d87cd0b06507c0aa45858df21bfc3554185830a60640c2834f0ac20f2c96f81911b8106160988184870b1da43854185869e06141c2458181b65dda1d4c7cd224d04ae1d4812b29d1115e2f58d4f10b50b2635482cb0592115a08cc049006e04621b1cfbb06c644ea2acc5070e1d090e2c2824286fb0df403a4523852e0a248c2451f8f124dcc3a9877713d625442f284a78bda4dca24dc5cf303112160cd87530e721b9435f816709090eee1dd873885eb569418d40578022147c29197f9091e06e42aa81cd0832081c20a820b0ab202d494d85810a82591c17a805685fb46ec24d920c80af015c2c190ff094e0bf48dd8ec9093710d48f142fd80163b7417e8f991e3246448a2815d01ba126c46d42fd886a0bf48a945818a46585415f83cb06ae004405585552536147c20c8415041602d410381b9091e15243e880390f7a20448b28d6b0b6636da2acc0110a460afc1e581b926c5155629182bf079600440dc855502ee4d8a2aac169002115060ba90708a4706bc008451f8a3e004217ac2a705e90e3682e917b071a478a28fc1af2aed0bf617e84351e410046008819d091d0b360c881c68023147c2918011057e649494d87d1057e0bac0c897fb0b1658541e5907110720a9c1664523857e0bacb31929b13666494008851f13ba148c3e884cf8112133c01c45238f1a5cdc3b787690ee231d41e283cb0e160fac0bd850b10261a846558c9929f63dfc660451f8a3e148c0ba931d0a9a0eaa291c2bf2cc60bac28f973707960f14008894b28ba024228fc2bf324a147c008929b0fa2157a28fc011057e649494d87d11f520f2cbd481ad0a65139e3aa92b0875f0a9c3c6882d075d133e21a91ea894f47a48df906323021ec47a540118ea602a417587bf00221e34b3184cf09ce34dc20c84a705d6004498e888b0395129e959855b1f4d0046b3180a905d64d84b2384cf0f7e139c008982f0f1a354432384530f1a1f941f2401181520bacb3184cf09ce) (q (ReplayFast.packedGroup 6 0x254c67541eb83d60e6c61a41eb91be0f5c3a0811d0cfa1e54482885318f628b443d834729421bbc159843d087e34f41478368823b31ec1a388df07ae1d0440b93e710da4e5c4858795121a1ae467f8caf10a60daa03cc3453129010ed0d983f07920f1c34f82cb06ae3392008c01101ea03b40db852f0ede047402181ad047e01e4c0783eb085210ac95791911e26462c5af975c80f3010c1e78011036e047413882a10a5e03c426c876f01da03d40b781ad047e04c4c07807905360bf203cc3cf05ae0b540f583d707a222342d24043802206dc3b0852b023a09c4150852f01e213643b5876f01ea01e411f81bb0262603c0218ed31326002410540439bf2010c12d870a823b06dc008859d253a0a840db852f002203c426c899300121eec3db842f059203b407a81ad047e06ec2f684c9023a284a217c89f07ae04c45e242c9836e264c00482a10a5e004407884d901da06b411f81bb1fa22c02150c011036e1dbc29780f501e2371c3568435085e0a8407882c90b3b1f3411f85f28593264c3dd81bb1d250a86008852f01e21a84138829ba1fe00249b984b884e306b4ba341b7802203b411f980f026206ec0d680f10a5e136429580f51d4a06dc2b08882836f02240db85f30012547444f41b7811216a40db85af1bbd06de16a83d707a2015c2d24157a14241940f18f4c80db1b9424d404384e240ec8fe8e95238e055c6b64011837206b40dd976100da14bc2958131024e162407d80110ec21dbc3b580430f121f349f881b705d60a6c21698630792027416441b782de14bc0dc806d09b200240dd81b7053a18b450b814b05420b4c267c3d71f61010e00887610b1205bc0dc81ad037601b44c985cf026214ac175926b324a1a9c216401182de04c429581b9035a06ec03680430b3a16a407d85890de60044044838d263a133a379c08907c203241e3838d06c20ccc47e922a8b3b05bc03681bb037204c402180890bd612a6264835c808716243a987c1008602a2105ccab0b66227a036c1bb041601b40b785890b9d0e36a3283d11d69082e0dc80a902de01b4283845a80db5d84100820f2e8e06e4bb0820f1a7e14bc03689930ede002426c84b90d42082c655889f181e1bcc2d9838c841713643508cab113e16cc17e406d83725d84105820f0a5e21ac0368009296a027426c84b9142e1a84655859d193101b60b781b90a5e289c03688d70952395c8b290ff1d4a204c64c4a27a63a43fc267486b82de06e45138a292ec2083c435946294535d8420f85b51cae0efa513d7610402083c20c84151326004430880c92509181e491860711e1289634986a705d9013e0f8804e83cb079493649a9935207220b6c78d032205b41134a238ab2141ca3c877a829f053ca90445f9312014c497892b08be24fa50ec8e118c231b450e8c76893b12745bc4a1d8e7e1ad46c84a1b91c20d24a6b4a198e764cf40534a17913e13c448d42a18542306a2b7c0f718a50a866188c0f07d2309c2b794d684c7098c1504a13821213e40294a11860a4b7a2bac5750bd9283637e83728c2700a40168612807b00f43b796388b3f167c2774323a5360c8a24ed29b0939177694d85dc860f4a6c1834361a5360d82190d29b06410d7694d835c94134a6c7ba4a07a5362e8233fd29b0cfd281694d8f8c94074a6cc154215a5360852500d29b1e0127f694d93d093f34a6c73849f3a53639da1c3d29b070d002e94d800a89974a6c2654445a536111216ad29b05a90b5e94d82d693e34a6cc5c49efa536655a359d29b0d6527b694d984693d34a6c68749e5a53650924f0d29b2245276694d941c93ab4a6c9ef49cfa5364f524e4d29b2761270e94d8a80937b4a6c53e49bba5362a924dcd29b1a2d26de94d8a2e93674a6c61f49b1a536300a4d3d29b1865268e94d8c2893434a6c5c4499fa5362e4a4cdd29b1681264694d8b16931b4a6c5c14989a536318a4c2d29b199125f694d8b0e92f74a6c5e84979a5362af24bad29b15c925c694d8c6e92db4a6c5db4969a5362c824b2d29b18f1258694d8ce8929f4a6c681494ba5362fc24a3d29b1665250e94d8b50927f4a6c60e4939a5362bda499d29b165924be94d8cdc925b4a6c597492ba5362dea492d29b19e5248e94d8cf892434a6c647491fa53633d248ed29b1a25246e94d8cde91e74a6c5ca48f1a536338a476d29b198523a694d8d1c91c34a6c64548dfa536342a46dd29b1a0d235694d8d1891a34a6c55448cba5362e92464d29b17e5231e94d8ad091834a6c5ec48bfa5362f8a45cd29b17d9228694d8c9a913f4a6c65f489da5362dc23e8d29b16051c0e94d8cac8d334a6c6084659a5362f1a2d2d29b18a9157694d8cba8a4f4a6c5154525a53633f2256d29b164d123e94d8b8c879b4a6c66b43cba53632d20b8d29b17d1023e94d8cee80eb03849f9403d807a1dbc28c8eab036a06fc0b880750b5a51e4047430da0e25d7c129430b8e720524180c3550d91067e0cf9a1b0a4e0f3425f84c104270d5c01941638f161494075403d8ede30f4469876f1d564a6c01e816306ba1dbc3b681a9035a0e720d4d2652ece5cec34a862a807b058c3c58763007a0444b9987630e7100f601e974700ea264c2f381c502ea084a0b1d29b007a1f440ce848f0f7606a40b1425d833a0f22082d1f50c0247ca01ec7cd0ede00f412e88d328f2) (ReplayFast.packedGroup 6 0x670c0bd8d61074a13c45d480b533f2582444181c8876f321c17e43a587a60f5c01d85bd0b660d741e78ac309f22ed437287c7103a637c2bc80bb101d0dae00086fa86b3099407d4339811240dc3dd903c865f0cdc3738f390ebe116a18ac3d3282e0f6c23c887111761e42184c53b02764ff2183ca2d12220f54ac7938d25010b2e206813b0b8e6a2c9be41d1a1ce07347939a1903a24dec84442958b6648a200ad3e7087e0adc11c801484eb3d7c0c44251a6621f642f0424f8cba0b2a116c85b020b08b43a999bd020a02e449682510e720d0c12785b7160258c40fd928324ca042457a8acf164a05ec3a086b514025282127c7530172094439c803d161a093c56781fb1bbd093e05c839b09e2474458096310211041e12785190a6658e408386c92d2d094649685ed163e145c2c194c10b6653bc08b8acf07ae1d04c5f8078820b09d428c87530e723f343c480010a66041c14a84c9140251b41ac969704a24d7c5238104852b1464299917f036a16b40cf86a909825a5c745935f148d09d67e699bd0ea61e242f687e50a2e377c13a814906aa15aa13ac0010a662804a3681070d965a5c128935f148e3a2c0dd810483f749940cd816683d3000456341d3800227ca0c5c73d015105f69b699b11f8505060a081d320da05040e981e91de1030600088c6813f247c05c892d11e6246c0c588d4809b16dc2d98c0a8093535c4d989a7127e1434278916d0e021a62023c3dd030900ee1c78bae80070fc42e382370d7216dc1e995510e3613c4483890511fe242448584fd0a02140c44b8843272622a495088250fba22043048055087e110414a80c10076150c7a9804d000500ee35c854f03f61c4c38f80470f36662434595e9013e00ec2684003852a012409d83a510c6219441b884b25ca4bbcbc2800309a209d43458683076e078c1848330809b0a5435c874d0a9e013409d83a510ca224c97292ef2f0a2a2c268865b332d03061e983f10e2e1c9429e949f331207ec0be83311006030217ec7410e7e2ec209fc13f32b10b5ea02928a84e3064cb1c97472ece1d842cf41a184e21e943a485c50f56003c3a487ab04ce0b5c39f99c10f4a205c3a4938303121d5433087a70dbe15e446e827912e6082c06581a10b3e4ea466842d78dde0c1c49087490b8a1bbc1838921139e1eaa138c9f912221f644ab826797ea036662482fd189209c462782a118ae172406c81892706245418a82d704ce4e4c1978065134a15e437383372abd0cbe4a9858311162ffa18ac66905fb13e462942d7989209c462784f9007e314a138c5a50d6a0a8462b8c4904e21d2c39f8fef126109c62d286b50c2e31241508c5727f231340988519265611b429b973b12a633442f940d9989209c42d280d917521d0417e8c5305ae16943a082a118ae1d2c49886b5189e197435142fd8542315c3a585a50d6224c206cc0d904e20b5c1508c5718921b742d2965d12221f64486999f189d09c616b82a118ae312436e85a5079e09c462982fd2cba245446686c105760cdcccf92bb004e0bb462782550e7e1ad431184590e890bf67f785a484e309c42d242d78542315c2bc840f05ae314cb3e89110fb20bf42d2827118a50bf62d288670f910b5e1508c570af2103c3a58c490dba169498889110fb20b5c33082cb189e6754626878b0a3203ae4b987550b061624702974d026203aa16bc6610542315c2bc840f0e96312436e85a5262224443ec82cb189e67544868c4d2c723fba165c6e30d7664b4315964730aa6552164c6e330aa37c432194011d61062e13786db03150a8615082cb189a1b943e6828f05921d4c3c4871505ae082c4c7858b08010b5e62487cd059201941478ae90cde1984243818908ea415409d8bf485970a3c5748237059201942e387530b4a512c2d98c530f9a216c64383eb189e533448388ff1212242c466939311661f7444088eb00aa4fbc341857b0afa449c4a8877307320624324843f08861d3431b980907ae03a46b142c9a8960554629428f851e4fc462642a1a89e314a147c5a5051e01942868c490b66123445d89092896314c64394cd189d0a3e2f4944b26e6314a138c0011fdd098e07a95fe84171de401e8772823b04c4131407d823a2f9422a811d17ca082c46f827118f60f4c67f873f0d6a243448388ff119a4a8403e84590c46095461a8f65270e0abc1f186c1066e0bb203ec8df04e231ec1e9807d19fe243447f92a1041604745f294bf0ed616242c58f650dce0ce422d407d84e231ec46f83d3023a01f45f24271823a15345f2420b823a10c20f5c13d062a1e1a08ec8df0e820f5c08e81eb1a125784482885327b209c45c599b3186a2c8c03c9553022e082a138c8df1eba30d20f5c1eb11be0d6c08e86fb195e1ae41eb87410f2a24144858853110230d412dc39b2b3210f412a83270a9107ae08e83eb274e629208ecc3504b6341446f8c7b068e047433e874107ae07ac40b94a11a1257844858881120a4f6442982b905662a1c1cd959900f2578c21e825501fa056c197832d346633fc138865107260e443a8988c84e3273424a999084b7237c63d8347023a19f43a083d703d6205ca508d092bc2242c440890527b2214c483939305720acc34289d9186a0e6cacc80792bc654143a7843d072a056c1c9832f039e56bc2a286510c6907ae40b81ea8417))) (q (ReplayFast.packedGroup 6 0x1274b18850115f513f628b849d092a1d4c27e882d158d13f624a84d187761bbc24e897d15b23d7455b84170dda041224ac3bb097625f458485b3327e23fc9378b1113ba4d3c56c43bb893a1e341dd87e506aa2b643ab8149161a25f43648b0905aa16cc58889dd07f211aa1ddcb0d093a25f401d84950ea6216c3e6937301120eec6a7449592fa00ec58384bb16221c44584849507f22b6225dc49d12fa1cfc3a08b0b09c62b1a24ec49d16222bac49b893512fa12ec55b811310ea2c3225dc49d16221d4c25d8b0712fa2bac56c83ed0ea2134427e8ac70e820e6c516999b034a2164584954902c623ec29e854509122bec2db924723b61dbc91e44fd86920fb43a9878912fa00ec28f8b0b0d6a1cfca50999b034a05ec584850b24ca13bc27e451f990e000458644d195d6127458884bb0dda1d4c4be84d1158e147c39f8f671615147e56c8753160e1e244be999b034a2c2428584ef11f613f644a8afb0a022c32268cb0715b21d4457583ed12fa0d6c3a08a2d33362164584940902c609b41f244bb95d612ec1f68ad8897712745888aeb097613442498b0889a31344563858d00020b5458644d192fa28b443d83470e8200ec49b893509262c242d983b728fa21549cb818103060ecc3458db90a262b64267c39b002a01e225dcb1112fa16e425d8ac7145a21ec56c85ff253d12ee0009373161912764be8aeb00e62c2425d85b92972127225dc97d00e62c24269817b24ca127657d93d715b112563d2897d160e17cc9f5874929721eac57d89110d72249a23cc03b0b7e0944039891113e911ae01d82511c05116e374822c8863127463041e39e9a42840f193f6885f082c3bb8669132510a635c85b7120110061ee808887af242c48c928087a71e249b987cd10b61afc4fb875c876f22f448585e0810b00ec04294f8871300ec43b42d58f9a160c28f41c7aa9255b403c41858b7252e208ac5c726a902169ab97c8807700ec08a86fb010904fe2db82d4824720444a94085822a021426741158a9a00ea057c34f298e07acc5b4085807602141a78115015e1e341e78123302260b4a6a89df030a1b0444a833725760eda091c03b010a0d3c08a98b6810b0454057803b07ae0f3c09f98a10322585436086fb274e4a141f58343038e4cfc46e838907a62efc16a8b3717362eec2df8bc302464ccc0428da504de244c42193d900410f4e05783d718a213c45e5438987ae04541c441c78df6071c1c4cbc909e22f4a0e3c1c71b162e7459d8bdd0b6e0e220e3cc510c4a2f045cd86b5177904fe09f8115015e00ec1e782bf067e071cbb092b30be2155419b87050793626cc5b41c7827e045405783cf038e1dbc1e483370bf50f2601d81150cbe62dc01d813f038e1dbc1e782bf067e045426e81dd067a03ea0e3c115079e02441e7803b015e045409f85f10f1a1d5c0e38337079215cc4b185fa87930f3cbeb81b312a50ede0ed8d370bf5071e62582bf0f1a197cc5b819906aa561435e8d7d006611442c2413f879e00ec0578115038e0f2415f833f0d821e3407d8951076e585432f827f066e1b9c09f43c9867a32c42af43b783320afc625878d076e0cf419b98b706aa3ea46df803329260e2c2279404876f0afc0e3992503660d064a98090867f0cfc5d941c7838e155419b95951bb23ea4c5b41c78d8217cc7e587571091045601d8115015e0f3c3a986e526e61f3442d8419038e1bec0aa85ec838f06144ef88490d2e50c208ac03b0ea604540d0c55b1059045601d83d70df63ec2071d58100ad02be01d83cf099100ee01d81c70262115405785190a6e4cacb22846d19a204c44a985f2815f0f4c05781c701c61724b1f40e3822a0f4c01d845518e61cfc0008c770d8202bc09883cf0342515c13380b531be072c1a081c918b615e4118817b17f61d2cb448aef031e063407141a187a6045473a80ae822b02bc01d84550002071c1e983cf022a0edcb1185b30342637c2f588fd2ffa489a0d0c267262a67a45fe81a117f10ede917803a822b31fc2df99d511fe49bc74140af87a6071c01d8001191a02bc2db85b304ce12ec03e40af87a6071c01d845519061cfc35a8001191a04c41e794cd120e23341db8267016a072c08a9363297e02bc93684690355045672b81770b9e04540548a84876f0f4c0e384f118c9022e045860281971d5433280cb0ee50e96a6d83be838f0e940e383d3076e099c07b8874878f04c450c43b7838e1b0437283a50f1200ec1e780b502620edca7781cb1bb261da0e3c1c707a60e9457a803b078e31dc2e085b328aa4a2463f86b50e7e675448487dd27de15ec63092f10a1653ba1e3d4db28a90e960e3803b07a60e94a2a98e3251231fc9178a1c874b0f4c1d2826700760f3c35f80b506821b943c4875310b61f349b988f52b06278c111821b10020b84bcb859a876f02d41a081311352029a1d2c3d3074a13c43e69373190e23d42dc8c5d271e31621d2d3f109e2316a0e3c001007700ec6b786b107a60f5c1d28baa80770f4c1eb803b079e0edc1b085b30b7e0f1c5d480b531be15e4cf28911118a1f640bd99d5038e07249dc812702de11ac2e781e6878f0edc1b083d307ae00ec62883f917310ede1e983d717560e9435a8c8727710e961e983d7007612cc2de85b3079e4cd4d4984f9176a0edc6c88793175a23fc3ad88b30b32) (q (ReplayFast.packedGroup 6 0x121cafc80310ef6609caf38d9a80a70fec90f400380a613e400140538ea62bf40518123000600249d0878905c21ddc0298d6701af51ac90f40a382461d4c05198cb0f85028ea89837700061d4c57e94d92d15000e3a98afd10b64e845c88b790146000cc868578814723cc5c385b3029a529c34040038ea62bf43e0885b16f24e845c8847511e6048c34795130bce2aec7238003243e2a345b740a189f22622043c1ad12a501d627c892a806b48a401a8605220100d60d792291d3e00d40e6820303fe48acc988f36806b0f3c01a8075035a03d49598dd926c60e0203ac0a1035a016403a835d010e1182050c035220210dc8ea82a90142524c03a40a1a20210dc8ea88d3079e5a3c880843723aa00d401d8387048e0aa40188e0902f2393476096170aa25d341d84087840648a42fb922a80eb3eec1e7807506c60d7c8ea8541079e00d402c807506c644047dd835f23aa0a8c135823713e6063c0c680a70066119c29a87712ef101d602c835d007601d405a8153245101d602c835d00763eec74f80752202056c06f95d1102a22fc11b88c7024220343fa80a3010e3cdc10c821124561954824407580ea47541ae8035007605d49cd922902a6063406b407582ba48a4090880d0fea355202cc035079e01648ea8437220203249b24059879e00d4a6381912d1e0eb47dd803b26ca0afc0be904900ea44ec1b183d900b101d639782a9152a1cec457403580ea00e406d8e9f01c200d40a283cf1d9a440400e922502ea382495980ed0aca3cdc2c087f30fde1fe43f887fb114a028407883b10232221c23d8fbb2092040c2b441199c120a5c144922d22d618ecafc87e70e6d03c624c803901c200d4ad9832b0652142423d89eb099a4182050c145079e3b34880801d1ce501d601c80db1d3e05141e78ecd2202007491281cd047e01d491580f1040a07fc82490930a7e05646e293c9014103c679b84e909ad01d60e68e9f006a007491281750072080c10682092126159479b8ef9209234c40ac83291b3601d42458dca81b705141e78ecd220200749128175007203c40b481cd037206bc9148fbb2126057caf288070ff617d4915820d04123cdc82480db2dfe0ca46cd829f023105160a291d4830f0f442bc41538cb216c445f40dda1fe17ac8f540cb9246032c06e898c8197248c06597fb1181032e4d1874b0dbe0bdc33f891327b2272c065892481bb268c0c898a1058a6074c4f8415079e0d0c460839b1346033cb2e86dd1309033e1fc891312324f64440943f087a09b4193937081970644371928507be1cc439783551a4e5fb413d40bf8a0202a627c88a08103069c0cf407ba4563d340f79064803b01ec2c180110ee21dbc0bb801d27361c3c040978b2eca0eac00080b90152366c5c08abb07ee0c22054c3ab0ed2591c78f83e3257101ee3b7808100f61d4c57e407b8b0600443b8876f02ee007404080a904825e2cbb2807b03621da431c85f328a2363424e8e0522c902a63b782f702ee00749cd80390ee20204054981102d25d940078e9f1e6e0004423922c815305dc00e939b010202a4bb2831a815305dcbaf401d8ede00743b88986803b1dc43b78769131e06ac05480bf00ca00740658081073208c40678089037a037466085c524e2303a06ec03906560c6475180390b8a204c27c86f5041a1e747a740cf807200ec2158999113d02fe054876900221dbc3b88177131e06ac067823f09ca1854152960f017e0bac51280ab06fe357429b80a7057a0c3205fc76f037a02fc1bf86930d4e0de2067c081274d032e3b787710e1e03d42c483e0817f06f475240a98ed21dbc3b8898f03561394152858e803b1dbc04080090ed2216cac1869f01520074c1a84a503564d7200eca1700760072054c23f0ede1da4ac1869f0d1e06f41f188d306f102060408d2f07321dbc3b48771003a02a4b9e87390b0603d403d8011047e06c42f68e050536078c8b28813077502a6040876f003a160c00880bf037a34bc0bb80cf036202a41d582a900725d1c14d8f4d20ca3f3c6c38eb681530e9c07d40818ede153c1ad83cf1a5e05dc05480cf1a7e090410097fb030e06840db87710c2a020425284a1083e032c79682f7039a3ab48b2828d21fe4fb4c4081531cc6037429183bf0071054e01d892e81bb054c7b08ec701ba3b0a0a9cdbb02a634842a3880d1e7e131c918428da3063d348328fcf24ba3974925828d02a60b920d0c54f0152033c69f8396830f153c05480cf02ee0904bfd8d3f1a5e1f141cb94b50ee21854004809d094a4dcca31868f252e459421840a9847e03c407a854f079e1da43b8870f01521e240d0841d00760004a8482eb31ba31d4752889e815303d407883cf1a5e1084212878d105a53541a782c5035a04440cc92b701520c7c0c384531d2d02a61e780a88a9f1dbc2a7817728f200e22a7cfa7064e34bc0bb80cf04821da42aa85412ebe153a2aac327079e015a2a7c3cf2f7a560c7a8432386460f4413341dd839607741be82ea8a8b12144a345438d52650a29ec03b01110d8e1b18088802f14cc58981b5002d14ae1ef84c8890b121449684a789f21252242c485094e0b54242c48509a1147e278849489a3125427887d0897765c448a9276892b25f425d83bb09fa2c1c0f48b11092a17cc42294b90b6e2bea0f4c3bb09a207a227ec4fd0776) (ReplayFast.packedGroup 6 0xd4029c5e92f9a014a051c087125a027c0bd802b11c2017400f88db0026028c2f488e90daa246a051d1f70362160c2fe409f8056238400983f307de23a4c6388f2810f038c11b802b11c20fc40e680130eae017400f808721fa439c6ca80a30246246c3db89e70d9a2812043c087002500ae009809f010e027c3c6801300560f043f2402b81ae252ca6b839b005624b41fb823700264364091876f1d15038e954801281af1e3400980bb87ba0d3c28b926d02620e14299409f8026027c3ad80bb12960f741a7828081770d6c37d8a16813f49ac1f5802b125a007c46d89bb11a223a493387dd29ae1094a6a97e30e960bdc4a5891312320d141cd93d9110250fc1ca98d1051204d40f5889f0b624fbc24c85032bd100ae48d8641005502761e8887280bb007c46d85bd1235007e02e801f125a172c48d405d813a05ec02e88e912361b7400f892d01721044952891124fa027c47094bb014723a449680b90822108401ac9930069027e0ce809c80bb007c2498012803f6454009d4d7003e004c496805d319623a202ec01f002624b448f805d11b6027c479840f04be190444f409f803e004c4968415123e017446d85d10f4a264c1fc85eb2455017600f8013125a01661ef862e803f285c00f88e9123e238450d8013125a0164a5b891d080a671405a88db0a1a0ee417f817b0da6252a02cc40511aa671446d805d1235007e48d891f0b8623841f6875100b2252c1e8839b003e236c28684b3013e028c9ec94090afa15fc1f689bb11a21804cd388bd272e2204a0b9994814721f445b99930b29027e48f88db0a1a1d4c4a5891b0b8623841f687850ea2027c3748f47123a36b424b88a72949016602c81310af6004c49683e3142e14cc05a83c7031e072202cc13100b2500470285890a71016600f891f11c2004c496891b013e1ba4098875306b60fb4468805931aa191c333866509ca028c23980bb2f62106c22e8fb521f2473c0b2823b073e3f1205dc1ed2c8e40fa051c5c3243648fc3dd9242813f004c496891b11b612cc48f850d0b8623843c28a1b0ea2235450b860d0fbe11d48b688f304561924376841b1156229c9a986d911de186448e40598dd21d4cc6a86470ed61dc4bd886ce803f004c9f8892c8027247c0e6801f11d2004c47087530146174c11b88db0a521ce44a581fb142d00ae278889e8027073400f88e9123e04ec009841700b207341fb823700550166ca393512aa900ae7f5956112960e6c326902c8027007c47487530026247c0e685c7027623cc206802b11aa09bc11b809f00b236a43dd930f2a8d027e00f88e90f1207346af402b91e6103400f88e90026247c09d802a80b33fd4017c3df01c500ae37488f30ea6247c0e685c7123600bc05d80591dbe034c9fd802b07c901660e687bb0bda3b5ca37819e8027073400f88e900261ea448d809f0dd252d42f684f1107a227a00fc91f003e035c20887a50276073407699a902620f74a6a9511084a40dc4c9805881db247c2ef8751003e23cca9a891124fa10443d281cd11c2286c09292cf11b603860bd8bb8803f035c00f98c101ae104448f87a502760734210963928a2264c82440d7923e252caa985df27b2368a00fc91f11b6049447082c501ae252ca18817b046e007a06bc7512aa64f64489981a803f177cb21882b104e1a0c00f40a3925a05fc46d817b013b246c9328a0480271d4c3c4809d125a247c2e380b900062384a5a85ed083a08dc374813b00061d4c3c4873924c6357c05198d50c8e274c187826d020e1dc4201801310be06dc4148d5d03ee59149f440a3890238140988162813b24b448d80b9123e04ec46a84751abe0dea02fd57100bd025e3d2803b0a89014e28b89ad0b0658ea024c03b0ae101163a489a28007000c09187532a2616e457e885b00a600e4aab80972bfe098c02280f3009202740e6880513ae035a04ec4a705f2553c121404995fa2e04123804907f62c5204bc75315fa216c02980392aae000c09195130b721e2400480490e2a2c549cd82f880a7000c091875315fa216c5ba800310b6048c3a98afd2a2616e427c8b8100922c541fd80bb046e440406d8f368093247c01d808915fa2e04bc98ce7076e4e5c1f183df17ae5c54636404581de57fa001c0450ea6014cbc993a102460274004857b012e000ca8985b915fa216c05180e108ea487c8ba8fa104de05342d9804881c3306c1fa94ce814764dc571877480a74e840918753013a002404b800315fa216c3c487c301460224076835d00a6038438a82830aee02e2076c0a302461d4c3e187c10d3e0972051c0a32a26048c3a987c306ee1f0434e94a881474e84091809d0012025c001885b00a6028c070c49507de0b0a051c85b0006025c09180092742027402983cf042e02e2029cc6115ea11d402940978ea64e8442d8123008a002466d88d52a262bf43c4803b012e028c2c580e11a02179c69982f91655038646a893b10ee1ad465c93531a19028e00e8774812f4e8442d8123008a002446a803b011215ec3a987c10d3a544c2dc8afd0ee2028c01c898112ee06f421480971971028e66d82ab25fa025c2788cb8808b028c02240d783fa3c12022c7530eee000c0918afd10b64e843c48db31ace035c070803905f60112070c2631169036e10695708147000c091875315fa216c9d097070912))))) (q (q (q (ReplayFast.packedGroup 6 0x16cc28b84fd1c1a2cc43ad80b9020a116c3768b2b157609bc3a7831507ea2bd4a04882d159d021e01a8013010e2c540518b310e221d0439f80ec8147021c58a80a315ea004c01a850d012e21dc58099d7164a1cfc0d280b88147021c58a80a300261ae435a8b010cf61bea051c0b9002600d42d9850d0efe00ec43b879916022414ceb8b25138e153456740878146632c04340a3810e1d4c01a858d0972004c0518cc718da00ec1db8855272e22042788013006a124401d8e1117021bb43c4806533ae33b435a96510a161c2c00999d719da1cfc01d86cd016a0aec3d184bd02ce2f5c3188c268147021c01a858d002600ec43b80a3143a0a84059d9d718fd028e01a858d010e12e4009803b076e4e5c43b850d01463264ceb8cd50e7e069460d40a3802600d401d8877104624ec33e938700261cfc3a0805d08aa19d2043c0350b1a1f3c00985b3010e33dc23583f9184d021e01a8013071200d42c687cf002616cc043873f013e00ec059409f9982675c68a4087806a004c2d992751982021c3208c8c810f004c01a927500761e5c48289931c6614341428c44806b028c01a80d7013e073401a80a3010e036a04fc09f006a028c55780130076264c070c3df0111027e04f80130076028c01a83ad265a035c59899e912221f644868b2533ae69f458040db833a2ee206bc753061500d6043809f01ae038401a82f7083a036c0718b1508b607a43ef8b2a81c7036c06b80350212027c1a48087002600ec70897f3046e21b443892a11caa4f64414887908820b2c676845517ad036e07080d7013e00d417b841d014604243a9878b010e31b457a863d027608dc6af8feb022a036c76b403581ae027c08480e10146021c009803518da2bd42bc803b0ade4994ceb817b18fe202ca76890c806b035c04f80e10ea6028c04380130e7200d458a82371caa2f5c0fd8cc709e2019201ac0e10ea6028c39c80d7006a038c0fd81e909e22c02071c013007600d404f80a30a3203843a984ef01ae0424bb3817b297621c4414880a806b03840518035167e1bb45e7890309e22f1201ac0a300260e3c070809f01ae04243a080e3129a252401a8b01145a069435c85b728ae21ec28785111b06241447f82b910a64a8426740e3813e1d4409d839b0026027c1a480d702121ed41ca40e181ae3a3c05184211326038c0708087013e004c58a8b310cd6352c076c67b159d03864c98087002603b467b80e1058d03b62e385f32455038e043809f18da2bd411b830922010366009890d2aa231fcceb80d881af035c00f80a307c6038a06bc01f0146027c00999c527e236c406b8013281e04a42db8bc481c74fc44c9808881af2ed43a08087013e004c6368c8d01b21d4435c893118c1028e009803b01c631dc0768b1f3196027c68483f91a12021c673801301ae2f843a080a311fe49bca9d936a81af34240718c7701da2c7c04f808719ce1d440798415170e641c48887d901ad03ce0718c7701da540c58f40e381c6342408380f281c7041c08183ad01da2c7c0438ce7013e004c3bf8753199e12e407180d71132241c47f92a11c8a1ccc20d86ed055e19f4342868b064a1b6405b950d1a01041e1f6809e820709b41d680ed163e021c6738103199e038c08380d7119e23fc98192a11a02391413b8279021a03ea083c09f010e03b458f83ad0206333c3a9826d0692339c3a8801301c6035c42c88cf11fe0e4ca04930325420e645f08d011c8a1de47a082790c9233ec08689cd0c7e116409782d682073424079c09f0692021c67387513252035a078c85927b249f448992f90d0a61e2076c0ed003e035a076c0130076021c04f88ff24de5f8c6848753039a1e246af890527b2339c2e3813b07ee554c19c83e317c1021e04f801301da145c04380f1163e00ec3ab882d17c21d041cd9a01014503c607680f11a12021c04f8013007603cc5c3934912221f64051890d0e8233ec2718be081e766cc04340f1b196021e009803b01da03c428b809f0026035c47f890b2542220472298c7163e5f240438be081e303b463b80ed0b06342428b809f0026503ca778be081df52e43ab8fc9041503b642889930245027e04f8c308147004c486879519f61ae405140e3802600ec3ec8a2d121a1a345f040d780262434d3e8cfb0147675c655409f81726714a40405d978a675c5f3403580262bd41a3874100764994ceb817b164a1ad4a5088fb1c8e20cc1fd8af48057064c122401f8076004e01a892d046e535c00f88db005623840bf80130a52252a009d22f002500d605181cd006a0174009853b013e17a4071894b01ae04c47d78dbb207a081c2c1857081c7007c46d809f123600ac470803529ae004cc6388f3282e21b49ec886f1136286c2f483eb00ba0e6ca2e89ad026611c412b8f810721035e1f1894a813f23a44c98089006a0fac01588e100ba007c46d80130a76535c50d939f0e961024c79891127b249f41f19873270e252c3428e07279655249da823b11120a24c4c40358056238400f88db002600d4051809f125a0fc40bf823720e642240dd8952813f035c009809f2f9a23542c185170026631c47985e90056633cc1c84710266535c50d843881af028c01588e1002623a44c983f30112160c28b917f048d028e01588e100260f44917894a810f160ca7740358026021c496809f0146) (q (ReplayFast.packedGroup 6 0x4a142ca23002501b6036801285070dbc00940eb81d6004a140c32f002507960f28012808f011c009427b867e004a12dc25b0025098e351801284c3115c009415582aa004a12ec585002509265d38012848f0ea400942458dde1f2a121c5590025090624d8012845f20ec009422b8a92004a10cc2930025068e0d18012842f0924009421386da004a108c731002508369b8801284133ce400942058716004a0ffc371002507f62b0801283f7649400941f78dde19ca0f9c6ef1db107be77a801283db386400941eb9da2004a0f4c2610025078e6d7801283af20bc00941d58c4e004a0e8c2df0025071e8848012837b173c00941b99ca6004a0dbd819002506be7328012834f399c00941a18dde696a0cfc6ef2d3500fe01f8012832b277c009418f8cc6004a0c6c507002505d64b9801282d31c1c0094167a6ea004a0b2d7d70025058e643801282bf27c4009415db0aa004a0add965002505664e8801282a726d4009414d8dde27b20a4c8950025051ebfb8012828b5fbc0094141a6e6004a09dd649002504e6b3d8012826b1bbc9d5412f8c52004a095c85b002504a68908012824b237400941218e52004a08ed3af0025046632e8012822b19a4009410d8dde264a085c661002504263e68012820f1c1400941058dfe004a081c6fd002503e637c801281e71b9c00940f18dca004a076c6c1002503a635f8012814b19c400940978cde004a043c337002501de19e801280c31c34009405f8e1e004a028c05f0825010e2f88520805f5fec01740338b7e021a017c043005e1bec59c84f1166d00be0178fb900b226fc0198741007600bc9d386fb07d6002c1eb846b10aa220412d8b4a808700bc7dc86fb16fa13c45b94033857e683437d889d09e224aa017c3df0026000c4c9853d0c82010a006c3550425000e0068003005e5a2c009402f86d6004a006c41707be000c009800d298e643401780330cae004c001800d298e64340178033045e003411b8003298e6434017803300260fdcaf180be8087140444e402f80261bb417386ed002608dc0178b4b14b22682017c6ed002601d42d984f9010a2d22006c00d005e1bea019d68f26ca0d5c2b5402f8ea62844416400daaee004c0c88f7a8007004cc6584a7001a0bdc00194c70df619ccc65802f2f82555c62581472b020f7c0eb80e907f60742001c2f7001a632c00187bb2b02004c7e685a0805f003417b95573196312c0a380032b02579c009928524d618443dd802f023e129a017c4eb000a626a006c0130656000c04b800d00660bdc3dd81cd005d00ce001800d0f76004c0028050801b025c0e6806100ee19144ae81410ac64d44a22937b26da0664085875313820bdc3a9968f008600cc006970308ce5a6a03bc061012e073417b807728de1c8a03bc0d100ee0292030c097039a0bdcab88097039a000c3a98013321a00140308b5f033206540d881ad2d1e4d8c29c80a700660f14226869f0aea1f1a04bd8cb094e004a001c00316fe004a001c01305ee000c19580390c224e14308801300123ea494240038026000417b801307ce000c18984192aae4dec94c83bd0112025c3399a050df603a60098fb100760e6c22240e787be015a057c0af0df5038e1fb880a81b30d1c21d40d78baa03e205ec75f075d007e1e8801e81731014078404f83e6013a059c3e3078d028e3978f1e813f00ec1c340638076276a029c3dd025501260e6956c806b0f44318402187fa008200fc3f91e51004e051805313fe27ec00f8049039a00d400980b9021216cc2e08251046e036443d88c3087e110430488ff073e0e8424c80e91166018c45888a50516669c2844053816604c400f809f00920734009878d069e0f74cd499ab01121dbc12a80b90ec607543b689630292146c16d830503325484019811d017a014ca5f8d15120e1164466900a817b0fac00f8089009200d43dd85c106723ebc9049211027604e422340b38092073405983f7017102ce00f8049039a00d400980b3135626bc05c85b30b82094411b882710f6229c461843f088218241cf83a101d21264458850d051655d445140b3802601240e680b3010a02e2059c0130b6600d2051c03500920eb400f81cd002602e408483491b01010eb4797e1008611fc0ca80e6813f01240e680b90092104401a85d90026021e2d9846a80bb214c9ec81c680a700d4009890d239a027a024c0870146035c2f498c7006a004c024897f16f2260c2d984b30b7a632c01d8b4f0af209441db834907da22649cb947d270e06040c189ad0cfa1a1415b84712ca213b428984fb0179012604380a301ae01241e780350026632c0298c01183612442de8e11272e0eda029c0870146035c02483cf0026014c4ff89fb18c2017435c86b501660a3a02ec013006a16f425985b32ca21e6428a8513120e23fc39088b305620ad43954053879e0acc9c393971216004cbf983f5006a16cc533955107c60172024c05301c6081c2f480130b060122071c5e928b9035e04380d713264e1206bc0870b06145c4c98987055a176a051c0a3006a163472440a3817212540098035010e007c05183eb076e22049cb88550a2e25244a680d715ea61cc3998183030219f42c196510e2e144c26794ef159d035e0438013006a16cc00f80a307d611ac598875b0a2e20b437d8dde8147004c01a83b710c2) (ReplayFast.packedGroup 6 0x1a1c003418b8df607d4357807130ea0c9c06080f5821a02243b983610c9200ec368859712da22fc471926f0f590306357860b0b16160c2c4810d0b6a022414d8361071a00ec47e96b912da22fc4cd89151ab625ea038d9d7016a1d4c7e680f501820bac03882a50ef103d60f38fcd1eb21d4c3c486fb016a1b3407a818b045a072475589e70402080ccde422d816a1e24ceb86cd024e08b20f3cfcd1eb21d4c3c499d7016a1b340e5880103ce08b633c82f306ea14b426c41f5b3ae13e45e641eb800604320b8c8b90c9605c20f0da1910fe59d47f441d3809e07840fa8eca834b170446f41a3854e325a0a6c7bb011103de62d8b77147e290c08940e184ce282c507811316cd030636680b51e2a65e202ec5192c725d1cbb38bb90aae13ba00ac4a7002a068c06084a7002a00ec08480e0802b129c060814d03d60fe4019801500ba0d141cd80f704da04940d285b91a7251742518133163a1b5c78641a581821d041fc84a700760f5c42a888104b503de1fc874b00764f2c3dc885910c21f641eb85f929f101760a681eb002a1e3406084a707f200cc07b8ac900ba069406d8acd0b061f945ff828b138a254a0d2c14d03d60fe425380c101ee00ec525806312222b2c3ec813b34fa2b1202ec4a701ee03040858115159a018c565401587f21d2c25380c101ee005401d8ac3034a074c3a0805d120907ae00a8ad5094e07ac09d851f15ad07ae0a680c100760fa40f58add1c1a12520f5c78d018200ec48688ff24de07ac1ab830083d7030407b8ac10e821f9456d84db0e221b5c56e8ae10eaa1ce20a6cae7018203dc5698741002a2be4253803b029a2ca448689051216214c440959904aa08ac12d80873045053607b8ad307360d140608741094e00ec01f813b04aa2c141b398bd28ad03de0008015029a03dc57c81d3245e2bb20e9c1a511fe49bc00a85c533d22b520d2c0c1002a00ec4869a7d15e204ec13340f7829a0054060803b0f1204240958089083a03dc13382c1051d0536060803b029a000c0868400829b030401d83dd011204241ee80c1007602240a6839d0ede66a20a6c05307ba0d3c9cd94d3032a06b4a908d710eda07aa077c3f30b920c1a062c03b25424e1c15c999910f60fb41d1807901fa031200ac22d0182074c077999910f600eca73826915a625644aa822f1632666c0d2807d0a22143c00a890d2c660a0435c814c802b0fb41cd8349120a23fc42992a106d24e1c15c8014845f03bc1f680c103a6666443d803b29ce09a4569929f04620eb421085831d1503be13483ad01822b04116800f15ce19ac1838adb0b72160ca2e9445092a03bc2ea8adc845b129c1d680f1045a08bc20e426988aa030401d82830a3209a41f482a1000204c41f180f12656022411687bb08d90a86060803b121a23fc950926f15ce2244cf342698182074c1a483ed0076539c14185190f1600040988537265659140a485ad02f6528435a826916510a0e15081d30502030401d890d11fe0eb421082a915ce5fcc55f800107c60a0a154d2a124de030401d8a6133ce16fc56e4281818200ec1f494e71651074e060873f03a60a041548455165201cc58d42a985020a861d6800103450a060e980c10e821cfc38b803b15922b2c1408ad302c61ac4b288494850301cc06041d381821d0439f82a103a60a045608acb25064f5c562428181820a840e987190e2600ec1d6800f2f9e1df439f851908aa2ae4000878b02920a0427742a181821d0439f82a115964a0c28f8ac4854314643c580c10e7e11543a984ef04d200040a44269928a25041d680c1083a2ae4089812a83a703043a0873f16521154569414da5062c1200bc519002d035e1368124819f19dc5dc40c18182134406786fb01771e3405d40cf92ea030426880cf095a15141fc874b090a26440e994b912d214340a688c7092a67b406b41d3ac6217ba0a6c5450e961e046d689110a8a597436e8494819f030427186fb09a1030624289750a8a0fe43a58421019e4c4c48a939301820c9c0a682bb03a60a8425686c7055254247b382690c9224cc177890f04da0bd2154c54512721d2c1fc9313029a0aec193891327b2214c1a488c7073655249e5826d2c3a0bd449982ef092a0954a7a956d06c90a8615481d3090a15144ba874b07f2033c98989390182053415d832712264f64429834908420f8c463839b27961d0c1b3826d04aa0c7415042a9890a033c0e982a3821a02220e9c0c1090a15144ba874b07f2033c989893912264f641a48421079e10d4151943e818325d406781d30a8a1b449da80c0819f25d4242854512720aa4530887907f2033c21e839b118e1d2c1a495a112f2108404383e3232d033e2a289750e9624e41a48485055256844bc83f908420c9c15589330dae4d0cb2f82af01da056c06792b107360bb41f188c6855715143a583492b4225e40858262855325d449c8349090a10842a283f9079e0aa421a82a3287e4f64489996b09290aa61e7848508420a0c49c89750a8a0fe43a589790dbe648c48a8843260a09b415442a384da0c9c151814d0553049441c42a3863a0bd4a9542a185ea0bba14fc6990736196214dc3cf0951004ecb08012852f3ee400940038dde000a067c0cf00250a4e16a8012851f0f4c00940cb8196004a146ca0d0025062e377818a849f093c009428b8592))) (q (ReplayFast.packedGroup 6 0x568405489b70a4e196414f801f28120e8c21e823b035904de1ef802b81521e9409b802b057e5fecbfc814f0167010c104402b815203b409b8267038e00ac0d1889d01e60aec043827b05da009c1328131016603ec29a81d7089e118c0a486150e6a0e02009c2bb01da021c17682652576009c13d87570b0e062c13f815b00261084111821d0a41062e0c78125021618540c541a38d320fe43a587ab122249f448993d9122a210c05494170fb61ffc0d1402b8b9a16fc2e280150e0600ac03241378d3219641a2829f01520fe43a589b70a4e069c13383232b42007c5308137047608e443c843d035b0a24af484f51141069e05480ed0cb21a643d282bf04f606b444e98a1010e05940ac80150a560bb405584ab0b9a5f8c38181a700e201920d6c0a90d320fe43a598fd12264f64a0489cb034709b40d141a7839a244c48893d92662554cb3f99ed0cb1068e092855c83431ddc12e8778833f3d5c0ad419d81e204243a9958283331e2437687a283171de42738e2e82ef00c4309417183de1dac0f1416180ca17142e18c9c8253536c9f880110a0213e445080010cae1d04008850109f22284001944f2f32241442983d510a2002428c8533022e01e4094414d87fe00ca0a3c39b120a242c42988812b3210f412a8327028d04d64608475117101ee03d8d991e6e07c4824411183860b8c0e240f5979613c45df40e5802a039400180f5022204a409a813d89f22fda09ac13504fa2e7209ac3f10d621d04a51817f09f2305a094c0e50a02536c40c41118002039207ac44501cb00440a082930bd9037e7ac80b525da25bc4ca8679024e193a049c2370a51013e0439958805b1d641f24023809e008a008c75302c603c40a08011005a024c2d1878901be04240db40df89ee0dcc0e540938a3203c493297670d2a12fc16e81d70a6d00b60a085e7002203c428c81091d56376429b8093036200b2049d2652ece1a5425f9645194a075a008c1b90a32004404981b527e2603c07285a70366005406f829b01ea078466281dc81eb037c14d8519012606d4072814d0b4d03962d1814081274fc4093801101e21e24bb3974709aa1a5426085e3301e024c3dd80e48127005404980d3062e29e2072d80f002a1e241748695062e078a008c0f102de06b493293f12ece5d1c9cd8695097e178c0eb80111879037e28c882d01be042407887bf1a8604a206fc5190f1213bc0a440d183824c74041404f83a6013c76b81df1fd5010e0f5801987be0062011c0231cb1006608482bf01be00640fd81b30682006406f819d01a204243b785830bde3b8200cc2bf04f6312c3c6810700ee006402193510d7a1f92021c5872e39006603b82bf04f603ec04392c901be06740cc8109002a03d43b180e506aa109c021801881cb1d8c0818211027a037c084878d1a6e076c04881e901c903d6043810702120f2206fc2bf04f60424076934125665d84043810707910356043821302b607fc97040d1821206744ee40c1809201e2053c20901a101fe1ef853c80e34f94261801308a2069a035c4c9099500b60fe827b2ec100660e68d390be60064011ca151cd500660e685f31a723962003c0b5000e116426c4007805a008c1938007079e1bec0fa86af003219244e6896d11920fcc2cb86e111ce1c4c447861c8033008c0358333066a03ec0168019021a1dca035c023003201ac038800503ee1dd2035c02d00460c9c00383cf0df607d432494b309562a9c0354071804600640fb8778805b001c011832700320f3c37d81f5016a3f34016843309b21164a5981f709561de4324806b8d5e182c4e686f712da266c12688e2805b001c01182cf1f9a1e2416c80190df6675c05a8333066a23ec37687a3097a00b43bc949305ee14e4327936308d2094c0d58311038611840e6806a805b12f426c846910ae04d409689531d42193a011c0710032675c05a86cd00460aec13b82ef04d6574c0188029005a3da403f8aa10fca1202011c0710032001c1e781f533ae02d4366858f11f2008ca8784df0d4a5a443238d270496154ca4d402384aa116475e899b065600e400280a701821924c1780230d361f94a0040c18d5e18844729832814f574cb9b8f8880e3006400383cf0df6675c05a807112d635244ca896f08ca1a9c15d8679014e049c3eb81110e16254c2998997261e00240028d85083e007406a8a06800b00140864071816a675c06f800704aa00641e781f500e23f343bc837d0a8214e422c8ebd02e23a72038c019016a675c06f80c100e2043427040df854e06840cf828709b1030606082a7048a06840cf82870a610306038853306fa1de2038c58b021a41c43ba4019a9b6006419387550ea6675c05a86cd021a01c47ac95f71d6204b409384690cf20bbc83881a30ef501c63ab875328ca00643b2810d064e17ac40940198ea61cb400386fb003206c40dd917f02ee0074995876100720b642da829d1b0a107c3fb40198eaa1d4c00386fb03ea675c05a810d00720b6400c858b0b121da43b285b51b0a107c956916b1d3e4754880922d2276058406f86531ac500663aa95f71d6204b42349479026a1dea003c6fb03ea675c366807130ea030400387552bee3ac4096846928f204d40f9877a800f1bec0fa807130ea030419386af33ae02d4003801906ea1ce407a40078d9a062c28c92932972) (q (ReplayFast.packedGroup 6 0x22449788f1004a4d0a054c2f70642262405489b08177282417b83ad06420f4412b89291c3902b604a8053000600243a982f709f2117a054c25704ea25c204ac0950152000c023832b0002014c0038257014102a604a83f506560bdc00080530eaa043401c8f4703ee1dd432480a907360374ce280be8153232446080070e921acc37040958002014c4d1893f1196025470e9323122249f42799715005602bc4d8409580a60004001804700121ba44d8809504da3d64016409585660fbc056883f24fa4f9c27c897a81130dac02c405389f2014a032c00700550166279802a80a70164032805300fa00ec0449a2311fe49bcc0f8c1681131d040008bca810b062c47e407f87e60ed2029c07f0a02014a03fd9b300761ac42d9879911fe49bc03f8085303e2fda042c06500fe3192029c053005501fe000806500fe01cc5e9407f80ca00ec433834711fe4a84708807f00e62df203fc34700ca0aec035807f073601cc60f407f8076219c4858881120a214c3a08367087a095419392ed008d01ae1f983ed183d019627c85010056000400186cd016a01643588065057601ac62d8bcb0e8258cc482890b10a6220401a8c1680d70194376841b337a16e4280802b0002000c0cc84ab057601ac36680b500761ac42d983b70f322154440800711fe1d0445988eb18b200d460a406580061404015805900c901ae280802b00060164c63806580a603da02cd9c5008d014e0298001000e02d436685b312be241442988ff2542242c440803b00b204f40298001000e02d436685b312be241442988ff2542242c440803b00b21ac44b3822880b31d047ae857930d200d2029c00300fd013601584f111e101264c6945f1341011e280802b809202a4024802b11da011c0aa8064808f012405f8049005623b40088703009a005407285d304ce05040b1812b02120f2c14c8659008e014c94c8058809b012401588ed009a0a5c133404d809200ac47681090092228401588ed0a761e2434c87532f6222743ef855d02ea049408580a30e161dcc28d974c8093025413383df009a00ac0428bc90e82012404a8267007601ac15194f9321a0fac0a38c12810b0254133988b0093013401584cb012a099c02483eb010a4e9c00a4085809a00ac1fb8c12809301340158c13009a00ac06788ff116624149ec8853195e00ec044806501762f243a0808500f2005464e848d0e3a0124aa440bb812a02ec1334089809a00ac657809504ce28cc51b88ff11665af4475817b096a12dc044834b069a0d14cd68bc9039a5352044c04d005632bc04a8267007611dc3a08bc907ba66a42b3876f01110256026803b00560334609834907da025465784cb0b76033c1db88ff272e22cc7cd83b2812b013404a802b1b3d025607080f3012a00540c9804d0056033429d83ad2ece5d1c64e816101d612ac3548cbd01ea241c9c98f852606088c13683a50a8503d6015804d012a00540c997670d2a0eb4075974701c203cc609803b121a32dc08a803f02d20954958827117921d044048327033d0386026802b182603345198a3716e65fcc0898cb7007e591c0928cbd0fbe3272067c04d005600eca7c890d1792115465b401387c6004a066c0650056013404a8015322a132c01d85830a2e254ca77811717921d04a7c890510a601e46094095812a01940e6804d007600ac13e8caf177205ec60998732556038a04ac04d005609f4657804d0eae00ec0158583187a082c22c86491bda27341a9842f196d013604a801100761d4c0b18109019a039414b97b104ce301c6058b4707d201346de40cd812a033414b82670ea60424bd8815500ca05042dc816300220d243a8803b019e038428683b714de4e5ca0b8b6c81c332a4bf98b6a819f16cc00597f31951033604a8155028200442f640958252025400a800304ce033410f83f101ca08dcaf1800101e903360018267012a005413e81291925025600182670d6200ec27c80e1318e4f340328c930b6616ecd1783b711fe4e5c45985ab11d501660ca81fd286100ae09b80cf07be0afc13d87a500b214ac076878d00560524043952b012a577c104804329aa49ac0668407049204bc970402b8f4a033c02c813707be00ac32f80190a79016609f8059019d04fe06797fb035a2464440891310a6033c0a783eb026e00ac0d8813f00761d0412d804c836306b448887d9005606c401d8796836300ac38b874117362efc5398bba835b033c0a783eb336600bc0d69349103d06b606799b32a5a00ba0d3c5cd1ac9068e1ff801483170ff4017414fa74e033a09bc02b019e1e9403fc10d00fd033e09b82670056053ca07818b177e2eec0678015322a019427c80eb178628844d2864904c62cda075c5190f161d5408580eb0415033e09b82670056053ca078bbb09f2073409b82670056053ca07818b177e2eec202996b123222042e487a50076539c93d98cd0c4a05ec1cc8115019d062e13380730055053e09b8267173600ac0778c06826f099c01587a507c604dc01d807305460224605878b007a58f40e3847d07d2052435a8869168d04de13383e300564eec015803b02621e944a9806500021d2c015808929ce34ac38b873f115a04dc0e385b3195104de09889531d5609c42bd80151a72152a015c02b07c61a6401583cf026e099c530887907f20d243a598f327b2) (ReplayFast.packedGroup 6 0x43cb00401d800e016469c8005005258040038003003a108441a4029800e016469c84490052646c003801500f653c40ab400580b222149cd95951bb205bc00240598002221411e823f0486063402c805b00ee03ea02dc00129de0a1202cc0c3003a138202bc0070056132c1f9801080a7001c2104013800e108400080f300260474ad280d4809f03cc027404b8e96012c03c80d9109e1a14344926f25421fac3d7859300fd012e3a5804b2ada17442868291315e2444c3c404b87361d2c420954910b202e42c987b0808f03b41f1802702ee0bb413d83590c9d010e00099b30a3267140c987e301d65d1c25f82230d2a03cc0439959256200fc10995df03ae1f8201cd9d7042d00de00380da804702140d1402184de0d2436f82b32686597c48a891310864f6401040118b6e16c44b24007800200440118006805b1ae435a802b33ae0fa2011c293000205042f48007800e04aa00cd40109b1003605a82d0800f000408480190ea60504003821b033a03c400640078046001c20e402380020504008841b0bd9006600081090032059c000801901d2050400885ed043606743a9810901e2025c0308997116a05cc297850509b10066000801102121d4c0a085ed0032008cafc8097005a091c00081090b1601b2016c001014a050410d8223044206740e685b9021203c400887890ee25a7ca4981511dfe019c02d80fd023655b440687f5005a00dc0558373080e53dc26140379c7e5b9472f402d800206ba011c0010eea263c3b981791f4e0f841214019800203b409c400d87c604c40e080b10432162c2c48240800f00040088002800b5ea42994003800600040a098cb05260982001c3df0002000ccd993a7316e1cec0028007003209841108583143e0b3439d872f057e312c1ef878d015600346698451025e08440d0828d2e6e5ef200cc001000666ccc5b8005000e4e9cbfd8191057e0f7c13d801911a60344ba482271e6619b4152822a80331cec39793a7057e0f7c076801904560bc4ba480233136045405e40238b0605b200cc72f33660afc1ef827b01da1e34083810300ee0264c4d858702d9001e1ef93a72ff60afc13d823d041e015c0c68d7b037a1624c4d4005800666ccc5b93a72ff60f7c002820f00ae35ec06440058002000c9d3819101da66ccc5b872f2ff60744ace97490146049439d82bf0f1a001411382610b063ea43b98a1f11a65cdca1482050455001615f83df04f6312c87b814b0b060752001c2bf00020f7c13d801500061cbc2f88005000e006426e94671f5234b40be8022800f000c1a780010e5e005405782bf07be09ec076878d0cbe021c0ac81650456039c9f280ab023e01c46af400580020afc1ef827b18964e04bb0800500861dac131865e800b005415f800107be09ec0538209084a008a001c001250a02ccc5b4001800200dc023802d0076000c00a800507fe06140038d64806f00040168003002a001401b803b000e0ffc0d340078e82001a01bc005005a00ec001801507fe069c0028003002a00b40158383006e1d045ce40378002000c00a8005005a01bc003800500060054016869112221f6401d9a7d005500b60168501006b536c015402d8006005400280010f4a00b44d388bf188209644b280af00b100b600287a50072001400180150bae2464440891124fa00041ff80352c9a26244d8839b09e600ac11b802c806b00d40038037005500e60578046805b10fc30d8443079e1fa4016403789e6027a01ac96d24f222fa016c187133500160008003002a00d407283f7005a0d2401c86b1007600143a095e1323a28b41cd95e329464e44482885910f636ac1198235039e0abc15b8853087a00dc1c8954914d60c9c196804b0e9e095413992ed106e00ac27f87d4807300d401680470006039400a8007073600e402982370f41014e27c8c408073000c072801524ca05ec049402d806a00b4050800301ca00e40158053007600541fb87412bc23d741cd8905121615e44298881057662b2029c0650073000c07284c50d8a3d743d94035805a00d44648921008e000c00a8237021a00e40bd85291c3900e600a926500fa06940bf85f1214100d6016810d0006003c2108035060600aa01ac039005a0d8401a82a2807300b40018421001e043414a807c806b4994954801a805b1bec0234025882a26c2004c9c9131a1d9c46040038006014c27c802512560024cd98988801313e402988f1004a24ac004892f000225ec1a38035130a00b4ce299d718820f343a18820806b160cc63810d270a00044c382ad02861d5c2f2800980060434004803924c609dc272802d338a17ac442402d80a602fa004c0530002000c01c84f90a7617740e6897b127e23c4c0f834507360fe44898f0d10a64f64ab699b3287e027c136807929ba1d0c1e64005800e011a001c039000a014c001804727e2279400080090142275415d80070d9a02d4ceb89e9088a13e44978985079a31043a787430a1a3a04393887d10aa00d2004c41b0dda011c00280091eb21e24016827904ee1c2406381270a3a1baa01cc02500a601d2012c025007200162f48b7f008e17a4002945d135a3d64a4d849f09065f3410385a080730094086832b00720bdc00081f72709009605680950656000402980bb0152022401288c912f623044d288b88113022449f402587ea)))) (q (q (ReplayFast.packedGroup 6 0xa2498c8225103611c405b884d2a320cc200dc001006202a405380a314ce5fcc03081c700b1001e02680310076006c0518007007e213c42992a1120a00b46e196330016018201fc01b015201340518349000e02bc018803b000a00fc02c86b50e7e2434ccd94a111fe01f40bd80e704e207340628060807f0004018803f08aa0954022806080370134018803b003621b49cb88531216243402785c300ae0edc35c802900f9013e000803100fe02cc02d803f08aa09540558045873634f200dc001009a00c401d802d00ae01fc0599387282e0abc0568087009e0004018803b0276006c00880b51a92011403e80c9015609541db88552b3100b60008031007619f435c86b5005a4e1c015813b00bd015e018803b127601f400d804f89e200aa025c237085100a600d802a800b00140918056804f01accd980d8804b00c41f583f32a062592002c001024614643c58005003602f43f186950d521a7425f8025012e029408a846f187a14dc2c580fb0f0604c4ae981bd01620bba012c00102d1007600e80250062192403e85b300521dac013879e8053000400e8025006200ec03e875f0eda042c04b80a5022a1dac08380f900060f8c6da805f04fa005427285710fa620c40cf80c6803b0004012807d022a042c025801d005200c403e85b3007601143cb890527b2214c001805f04fa00541f483ed33361d3c06095488097000401885b30ed6041c08286490f3e669422c82550a7204b40c68539024e02c417786790a3614c2013c459297d009600080250eda1dac0838105004e0f8c6da81310c9d0096000864901f2041c3b581150216041404b80630b7e1db4052800308f2009445c818907a21d9c1f99279133e005415d84e500964b8410992ed05da02c401581bf2832142c375404b8002067c034839b13650096000810b0c9203e4083876b022a025c031800308f216fc3b680a5017e4e0c48a9393121e09b4025896d009e056c032801509ca067c012839b00d10196000815b039a014a027c00308f215e4a8389b08097000432485bf270624549c9890f122249f446689130e8e1b5c08a83f3009e019404e95592e2a0f441a381830302123cbe7893d0e86187c28985910096026a032c99b2a0e232a027c00107e619242df9383122a4e4c487826d11ee245c414810b012e1dac08380f9009e02dc032806d002a08dc0fc406d8002056c027819f043a25ec892813480cb000432485bf270624549c9890f04da1d1c36b8097014a1dac08380f9013a0054272819f0b41018e0018c690006018c4de89c30a4a253c45f89650dae1d1cc5993432b0e1d0c1e8834712524c84c7a98f312222464be7844b0202223c429927d1102187c1d9808d099e026a031c06d00ca4d0c031867d12222f747cb8c7280db2f7c0c487410d8630ba032c7470dae00eca5780632af900c6018845500da01bc033804d00ca01da036c00100620464131824e80cf000404380f303fd01960328079073601c406e8d24806300c4026c52b000500c6000807901ae01941cd8071009a019c03a87570a2e160c05d807701e6021c06980310a66037c10b806d06fa4b842168053033e37a2018c001010e03cc2c1875701da00ac06784af2712005404181d7192a00c44d68831033d034e2c1949a810700042c1851702ea042c0c78277192a19dc29a8fa7010502ee03a85830a2e035c038807900ca0e6c05d87432d96045c29940758002013403380710f0a035c06e80bb00ca1d0c03c83450c1601d43a887ed0a1a00ac5d18dad016a006412a88cf02ea084c072404d8002034c03b81530099034e00080d701ee034c28c80dd00e201e4032839b01761d0cb658d25022e01bc29b940102e9034e000803d0a321e2c07687570b061f94c8a867712a651b400a80530026041c2b681bb288a034c0ec40f7809a048c00d805681af0044026405781260012022c73f0e8200a2010c74b0089002e005802b002302d400083e302621aacc3a8c9f03560792005c0f10006000426285b10b6e004402b80cf0262254c4e489a7008e002c01087db01ae253a023c131010e0aec02340f589e23102078c1310a324cac22a85372c8a0f8c0bb87e30892254c05e40db8fb20944486807d34fa00ac9a98c7307e60c1c2698bdd02f602d4369406d93c201f42de806c81b3008c06d406b939e03640384007800e01aa00dc00700350136003804c80bb001c02e4017800e005a074c0071a71039e0038bb88197001c06540e5800e181a03ec00700f903860038816801f001c007408b800e022a06ec00706c1036e0038a0281b3001c10a40d5800e27f2048c0070121034600389dc819f001c26540cd800e3612064c00721fd031e00397fc8187001c37840bf800e276205ec0070be502ee00389b88173001c5a940b3800e31c2057c007199502b60038b848157001c5ed40a9800e307a053c00716f9028e0038c648143001c20f4095800e108a049c0070bd5022600385ee810b001c2f8407f800e30aa03dc007180901e60038e1c80ef001c4c54075800e248a038c007124101be003942a80db001c4784067800e237a032c007119101860038bd280bf001c641405b800e33c202cc00719b100a60038bea803b001c6884005910a001c00e8059000a00040f192fb13ba160cb00401d800e001402c8001024234e400e967300be) (q (ReplayFast.packedGroup 5 0x740498025001a00ac014800904be03d2006c0b5193e006400680a10bf90036000823d22fe13940de851d2c6a0a94006860e804b000400b8021012208f4012802d30ea02d464f81bc805b000c01584f1013d009600780930006008c06a8007139202848fb4017800200142c4858b0042003c00e8263000206f40078005003a005c05a81ec802f003c00380231392000c06a89ef26b62444998802b005213c400b80488043008c01380250006003c0038023139200843d589150023000493388bb00221154023802b009200a412f9421011d0096000813106b60734001800f000e008c4e48961004a25943a4885d1222245c99887dd134e0d2400884550016057c023802b0a4a015405080490d6e3edc3c784bb09623b3a014c96504be25c2001c00f0005008e0078003004600a4017802b0b6e00ecaa888ff24de008c007800710ba00b4633402f80760004002813b0046003c00e800718d200bc48887d901b62434061402f90ba65ac9bb8ccc8047001c00dc14d0066008c00a99b3003500b69dd8c208053003c070401b807601cc0198e0d1e69005e3b3897a801f00a40008007003616dc016800f0536554447f926f002e57f407585b91d223aa436e8d88802f006c007829b002a03a400b857b0095003e0008519000a006c2db878b000e09c4098963900ba00542bd800f0336065c1a887bd02ea309471c402d803616dc002803d000e66a4251803701020a6c2dc99b307d65544cf1802e8037000400d802d12e2032c01b402d800203c44608347000e0fcc14d85190042268c494992731e6007c1cd898d10f24f6411b8f8f087a0054136832719a2010c354820c803703c4026801b000e00541ff885d122e20a4488927d06ba1e2c0028519002e039c007817b06860ed407189b0803701342628001000a064c075851900d60d7400d80a1005a3aac29b932b00621dac0d483c309ca0442016c0010fc6497c3548695000a00f43c59625025a00b4d03827b23e20b4c8ac818d136618cc8fc40318a321e2c75585370ec20dfa016c0010d3a1a54b1281bb008202640b88e8a803700043f184bf0d3a1aa434a85190086056c0438067028a4ac40eb87e105dd003e3b0870a800f000400387570b06003cc8a89530416511408585e4801f001c00280310076007403e86770732006c00a80d1010a08dc1db945d110205ac21f80ff001d006e0008005003a098c0028007003a19dc1cc803100fa16cc2c187570076000c05080cd003616f425983b704a221849cb8881113200b421f843d2ca21e6411d871d0e4a23fc4598599007e01ec1ed80b8807f00040bd82310a760e541c981331112) (ReplayFast.packedGroup 4 0x36c488400f800e002ca0780ef00e6305a005c0070076003400d808b18b61b7400589112cba2fea005c00b000900360048015322a000a004c00900760004007800d0012001c1ff8011022a042c17e818925fe00d2008c005001e00f433b8002801f002400385cd0006001400e83ff046e0f5c44087fd087d003600480070b9a000c002840b007649ec1eb899d02f64e5c47f958f34fa2444015962f0017007406d4009800e002c004800d0b9a073400189d5081200440038003046e003a008c9d50812004c4cd400f839a007c0098942801b0d741e888be8017002400385cd12ca08dc4b6835d1c0e26c2004c0050b1a00740018677039a3e9c9598053000e021419d4003800600240298001001e002404480070046272400a83ff001a002c91385b1007200aa006c00f0046003407a802a801b000c004800b00a6000401c400b801e002404480150006008c0038095001a002c4d080511881003600a857900a22622005c001001e001c01189c90006002400a83ff001600ac04489ef26b6245409d809524f205fc1e7908f08c2004405a96092b35002e0118003000e002400a83ff001e00a44ad8007001e008c0018009002a0ffc0148095011227244d08767117e002c913400980020014007801d04c6000c01180d5002e00840078007000a))) (q (ReplayFast.packedGroup 2 0x4f6400e80030cee0e6400489d502660e54465876704c6250a007c0030b061d5c2f24009801e002c00480270029003e0008007001600344b285bf12da001400e80030eae26c43a588d91226160c9ec94092a9209b4099815d0bc9002e004801500066454002801d001600ec00383f300e6003c5e585c932d6) (q (ReplayFast.packedGroup 1 0x160c33b800f0e961d1c00989b2801f0004002800d003a000c33b85830a2e00440078013824a5d7c0968532802300040028007001a002c4f087ab1226) (ReplayFast.packedGroup 0 0x134000922f00050006003800907e60004002800d003a002c00180070a2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39045 : (runProg 6 (evenMask 217) (s39045,get4 s39045 0) p39045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4099 := (m.poolC true [14, 49] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4471 := (m.poolC true [37, 38] [2] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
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
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4523 := (m.poolC true [38, 44] [2] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6024 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h40 h48 h64 h78 h86 h91 h96 h103 h106 h110 h112 h124
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u104 := (R u40 Z2030 40)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39045 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3386,Z7206,(R u1 Z4 1)⟩,⟨Z734,Z4408,(R Z7747 u64 64),Z734⟩,⟨Z1564,(R Z5427 u91 91),Z1564,Z1564⟩,⟨(R u48 (R u40 Z2465 40) 48),Z6570,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩⟩,⟨⟨(R u68 Z173 68),Z3619,Z7334,(R u68 Z173 68)⟩,⟨(R Z968 u91 91),Z4643,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1813 u103 103),Z5575,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2727 53),Z6819,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z405 1),Z3874,(R Z7460 u64 64),(R u1 Z405 1)⟩,⟨Z1137,Z4998,Z1137,Z1137⟩,⟨(R u48 (R u40 Z2044 40) 48),Z5828,(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z2898,Z6943,Z2898,Z2898⟩⟩,⟨⟨Z618,Z4238,Z7630,Z618⟩,⟨(R Z1337 u122 122),Z5281,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2266 u42 42) u60 60),Z6254,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7085,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3445,Z7231,(R u65 Z25 65)⟩,⟨Z750,Z4493,(R Z7787 u110 110),Z750⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5473 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2583,(R Z6650 u64 64),Z2583,Z2583⟩⟩,⟨⟨Z225,Z3690,(R Z7396 u64 64),Z225⟩,⟨(R u68 Z1006 68),Z4706,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1853 68),Z5674,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2747 117),(R Z6859 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),Z3954,Z7490,(R (R Z466 u14 14) u42 42)⟩,⟨Z1179,Z5034,Z1179,Z1179⟩,⟨(R u121 Z2123 121),Z5954,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),Z6989,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z638,Z4290,(R Z7651 u64 64),Z638⟩,⟨(R u32 Z1400 32),(R Z5322 u91 91),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2334,Z6342,Z2334,Z2334⟩,⟨(R (R Z3207 u110 110) u122 122),Z7119,(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3539,(R Z7256 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4522 u103 103),Z7825,(R (R Z809 u96 96) u112 112)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z5502 u91 91),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2661,Z6719,Z2661,Z2661⟩⟩,⟨⟨Z304,Z3758,(R Z7422 u64 64),Z304⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z4937 u91 91),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 Z1917 117),Z5704,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6889,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨Z517,Z4097,Z7567,Z517⟩,⟨(R Z1233 u96 96),Z5206,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2198,Z6038,Z2198,Z2198⟩,⟨(R u57 Z2953 57),(R Z7027 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4326 u91 91) u103 103),(R Z7686 u64 64),(R u78 Z699 78)⟩,⟨Z1485,Z5357,Z1485,Z1485⟩,⟨(R u48 Z2405 48),Z6418,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3259,Z7156,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3579,(R (R Z7289 u64 64) u110 110),(R u4 Z157 4)⟩,⟨(R u86 Z897 86),Z4602,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1738 u42 42),(R Z5538 u103 103),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u124 Z2697 124),Z6777,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3823,Z7441,(R u4 Z346 4)⟩,⟨(R u86 Z1118 86),(R Z4961 u91 91),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z5749 u103 103),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u53 Z2822 53),Z6915,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4196 u91 91),Z7595,(R u4 Z563 4)⟩,⟨Z1302,Z5231,Z1302,Z1302⟩,⟨Z2226,Z6130,Z2226,Z2226⟩,⟨(R u124 Z3084 124),(R Z7067 u64 64),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z715,(R Z4368 u91 91),Z7724,Z715⟩,⟨(R u78 Z1536 78),Z5393,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2421,Z6498,Z2421,Z2421⟩,⟨Z3341,Z7188,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3413,Z7217,(R u1 Z11 1)⟩,⟨Z738,Z4420,Z7760,Z738⟩,⟨Z1568,(R Z5445 u91 91),Z1568,Z1568⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z6600 u64 64),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩⟩,⟨⟨(R u1 Z180 1),Z3635,Z7353,(R u1 Z180 1)⟩,⟨(R u4 Z976 4),Z4648,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1817 u103 103),Z5580,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2732 53),(R Z6828 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3878,Z7471,(R u65 Z422 65)⟩,⟨Z1155,(R Z5004 u103 103),Z1155,Z1155⟩,⟨(R u40 Z2053 40),Z5834,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z2907,Z6957,Z2907,Z2907⟩⟩,⟨⟨(R Z622 u14 14),Z4248,Z7634,(R Z622 u14 14)⟩,⟨Z1346,Z5290,Z1346,Z1346⟩,⟨(R u124 (R u106 Z2282 106) 124),Z6294,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7097,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3465,(R Z7237 u64 64),(R u65 Z29 65)⟩,⟨Z754,Z4500,(R (R Z7793 u64 64) u110 110),Z754⟩,⟨(R u32 Z1607 32),(R Z5479 u91 91),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2607 u122 122),(R Z6686 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3719,Z7400,(R (R Z254 u14 14) u22 22)⟩,⟨(R u68 Z1013 68),Z4715,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1864 68),Z5681,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),(R Z6874 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4062 u91 91),Z7501,(R u106 Z476 106)⟩,⟨(R u32 Z1187 32),Z5046,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u106 Z2164 106),Z5970,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2935 121),(R Z6997 u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z644,Z4296,Z7657,Z644⟩,⟨(R u124 Z1436 124),Z5328,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2344 u110 110),Z6358,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R Z3233 u64 64),(R Z7127 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3547,(R Z7264 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u65 Z843 65),(R Z4532 u103 103),Z7830,(R u65 Z843 65)⟩,⟨(R u1 Z1663 1),(R Z5521 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2666,Z6736,Z2666,Z2666⟩⟩,⟨⟨Z321,Z3776,Z7426,Z321⟩,⟨(R u117 Z1067 117),Z4944,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u40 Z1935 40),(R Z5723 u103 103),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u117 Z2787 117),Z6901,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z541,Z4105,(R Z7577 u64 64),Z541⟩,⟨(R u57 Z1248 57),(R (R Z5211 u91 91) u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,Z6062,Z2210,Z2210⟩,⟨(R u57 Z3011 57),(R (R Z7033 u64 64) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4340 u91 91),Z7694,(R (R u78 Z703 78) u110 110)⟩,⟨Z1497,Z5362,Z1497,Z1497⟩,⟨(R u48 Z2409 48),Z6442,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨(R u124 Z3291 124),(R Z7168 u110 110),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3589,Z7293,(R u68 Z161 68)⟩,⟨(R u86 Z908 86),Z4616,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u106 Z1749 106),Z5553,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u124 Z2703 124),Z6782,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u40 (R u4 Z353 4) 40),Z3829,Z7445,(R u40 (R u4 Z353 4) 40)⟩,⟨(R u86 Z1122 86),Z4967,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u40 Z1986 40),Z5794,(R u40 Z1986 40),(R u40 Z1986 40)⟩,⟨(R u117 Z2843 117),Z6923,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4208,Z7603,(R u68 Z577 68)⟩,⟨Z1311,Z5249,Z1311,Z1311⟩,⟨Z2233,Z6164,Z2233,Z2233⟩,⟨(R u124 Z3088 124),Z7071,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z719,(R Z4380 u103 103),Z7730,Z719⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5406,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2446,Z6524,Z2446,Z2446⟩,⟨Z3355,Z7192,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3420,(R Z7223 u110 110),(R u1 Z15 1)⟩,⟨Z742,(R Z4472 u103 103),Z7766,Z742⟩,⟨Z1572,(R Z5452 u91 91),Z1572,Z1572⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6618,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u65 Z206 65),Z3644,Z7368,(R u65 Z206 65)⟩,⟨(R u4 Z984 4),Z4686,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),(R Z5654 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),(R Z6838 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3882,Z7480,(R u65 Z430 65)⟩,⟨Z1161,(R Z5011 u103 103),Z1161,Z1161⟩,⟨(R u57 Z2099 57),Z5856,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2911 u104 104),(R Z6970 u64 64),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u78 Z628 78),(R Z4256 u91 91),Z7640,(R u78 Z628 78)⟩,⟨Z1362,Z5303,Z1362,Z1362⟩,⟨Z2302,Z6310,Z2302,Z2302⟩,⟨Z3175,Z7108,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3491,Z7245,(R u65 Z33 65)⟩,⟨Z758,Z4508,(R Z7802 u64 64),Z758⟩,⟨(R u32 Z1612 32),(R Z5484 u91 91),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2613,(R Z6694 u110 110),Z2613,Z2613⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3729,Z7404,(R u86 (R u78 Z268 78) 86)⟩,⟨(R u53 Z1036 53),Z4732,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u53 Z1881 53),Z5693,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2755 53),(R Z6879 u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u106 (R u78 Z485 78) 106),Z4074,Z7520,(R u106 (R u78 Z485 78) 106)⟩,⟨(R Z1205 u22 22),Z5053,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6010,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u121 Z2939 121),(R Z7005 u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4300,(R Z7666 u64 64),(R u78 Z681 78)⟩,⟨Z1464,Z5334,Z1464,Z1464⟩,⟨(R u48 Z2350 48),(R Z6386 u110 110),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3242,Z7135,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3564,Z7275,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u65 Z854 65),(R Z4540 u103 103),(R Z7844 u110 110),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5527,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,Z6749,Z2672,Z2672⟩⟩,⟨⟨(R Z332 u103 103),Z3787,Z7431,(R Z332 u103 103)⟩,⟨(R u86 Z1105 86),Z4950,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1949,(R Z5730 u103 103),Z1949,Z1949⟩,⟨(R u53 Z2808 53),Z6905,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z546,Z4114,(R Z7584 u110 110),Z546⟩,⟨(R u121 Z1270 121),(R Z5220 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2216,(R Z6086 u110 110),Z2216,Z2216⟩,⟨(R u57 Z3015 57),Z7038,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z707,(R Z4354 u91 91),(R Z7701 u110 110),Z707⟩,⟨(R u32 Z1501 32),(R Z5371 u103 103),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2413,Z6454,Z2413,Z2413⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7172 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3595,Z7297,(R u68 Z165 68)⟩,⟨Z938,Z4628,Z938,Z938⟩,⟨Z1765,Z5558,Z1765,Z1765⟩,⟨(R u124 Z2710 124),Z6791,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u68 Z371 68),Z3837,Z7451,(R u68 Z371 68)⟩,⟨(R u86 Z1126 86),Z4973,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u48 (R u40 Z2032 40) 48),Z5806,(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u40 Z2869 40),Z6934,(R u40 Z2869 40),(R u40 Z2869 40)⟩⟩,⟨⟨(R u68 Z586 68),Z4220,(R Z7614 u110 110),(R u68 Z586 68)⟩,⟨Z1317,Z5256,Z1317,Z1317⟩,⟨Z2237,Z6190,Z2237,Z2237⟩,⟨(R u124 Z3098 124),Z7075,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z723,Z4392,Z7734,Z723⟩,⟨(R u32 Z1556 32),Z5413,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R (R Z2451 u103 103) u112 112),(R Z6532 u64 64),(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3373,Z7197,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3427,Z7227,(R u65 Z21 65)⟩,⟨Z746,Z4480,(R Z7775 u64 64),Z746⟩,⟨Z1595,(R (R Z5458 u91 91) u103 103),Z1595,Z1595⟩,⟨Z2571,Z6634,Z2571,Z2571⟩⟩,⟨⟨(R u65 Z213 65),Z3682,(R Z7382 u64 64),(R u65 Z213 65)⟩,⟨(R u4 Z990 4),Z4696,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u40 (R u4 Z1836 4) 40),(R Z5659 u103 103),(R u40 (R u4 Z1836 4) 40),(R u40 (R u4 Z1836 4) 40)⟩,⟨(R u117 Z2742 117),(R Z6847 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z461 u14 14),Z3886,(R Z7484 u110 110),(R Z461 u14 14)⟩,⟨Z1172,Z5028,Z1172,Z1172⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5864,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z2918 57),Z6979,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4270 u103 103),Z7644,(R u78 Z633 78)⟩,⟨Z1394,(R Z5313 u91 91),Z1394,Z1394⟩,⟨Z2319,Z6322,Z2319,Z2319⟩,⟨(R Z3182 u64 64),Z7115,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3501,Z7249,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u48 (R u32 Z777 32) 48),Z4512,(R Z7816 u64 64),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u32 Z1620 32),(R Z5497 u91 91),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2639,(R Z6708 u64 64),Z2639,Z2639⟩⟩,⟨⟨Z296,Z3738,Z7413,Z296⟩,⟨(R u53 Z1043 53),Z4931,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1903 117),Z5698,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2761 53),(R Z6883 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z505,(R Z4080 u103 103),(R Z7535 u110 110),Z505⟩,⟨Z1215,(R Z5197 u103 103),Z1215,Z1215⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),Z6024,(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R u121 Z2943 121),(R Z7012 u110 110),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4312,(R Z7681 u64 64),(R u78 Z689 78)⟩,⟨Z1473,Z5339,Z1473,Z1473⟩,⟨Z2401,Z6406,Z2401,Z2401⟩,⟨Z3246,Z7143,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3574,Z7285,(R u4 Z152 4)⟩,⟨(R Z887 u22 22),Z4590,(R (R Z7850 u64 64) u110 110),(R Z887 u22 22)⟩,⟨Z1712,(R Z5533 u103 103),Z1712,Z1712⟩,⟨(R Z2691 u60 60),Z6756,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R u4 Z339 4),Z3797,Z7435,(R u4 Z339 4)⟩,⟨(R u86 Z1113 86),(R (R Z4955 u91 91) u103 103),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5742 u103 103),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u53 Z2818 53),Z6909,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4119,Z7588,(R u4 Z555 4)⟩,⟨(R Z1282 u91 91),Z5226,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2222,(R Z6100 u64 64),Z2222,Z2222⟩,⟨(R u121 Z3036 121),Z7048,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z711,(R Z4364 u91 91),Z7710,Z711⟩,⟨(R (R Z1525 u14 14) u22 22),Z5388,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2417,Z6486,Z2417,Z2417⟩,⟨Z3331,Z7180,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3614,(R Z7306 u64 64),(R u68 Z169 68)⟩,⟨Z956,Z4634,Z956,Z956⟩,⟨Z1788,Z5564,Z1788,Z1788⟩,⟨(R u53 Z2723 53),(R Z6802 u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z387,Z3861,Z7456,Z387⟩,⟨Z1130,Z4978,Z1130,Z1130⟩,⟨(R u48 (R u40 Z2038 40) 48),Z5816,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z2890,Z6938,Z2890,Z2890⟩⟩,⟨⟨(R u68 Z592 68),Z4232,(R Z7626 u64 64),(R u68 Z592 68)⟩,⟨Z1325,(R Z5264 u103 103),Z1325,Z1325⟩,⟨Z2241,(R Z6218 u110 110),Z2241,Z2241⟩,⟨(R u124 (R Z3102 u122 122) 124),Z7080,(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨Z729,Z4404,Z7739,Z729⟩,⟨(R u32 Z1560 32),(R Z5422 u91 91),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u48 Z2458 48),(R Z6556 u110 110),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3380,(R Z7201 u64 64),Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3388,(R Z7211 u110 110),(R u1 Z6 1)⟩,⟨Z735,Z4414,(R Z7750 u110 110),Z735⟩,⟨Z1565,(R Z5429 u91 91),Z1565,Z1565⟩,⟨(R u48 Z2467 48),Z6594,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R u68 Z174 68),Z3620,Z7335,(R u68 Z174 68)⟩,⟨(R Z969 u91 91),Z4644,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1814 u103 103),Z5576,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2728 53),Z6821,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3875,(R Z7464 u110 110),(R u65 Z415 65)⟩,⟨Z1146,Z5000,Z1146,Z1146⟩,⟨(R u48 (R u40 Z2045 40) 48),Z5830,(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨Z2900,Z6944,Z2900,Z2900⟩⟩,⟨⟨Z619,Z4239,(R Z7631 u64 64),Z619⟩,⟨(R Z1338 u122 122),Z5283,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u124 (R u106 Z2271 106) 124),Z6262,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7086,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3446,(R Z7234 u110 110),(R u65 Z26 65)⟩,⟨Z751,Z4494,Z7788,Z751⟩,⟨(R Z1603 u96 96),(R Z5475 u91 91),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2585,(R Z6652 u64 64),Z2585,Z2585⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3691,(R Z7397 u64 64),(R (R Z249 u14 14) u22 22)⟩,⟨(R u68 Z1008 68),Z4708,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1854 68),Z5676,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2748 117),Z6860,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u106 Z470 106),Z3958,Z7492,(R u106 Z470 106)⟩,⟨Z1180,Z5035,Z1180,Z1180⟩,⟨(R u121 Z2125 121),Z5958,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),Z6990,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z639,Z4292,Z7652,Z639⟩,⟨(R u32 Z1406 32),(R Z5323 u91 91),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2336,(R Z6346 u64 64),Z2336,Z2336⟩,⟨(R (R Z3209 u110 110) u122 122),Z7123,(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3540,(R Z7261 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨Z811,(R Z4523 u103 103),(R Z7826 u64 64),Z811⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5504 u91 91),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2662,(R Z6730 u64 64),Z2662,Z2662⟩⟩,⟨⟨Z306,Z3759,Z7423,Z306⟩,⟨(R u117 Z1062 117),Z4938,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1919 u103 103),Z5707,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2784 117),(R Z6897 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z526,Z4098,Z7568,Z526⟩,⟨Z1235,Z5207,Z1235,Z1235⟩,⟨Z2199,Z6042,Z2199,Z2199⟩,⟨(R u57 Z2955 57),Z7028,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R (R Z4328 u91 91) u103 103),(R Z7687 u64 64),(R (R u78 Z700 78) u110 110)⟩,⟨Z1487,Z5358,Z1487,Z1487⟩,⟨(R u48 Z2406 48),Z6422,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3260,(R Z7157 u64 64),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3581,Z7290,(R u4 Z158 4)⟩,⟨Z899,Z4606,Z899,Z899⟩,⟨(R u106 Z1740 106),(R Z5540 u103 103),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2698,Z6779,Z2698,Z2698⟩⟩,⟨⟨(R u40 (R u4 Z347 4) 40),Z3826,Z7442,(R u40 (R u4 Z347 4) 40)⟩,⟨(R u86 Z1119 86),(R Z4962 u91 91),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u40 Z1981 40),(R Z5752 u103 103),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u117 Z2833 117),(R Z6916 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z564 4),Z4198,(R Z7596 u64 64),(R u4 Z564 4)⟩,⟨Z1305,Z5233,Z1305,Z1305⟩,⟨Z2228,Z6138,Z2228,Z2228⟩,⟨(R u124 Z3085 124),Z7068,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z716,Z4374,(R Z7727 u110 110),Z716⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5395,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2439,Z6502,Z2439,Z2439⟩,⟨Z3351,Z7189,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3415,Z7218,(R u1 Z12 1)⟩,⟨Z739,(R Z4469 u103 103),(R Z7762 u64 64),Z739⟩,⟨Z1569,(R Z5446 u91 91),Z1569,Z1569⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6602,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),Z3637,(R Z7358 u110 110),(R u1 Z186 1)⟩,⟨(R u4 Z978 4),Z4673,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1818,Z5582,Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z6831,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3879,Z7472,(R u65 Z424 65)⟩,⟨Z1157,(R Z5006 u103 103),Z1157,Z1157⟩,⟨Z2083,Z5837,Z2083,Z2083⟩,⟨(R Z2908 u104 104),(R Z6958 u64 64),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R Z623 u14 14),Z4250,Z7635,(R Z623 u14 14)⟩,⟨Z1347,Z5291,Z1347,Z1347⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6298,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7098,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3467,Z7238,(R u65 Z30 65)⟩,⟨Z755,Z4505,(R Z7795 u64 64),Z755⟩,⟨(R u32 Z1608 32),(R Z5480 u91 91),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2608 u122 122),(R Z6688 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3721,Z7401,(R u86 (R u78 Z262 78) 86)⟩,⟨(R u68 Z1015 68),Z4716,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1871,Z5683,Z1871,Z1871⟩,⟨(R u117 Z2752 117),Z6876,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4064 u91 91),Z7510,(R u78 Z478 78)⟩,⟨(R u32 Z1191 32),Z5047,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u106 Z2166 106),Z5994,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2936 121),Z6998,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z651,Z4297,(R Z7659 u64 64),Z651⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5329 u103 103),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2345 u110 110),Z6362,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3234 u64 64),Z7128,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3548,(R Z7268 u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u65 Z845 65),(R Z4533 u103 103),(R Z7831 u64 64),(R u65 Z845 65)⟩,⟨(R u1 Z1674 1),Z5523,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2667,Z6738,Z2667,Z2667⟩⟩,⟨⟨Z328,Z3778,Z7427,Z328⟩,⟨(R u117 Z1069 117),Z4946,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u40 Z1937 40),(R Z5724 u103 103),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6902,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R Z543 u91 91),Z4106,Z7578,(R Z543 u91 91)⟩,⟨(R u57 Z1250 57),(R Z5214 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2212,Z6066,Z2212,Z2212⟩,⟨(R u57 Z3012 57),Z7034,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4346 u91 91),Z7695,(R (R u78 Z704 78) u110 110)⟩,⟨Z1498,(R Z5365 u103 103),Z1498,Z1498⟩,⟨(R u48 Z2410 48),(R Z6446 u64 64),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3292,(R (R Z7169 u64 64) u110 110),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3591,Z7294,(R u68 Z162 68)⟩,⟨Z914,Z4618,Z914,Z914⟩,⟨Z1750,Z5554,Z1750,Z1750⟩,⟨Z2704,Z6785,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z361 68),Z3830,Z7448,(R u68 Z361 68)⟩,⟨(R u86 Z1123 86),(R Z4968 u103 103),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1995,Z5795,Z1995,Z1995⟩,⟨(R u117 Z2845 117),(R Z6931 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4210 u103 103),(R Z7604 u64 64),(R u68 Z580 68)⟩,⟨Z1313,Z5250,Z1313,Z1313⟩,⟨Z2234,Z6174,Z2234,Z2234⟩,⟨(R u124 Z3095 124),Z7072,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z720,Z4386,(R Z7731 u64 64),Z720⟩,⟨Z1553,Z5407,Z1553,Z1553⟩,⟨(R (R Z2448 u103 103) u112 112),Z6526,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3357,Z7193,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3422,Z7224,(R u1 Z17 1)⟩,⟨Z743,Z4477,(R Z7767 u64 64),Z743⟩,⟨Z1573,(R Z5453 u91 91),Z1573,Z1573⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6622,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),Z3647,(R Z7369 u64 64),(R u65 Z207 65)⟩,⟨(R u4 Z986 4),Z4688,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),(R Z5655 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),Z6839,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3883,Z7481,(R u65 Z431 65)⟩,⟨Z1163,Z5021,Z1163,Z1163⟩,⟨(R u57 Z2100 57),Z5858,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2914 57),Z6971,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4258,Z7641,(R u78 Z629 78)⟩,⟨Z1363,Z5305,Z1363,Z1363⟩,⟨Z2308,Z6314,Z2308,Z2308⟩,⟨(R Z3179 u64 64),Z7110,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3493,Z7246,(R u65 Z34 65)⟩,⟨(R u32 Z764 32),Z4509,(R Z7812 u110 110),(R u32 Z764 32)⟩,⟨(R u32 Z1614 32),(R Z5486 u91 91),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2623,(R (R Z6697 u64 64) u110 110),Z2623,Z2623⟩⟩,⟨⟨(R u86 Z270 86),Z3733,(R Z7407 u110 110),(R u86 Z270 86)⟩,⟨(R u53 Z1038 53),(R Z4922 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1885 53),Z5694,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2756 53),(R (R Z6880 u64 64) u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z493,Z4076,Z7523,Z493⟩,⟨(R u86 Z1209 86),Z5056,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R Z6014 u110 110),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u121 Z2940 121),Z7006,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4306,Z7671,(R u78 Z683 78)⟩,⟨Z1469,Z5335,Z1469,Z1469⟩,⟨(R u48 Z2351 48),Z6394,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3243,(R Z7136 u64 64),Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3566,Z7276,(R u68 (R u65 Z117 65) 68)⟩,⟨Z859,(R Z4546 u103 103),(R (R Z7845 u64 64) u110 110),Z859⟩,⟨(R u65 Z1700 65),Z5528,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2678,Z6750,Z2678,Z2678⟩⟩,⟨⟨(R Z333 u103 103),Z3789,Z7432,(R Z333 u103 103)⟩,⟨(R u86 Z1107 86),Z4951,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1957,(R Z5731 u103 103),Z1957,Z1957⟩,⟨(R u53 Z2809 53),Z6906,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4116,Z7585,(R u4 Z548 4)⟩,⟨(R u121 Z1271 121),(R Z5221 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z6090,Z2217,Z2217⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7041,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z708,(R Z4355 u91 91),Z7703,Z708⟩,⟨(R u32 Z1504 32),(R Z5372 u103 103),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2414,Z6462,Z2414,Z2414⟩,⟨Z3319,Z7173,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3596,Z7298,(R u68 Z166 68)⟩,⟨Z940,Z4629,Z940,Z940⟩,⟨Z1770,Z5560,Z1770,Z1770⟩,⟨Z2715,(R Z6792 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z372 68),Z3840,(R Z7452 u64 64),(R u68 Z372 68)⟩,⟨(R u86 Z1127 86),Z4974,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u40 Z2033 40),Z5809,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u40 Z2875 40),Z6935,(R u40 Z2875 40),(R u40 Z2875 40)⟩⟩,⟨⟨(R u68 Z587 68),Z4222,Z7616,(R u68 Z587 68)⟩,⟨Z1319,Z5257,Z1319,Z1319⟩,⟨Z2238,Z6194,Z2238,Z2238⟩,⟨(R u124 (R Z3099 u122 122) 124),Z7077,(R u124 (R Z3099 u122 122) 124),(R u124 (R Z3099 u122 122) 124)⟩⟩,⟨⟨Z724,Z4398,Z7736,Z724⟩,⟨(R u32 Z1557 32),Z5417,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2452 u103 103) u112 112),Z6534,(R (R Z2452 u103 103) u112 112),(R (R Z2452 u103 103) u112 112)⟩,⟨Z3375,(R Z7198 u110 110),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3428,Z7228,(R u65 Z22 65)⟩,⟨Z747,Z4482,Z7777,Z747⟩,⟨Z1599,(R (R Z5460 u91 91) u103 103),Z1599,Z1599⟩,⟨Z2576,(R Z6638 u110 110),Z2576,Z2576⟩⟩,⟨⟨(R u65 Z214 65),Z3684,Z7390,(R u65 Z214 65)⟩,⟨(R u68 Z999 68),Z4701,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u40 (R u4 Z1837 4) 40),(R Z5661 u103 103),(R u40 (R u4 Z1837 4) 40),(R u40 (R u4 Z1837 4) 40)⟩,⟨(R u117 Z2743 117),(R Z6852 u110 110),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z3914 u91 91),(R (R Z7485 u64 64) u110 110),(R (R Z462 u14 14) u42 42)⟩,⟨Z1176,Z5030,Z1176,Z1176⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5868,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z2920 57),Z6980,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4272 u103 103),(R Z7648 u110 110),(R u78 Z634 78)⟩,⟨(R u32 Z1395 32),(R Z5315 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2320,Z6330,Z2320,Z2320⟩,⟨Z3183,Z7116,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3503,(R Z7253 u110 110),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u48 (R u32 Z778 32) 48),(R Z4518 u103 103),(R Z7817 u64 64),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u32 Z1623 32),(R Z5498 u91 91),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2649,(R Z6710 u64 64),Z2649,Z2649⟩⟩,⟨⟨Z301,Z3739,Z7415,Z301⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4933,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u117 Z1905 117),Z5700,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2780 117),Z6884,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z512,Z4086,(R Z7538 u64 64),Z512⟩,⟨Z1218,Z5200,Z1218,Z1218⟩,⟨Z2189,(R Z6026 u64 64),Z2189,Z2189⟩,⟨(R u121 Z2944 121),(R Z7015 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4314 u91 91),(R Z7682 u110 110),(R u78 Z690 78)⟩,⟨Z1474,(R Z5352 u103 103),Z1474,Z1474⟩,⟨(R u48 Z2402 48),Z6410,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3247,(R Z7144 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3575,(R Z7286 u64 64),(R u4 Z153 4)⟩,⟨Z888,Z4592,(R (R Z7851 u64 64) u110 110),Z888⟩,⟨(R Z1734 u42 42),(R Z5534 u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2692 u60 60),(R Z6760 u110 110),(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u4 Z340 4),Z3799,Z7436,(R u4 Z340 4)⟩,⟨(R u86 Z1114 86),(R Z4957 u91 91),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z1973 u104 104),(R Z5743 u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2819 53),Z6912,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4120,Z7589,(R u4 Z557 4)⟩,⟨Z1288,Z5227,Z1288,Z1288⟩,⟨Z2223,Z6110,Z2223,Z2223⟩,⟨(R u121 Z3037 121),(R Z7049 u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z712,(R Z4365 u91 91),(R Z7714 u110 110),Z712⟩,⟨(R u86 Z1531 86),Z5389,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2418,(R Z6490 u64 64),Z2418,Z2418⟩,⟨Z3333,Z7185,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3615,Z7318,(R u68 Z170 68)⟩,⟨(R Z964 u91 91),Z4636,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1794,Z5565,Z1794,Z1794⟩,⟨(R u53 Z2724 53),Z6804,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3866,(R Z7457 u110 110),(R u1 Z389 1)⟩,⟨Z1134,(R Z4991 u103 103),Z1134,Z1134⟩,⟨(R u48 (R u40 Z2039 40) 48),Z5824,(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2892,Z6939,Z2892,Z2892⟩⟩,⟨⟨Z599,Z4234,(R Z7627 u110 110),Z599⟩,⟨Z1326,(R Z5266 u103 103),Z1326,Z1326⟩,⟨Z2242,Z6226,Z2242,Z2242⟩,⟨(R u124 (R Z3104 u122 122) 124),(R Z7081 u64 64),(R u124 (R Z3104 u122 122) 124),(R u124 (R Z3104 u122 122) 124)⟩⟩,⟨⟨Z730,Z4405,(R Z7740 u64 64),Z730⟩,⟨(R u32 Z1561 32),(R Z5423 u91 91),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u48 (R u40 Z2459 40) 48),Z6562,(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,⟨Z3382,Z7203,Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3390,Z7213,(R u1 Z8 1)⟩,⟨Z736,Z4416,(R Z7753 u64 64),Z736⟩,⟨Z1566,(R Z5430 u91 91),Z1566,Z1566⟩,⟨(R u48 (R u40 Z2469 40) 48),Z6596,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩⟩,⟨⟨Z175,Z3632,(R Z7342 u64 64),Z175⟩,⟨Z970,Z4646,Z970,Z970⟩,⟨Z1815,Z5577,Z1815,Z1815⟩,⟨(R u53 Z2729 53),(R Z6825 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3876,Z7466,(R u65 Z418 65)⟩,⟨Z1151,Z5001,Z1151,Z1151⟩,⟨(R u48 (R u40 Z2047 40) 48),Z5831,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z2903,(R Z6945 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R Z620 u14 14),Z4240,(R Z7632 u64 64),(R Z620 u14 14)⟩,⟨(R Z1339 u122 122),Z5284,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u124 Z2276 124),(R Z6278 u110 110),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7091 u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3460,Z7235,(R u65 Z27 65)⟩,⟨Z752,Z4496,(R Z7790 u64 64),Z752⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5476 u91 91),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2598,(R Z6674 u110 110),Z2598,Z2598⟩⟩,⟨⟨(R Z250 u14 14),Z3696,Z7398,(R Z250 u14 14)⟩,⟨(R u68 Z1010 68),Z4713,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1859 68),Z5678,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2749 117),(R Z6862 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4056,Z7494,(R u78 Z472 78)⟩,⟨Z1181,Z5043,Z1181,Z1181⟩,⟨(R u121 Z2126 121),Z5962,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),(R Z6991 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z640,Z4293,Z7653,Z640⟩,⟨(R Z1418 u60 60),(R Z5325 u91 91),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2339,(R Z6348 u64 64),Z2339,Z2339⟩,⟨Z3211,(R Z7124 u110 110),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z88,Z3543,Z7262,Z88⟩,⟨(R u1 Z814 1),(R Z4524 u103 103),(R Z7827 u110 110),(R u1 Z814 1)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5505 u91 91),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2663,Z6733,Z2663,Z2663⟩⟩,⟨⟨Z307,Z3762,Z7424,Z307⟩,⟨(R u117 Z1064 117),Z4940,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1924,(R Z5717 u103 103),Z1924,Z1924⟩,⟨(R u117 Z2785 117),Z6899,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z532,Z4099,Z7575,Z532⟩,⟨(R u57 Z1239 57),(R Z5208 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,Z6050,Z2204,Z2204⟩,⟨Z2999,(R Z7030 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4334 u91 91),Z7688,(R (R u78 Z701 78) u110 110)⟩,⟨Z1495,Z5359,Z1495,Z1495⟩,⟨(R u48 Z2407 48),Z6430,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3261,Z7165,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3585,(R Z7291 u64 64),(R u68 Z159 68)⟩,⟨(R u86 Z901 86),Z4608,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u106 Z1743 106),(R Z5541 u103 103),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u124 Z2700 124),Z6780,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u4 Z351 4),Z3827,(R Z7443 u64 64),(R u4 Z351 4)⟩,⟨(R u86 Z1120 86),(R Z4964 u91 91),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u40 Z1982 40),Z5790,(R u40 Z1982 40),(R u40 Z1982 40)⟩,⟨(R u117 Z2834 117),Z6917,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4200,Z7597,(R u4 Z566 4)⟩,⟨Z1309,Z5234,Z1309,Z1309⟩,⟨Z2230,(R Z6154 u110 110),Z2230,Z2230⟩,⟨(R u124 Z3086 124),Z7069,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z717,Z4376,(R Z7728 u110 110),Z717⟩,⟨(R u86 Z1544 86),Z5396,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2440,Z6506,Z2440,Z2440⟩,⟨Z3352,Z7190,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3417,Z7219,(R u1 Z13 1)⟩,⟨Z740,(R Z4470 u103 103),(R Z7763 u110 110),Z740⟩,⟨Z1570,(R Z5448 u91 91),Z1570,Z1570⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6610,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u1 Z192 1),Z3639,(R Z7361 u64 64),(R u1 Z192 1)⟩,⟨(R u4 Z980 4),Z4674,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),Z5583,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),(R Z6835 u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3880,(R Z7473 u64 64),(R u65 Z427 65)⟩,⟨Z1158,(R Z5008 u103 103),Z1158,Z1158⟩,⟨(R u57 Z2095 57),Z5853,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2909 u104 104),Z6961,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u78 Z626 78),Z4252,Z7638,(R u78 Z626 78)⟩,⟨Z1349,Z5301,Z1349,Z1349⟩,⟨Z2295,Z6302,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7105,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3488,Z7239,(R u65 Z31 65)⟩,⟨Z756,Z4506,(R Z7796 u64 64),Z756⟩,⟨(R u32 Z1609 32),(R Z5482 u91 91),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2610 u122 122),(R Z6690 u110 110),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u78 Z263 78),Z3722,Z7402,(R u78 Z263 78)⟩,⟨(R u68 Z1016 68),Z4720,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1874 53),Z5685,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2753,(R Z6877 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),Z4066,(R Z7511 u64 64),(R u106 (R u78 Z479 78) 106)⟩,⟨(R u32 Z1200 32),Z5049,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u106 Z2171 106),Z5998,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2937 121),Z6999,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4298,(R Z7663 u110 110),(R u78 Z679 78)⟩,⟨Z1447,Z5331,Z1447,Z1447⟩,⟨(R Z2346 u110 110),Z6370,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3235 u64 64),(R Z7133 u110 110),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3550,Z7270,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u65 Z849 65),(R Z4536 u103 103),(R Z7832 u64 64),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),Z5524,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2669,(R Z6744 u110 110),Z2669,Z2669⟩⟩,⟨⟨(R Z329 u103 103),Z3780,Z7429,(R Z329 u103 103)⟩,⟨(R u86 Z1103 86),Z4947,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u40 Z1939 40),(R Z5726 u103 103),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6903,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R Z544 u91 91),Z4107,Z7579,(R Z544 u91 91)⟩,⟨(R u57 Z1251 57),(R Z5216 u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2214,Z6070,Z2214,Z2214⟩,⟨(R u57 Z3013 57),(R Z7035 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z705,(R Z4350 u91 91),(R Z7696 u64 64),Z705⟩,⟨Z1499,(R Z5367 u103 103),Z1499,Z1499⟩,⟨(R u48 Z2411 48),(R Z6448 u64 64),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨(R u124 Z3295 124),Z7170,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3593,Z7295,(R u68 Z163 68)⟩,⟨Z917,Z4620,Z917,Z917⟩,⟨(R u106 Z1755 106),Z5555,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u124 Z2707 124),Z6788,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z365 68),Z3833,(R Z7449 u110 110),(R u68 Z365 68)⟩,⟨(R u86 Z1124 86),Z4970,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2003,Z5803,Z2003,Z2003⟩,⟨(R u117 Z2847 117),Z6932,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4212 u103 103),Z7605,(R u68 Z581 68)⟩,⟨Z1315,Z5252,Z1315,Z1315⟩,⟨Z2235,Z6178,Z2235,Z2235⟩,⟨(R u124 Z3096 124),Z7073,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z721,Z4388,(R Z7732 u64 64),Z721⟩,⟨(R u32 Z1554 32),Z5410,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2449 u103 103) u112 112),Z6528,(R (R Z2449 u103 103) u112 112),(R (R Z2449 u103 103) u112 112)⟩,⟨Z3359,Z7194,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3424,Z7225,(R u1 Z18 1)⟩,⟨Z744,Z4478,(R Z7768 u64 64),Z744⟩,⟨Z1593,(R (R Z5455 u91 91) u103 103),Z1593,Z1593⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6626 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),Z3651,(R Z7373 u110 110),(R u65 Z208 65)⟩,⟨(R u4 Z987 4),Z4690,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u40 (R u4 Z1831 4) 40),(R Z5657 u103 103),(R u40 (R u4 Z1831 4) 40),(R u40 (R u4 Z1831 4) 40)⟩,⟨(R u117 Z2740 117),(R Z6844 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z436,Z3884,(R Z7482 u64 64),Z436⟩,⟨Z1164,Z5025,Z1164,Z1164⟩,⟨(R u57 Z2102 57),Z5859,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2916 57),Z6972,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4266,(R Z7642 u64 64),(R u78 Z631 78)⟩,⟨Z1364,Z5308,Z1364,Z1364⟩,⟨Z2316,Z6316,Z2316,Z2316⟩,⟨(R Z3180 u64 64),Z7111,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3495,(R Z7247 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u32 Z766 32),Z4510,(R Z7813 u110 110),(R u32 Z766 32)⟩,⟨(R u32 Z1617 32),(R Z5487 u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2634,(R (R Z6698 u64 64) u110 110),Z2634,Z2634⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3735,Z7409,(R u86 (R u78 Z274 78) 86)⟩,⟨(R u53 Z1039 53),Z4923,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1888 53),Z5696,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2758 53),Z6881,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z499,(R Z4077 u103 103),(R Z7527 u110 110),Z499⟩,⟨(R u86 Z1211 86),Z5194,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6018,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u121 Z2941 121),Z7007,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4308,(R Z7672 u64 64),(R u78 Z684 78)⟩,⟨Z1470,Z5336,Z1470,Z1470⟩,⟨Z2356,(R Z6398 u64 64),Z2356,Z2356⟩,⟨Z3244,Z7140,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3570,(R Z7277 u64 64),(R u68 (R u65 Z118 65) 68)⟩,⟨Z864,(R Z4548 u103 103),(R Z7847 u64 64),Z864⟩,⟨(R u65 Z1703 65),Z5530,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2679,Z6752,Z2679,Z2679⟩⟩,⟨⟨Z334,Z3791,(R Z7433 u64 64),Z334⟩,⟨(R u86 Z1108 86),(R Z4952 u91 91),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1969,(R Z5739 u103 103),Z1969,Z1969⟩,⟨(R u53 Z2810 53),Z6907,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z551 4),Z4117,Z7586,(R u4 Z551 4)⟩,⟨(R u121 Z1279 121),Z5223,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2220,Z6094,Z2220,Z2220⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7042,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z709,(R Z4356 u91 91),(R Z7704 u64 64),Z709⟩,⟨Z1507,Z5382,Z1507,Z1507⟩,⟨Z2415,Z6466,Z2415,Z2415⟩,⟨Z3323,Z7176,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3601,Z7299,(R u68 Z167 68)⟩,⟨Z941,Z4630,Z941,Z941⟩,⟨Z1782,Z5561,Z1782,Z1782⟩,⟨(R u53 Z2721 53),Z6795,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3841,Z7453,(R u68 Z377 68)⟩,⟨(R u86 Z1128 86),Z4975,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u48 (R u40 Z2035 40) 48),Z5812,(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R u40 Z2878 40),Z6936,(R u40 Z2878 40),(R u40 Z2878 40)⟩⟩,⟨⟨(R u68 Z589 68),Z4224,(R Z7617 u64 64),(R u68 Z589 68)⟩,⟨Z1320,(R Z5259 u103 103),Z1320,Z1320⟩,⟨Z2239,Z6202,Z2239,Z2239⟩,⟨(R u124 (R Z3100 u122 122) 124),(R Z7078 u110 110),(R u124 (R Z3100 u122 122) 124),(R u124 (R Z3100 u122 122) 124)⟩⟩,⟨⟨Z725,Z4400,(R Z7737 u110 110),Z725⟩,⟨(R u32 Z1558 32),(R Z5419 u91 91),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u48 Z2455 48),Z6538,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3376,Z7199,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3441,Z7229,(R u65 Z23 65)⟩,⟨Z748,Z4484,(R Z7778 u110 110),Z748⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5462 u91 91) u103 103),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2581,Z6642,Z2581,Z2581⟩⟩,⟨⟨(R u65 Z218 65),Z3686,(R Z7391 u64 64),(R u65 Z218 65)⟩,⟨(R u68 Z1002 68),Z4702,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1838 4),(R Z5662 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2744 117),Z6854,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3926,(R Z7487 u64 64),(R Z464 u42 42)⟩,⟨Z1177,Z5031,Z1177,Z1177⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5871,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z2921 57),(R Z6981 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4278,Z7649,(R u78 Z635 78)⟩,⟨Z1396,(R Z5319 u91 91),Z1396,Z1396⟩,⟨Z2321,(R Z6334 u110 110),Z2321,Z2321⟩,⟨(R (R Z3205 u110 110) u122 122),(R Z7117 u64 64),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3505,Z7254,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u78 Z785 78),(R Z4520 u103 103),(R Z7823 u110 110),(R u78 Z785 78)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5499 u91 91),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2659,Z6713,Z2659,Z2659⟩⟩,⟨⟨Z302,Z3741,(R Z7419 u110 110),Z302⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4935,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1907 117),Z5701,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2781 117),Z6886,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z514,Z4090,(R Z7562 u110 110),Z514⟩,⟨(R u86 Z1221 86),Z5202,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2193,(R Z6028 u64 64),Z2193,Z2193⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7018 u110 110),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4316 u91 91),(R (R Z7684 u64 64) u110 110),(R u78 Z692 78)⟩,⟨Z1476,Z5354,Z1476,Z1476⟩,⟨(R u48 Z2403 48),Z6414,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3257,Z7150,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3577,(R Z7287 u110 110),(R u4 Z154 4)⟩,⟨(R u86 Z891 86),Z4598,(R Z7852 u64 64),(R u86 Z891 86)⟩,⟨Z1735,(R Z5536 u103 103),Z1735,Z1735⟩,⟨Z2693,Z6762,Z2693,Z2693⟩⟩,⟨⟨(R u40 (R u4 Z341 4) 40),Z3801,Z7439,(R u40 (R u4 Z341 4) 40)⟩,⟨(R u86 Z1116 86),(R Z4958 u91 91),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5745 u103 103),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u53 Z2820 53),(R Z6913 u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z560 4),Z4190,(R Z7593 u110 110),(R u4 Z560 4)⟩,⟨Z1299,Z5229,Z1299,Z1299⟩,⟨Z2224,Z6114,Z2224,Z2224⟩,⟨(R u121 Z3039 121),Z7051,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z713,(R Z4366 u91 91),Z7715,Z713⟩,⟨(R u78 Z1532 78),Z5391,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2419,(R Z6492 u64 64),Z2419,Z2419⟩,⟨Z3337,Z7186,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3616,Z7330,(R u68 Z171 68)⟩,⟨Z966,Z4641,Z966,Z966⟩,⟨Z1799,Z5572,Z1799,Z1799⟩,⟨(R u53 Z2725 53),Z6816,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3868,Z7458,(R u1 Z392 1)⟩,⟨Z1135,Z4993,Z1135,Z1135⟩,⟨(R u48 (R u40 Z2041 40) 48),Z5826,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z2894,Z6941,Z2894,Z2894⟩⟩,⟨⟨Z613,Z4236,(R Z7628 u110 110),Z613⟩,⟨Z1328,(R Z5267 u103 103),Z1328,Z1328⟩,⟨(R u48 Z2247 48),(R Z6232 u64 64),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3105,Z7083,Z3105,Z3105⟩⟩,⟨⟨Z732,Z4406,(R Z7744 u110 110),Z732⟩,⟨(R u32 Z1562 32),(R Z5425 u91 91),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u48 Z2461 48),(R Z6566 u64 64),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3384,Z7204,Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3412,Z7216,(R u1 Z9 1)⟩,⟨Z737,Z4418,(R Z7759 u110 110),Z737⟩,⟨Z1567,(R (R Z5443 u91 91) u103 103),Z1567,Z1567⟩,⟨(R u48 (R u40 Z2472 40) 48),(R Z6598 u64 64),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩⟩,⟨⟨(R u1 Z176 1),Z3633,Z7351,(R u1 Z176 1)⟩,⟨(R u4 Z973 4),Z4647,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1816 u103 103),Z5579,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2731 53),Z6827,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3877,(R Z7470 u110 110),(R u65 Z421 65)⟩,⟨Z1153,(R Z5003 u103 103),Z1153,Z1153⟩,⟨(R u48 (R u40 Z2050 40) 48),Z5833,(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R Z2906 u104 104),Z6948,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z621 u14 14),Z4246,Z7633,(R Z621 u14 14)⟩,⟨(R Z1340 u122 122),Z5288,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u124 Z2278 124),Z6288,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7093,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3462,Z7236,(R u65 Z28 65)⟩,⟨Z753,Z4498,(R Z7791 u110 110),Z753⟩,⟨(R Z1605 u91 91),(R Z5477 u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2602,Z6682,Z2602,Z2602⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3718,Z7399,(R (R Z253 u14 14) u22 22)⟩,⟨(R u68 Z1012 68),Z4714,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1860 68),Z5679,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2750 117),(R Z6868 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u106 (R u78 Z473 78) 106),Z4058,(R Z7500 u64 64),(R u106 (R u78 Z473 78) 106)⟩,⟨Z1182,Z5045,Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z5966,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2929 57),Z6992,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z641,Z4294,Z7655,Z641⟩,⟨(R u124 Z1435 124),(R Z5326 u91 91),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2342 u110 110),Z6350,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R Z3232 u64 64),Z7126,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3546,Z7263,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u65 Z840 65),(R Z4530 u103 103),(R (R Z7829 u64 64) u110 110),(R u65 Z840 65)⟩,⟨Z1659,(R Z5508 u91 91),Z1659,Z1659⟩,⟨Z2665,Z6734,Z2665,Z2665⟩⟩,⟨⟨Z315,Z3763,Z7425,Z315⟩,⟨(R u117 Z1065 117),(R Z4941 u103 103),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u40 Z1928 40),(R Z5721 u103 103),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6900 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R Z540 u91 91),Z4104,Z7576,(R Z540 u91 91)⟩,⟨(R u57 Z1242 57),(R Z5210 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z6058,Z2207,Z2207⟩,⟨(R u57 Z3010 57),(R Z7031 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4338 u91 91),(R Z7693 u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1496,Z5361,Z1496,Z1496⟩,⟨(R u48 Z2408 48),(R Z6434 u110 110),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3263,(R Z7166 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3586,(R Z7292 u64 64),(R u68 Z160 68)⟩,⟨(R u86 Z903 86),Z4614,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u106 Z1746 106),Z5551,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u124 Z2701 124),Z6781,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u40 (R u4 Z352 4) 40),Z3828,Z7444,(R u40 (R u4 Z352 4) 40)⟩,⟨(R u86 Z1121 86),(R Z4965 u91 91),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u40 Z1984 40),Z5792,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u117 Z2836 117),Z6920,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4206,Z7598,(R u68 Z574 68)⟩,⟨Z1310,(R Z5247 u103 103),Z1310,Z1310⟩,⟨Z2232,Z6162,Z2232,Z2232⟩,⟨(R u124 Z3087 124),Z7070,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z718,(R Z4378 u103 103),(R (R Z7729 u64 64) u110 110),Z718⟩,⟨(R u78 Z1545 78),Z5404,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2443,(R Z6518 u110 110),Z2443,Z2443⟩,⟨Z3353,Z7191,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3418,Z7220,(R u1 Z14 1)⟩,⟨Z741,(R Z4471 u103 103),(R (R Z7765 u64 64) u110 110),Z741⟩,⟨Z1571,(R Z5450 u91 91),Z1571,Z1571⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6614 u110 110),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u65 Z202 65),Z3641,Z7367,(R u65 Z202 65)⟩,⟨(R u4 Z982 4),Z4678,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u40 (R u4 Z1825 4) 40),Z5586,(R u40 (R u4 Z1825 4) 40),(R u40 (R u4 Z1825 4) 40)⟩,⟨(R u117 Z2737 117),Z6837,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3881,(R Z7479 u110 110),(R u65 Z428 65)⟩,⟨Z1160,(R Z5010 u103 103),Z1160,Z1160⟩,⟨(R u57 Z2097 57),Z5855,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2910 u104 104),Z6968,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u78 Z627 78),(R Z4254 u91 91),(R Z7639 u110 110),(R u78 Z627 78)⟩,⟨Z1358,Z5302,Z1358,Z1358⟩,⟨Z2299,Z6306,Z2299,Z2299⟩,⟨Z3158,Z7107,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3489,(R Z7244 u110 110),(R u65 Z32 65)⟩,⟨Z757,Z4507,Z7801,Z757⟩,⟨(R u32 Z1611 32),(R Z5483 u91 91),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2611 u122 122),(R Z6692 u110 110),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u86 Z264 86),Z3726,Z7403,(R u86 Z264 86)⟩,⟨Z1023,Z4730,Z1023,Z1023⟩,⟨(R u53 Z1879 53),Z5686,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2754 53),(R Z6878 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u106 Z482 106),Z4068,(R Z7518 u110 110),(R u106 Z482 106)⟩,⟨(R u32 Z1202 32),Z5052,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u106 Z2177 106),Z6002,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z2938 121),(R Z7000 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4299,Z7665,(R u78 Z680 78)⟩,⟨Z1450,Z5332,Z1450,Z1450⟩,⟨Z2347,Z6374,Z2347,Z2347⟩,⟨Z3237,Z7134,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3563,(R Z7274 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u65 Z851 65),(R Z4538 u103 103),(R Z7843 u110 110),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),Z5526,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,Z6746,Z2670,Z2670⟩⟩,⟨⟨(R Z330 u103 103),Z3786,(R Z7430 u110 110),(R Z330 u103 103)⟩,⟨(R u86 Z1104 86),Z4948,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1942,(R Z5728 u103 103),Z1942,Z1942⟩,⟨(R u53 Z2807 53),Z6904,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z545 u91 91),Z4108,Z7580,(R Z545 u91 91)⟩,⟨(R u121 Z1268 121),(R Z5218 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2215,Z6074,Z2215,Z2215⟩,⟨(R u57 Z3014 57),(R Z7036 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z706,(R Z4353 u91 91),Z7700,Z706⟩,⟨Z1500,(R Z5369 u103 103),Z1500,Z1500⟩,⟨Z2412,Z6450,Z2412,Z2412⟩,⟨(R u124 Z3301 124),(R Z7171 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3594,Z7296,(R u68 Z164 68)⟩,⟨Z935,Z4626,Z935,Z935⟩,⟨Z1761,Z5557,Z1761,Z1761⟩,⟨(R u124 Z2709 124),(R Z6789 u110 110),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u68 Z366 68),Z3835,Z7450,(R u68 Z366 68)⟩,⟨(R u86 Z1125 86),Z4971,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u40 Z2031 40),Z5805,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z2859,Z6933,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z583 68),Z4218,(R Z7611 u64 64),(R u68 Z583 68)⟩,⟨Z1316,Z5254,Z1316,Z1316⟩,⟨Z2236,Z6182,Z2236,Z2236⟩,⟨(R u124 Z3097 124),Z7074,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z722,Z4390,Z7733,Z722⟩,⟨(R u32 Z1555 32),Z5411,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2450 u112 112),(R Z6530 u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3372,Z7195,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3425,(R Z7226 u64 64),(R u65 Z20 65)⟩,⟨Z745,Z4479,(R Z7772 u110 110),Z745⟩,⟨Z1594,(R (R Z5456 u91 91) u103 103),Z1594,Z1594⟩,⟨Z2560,(R Z6628 u64 64),Z2560,Z2560⟩⟩,⟨⟨(R u65 Z212 65),Z3675,(R Z7379 u110 110),(R u65 Z212 65)⟩,⟨(R u4 Z989 4),Z4692,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1834 4),(R Z5658 u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2741 117),Z6846,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z440,Z3885,(R Z7483 u110 110),Z440⟩,⟨Z1165,Z5027,Z1165,Z1165⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5862,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z2917 57),Z6973,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4268,Z7643,(R u78 Z632 78)⟩,⟨Z1367,Z5312,Z1367,Z1367⟩,⟨Z2318,Z6318,Z2318,Z2318⟩,⟨(R Z3181 u64 64),(R Z7114 u110 110),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3498,Z7248,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u48 (R u32 Z768 32) 48),Z4511,(R (R Z7814 u64 64) u110 110),(R u48 (R u32 Z768 32) 48)⟩,⟨(R u32 Z1618 32),(R Z5495 u91 91),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2635,(R Z6706 u64 64),Z2635,Z2635⟩⟩,⟨⟨Z281,Z3737,Z7412,Z281⟩,⟨(R u53 Z1041 53),(R Z4926 u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1891 53),Z5697,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2759 53),(R Z6882 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z500,(R Z4079 u103 103),Z7529,Z500⟩,⟨(R u86 Z1212 86),Z5196,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6022,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u121 Z2942 121),(R Z7008 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4310,Z7679,(R u78 Z686 78)⟩,⟨Z1471,Z5338,Z1471,Z1471⟩,⟨(R u48 Z2362 48),Z6402,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3245,(R Z7141 u110 110),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3572,Z7284,(R u4 Z146 4)⟩,⟨(R Z885 u22 22),(R Z4552 u103 103),(R Z7848 u64 64),(R Z885 u22 22)⟩,⟨Z1706,Z5531,Z1706,Z1706⟩,⟨(R Z2690 u60 60),Z6753,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u4 Z335 4),Z3792,Z7434,(R u4 Z335 4)⟩,⟨(R u86 Z1110 86),(R Z4954 u91 91),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5741 u103 103),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u53 Z2817 53),Z6908,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z554 4),Z4118,(R Z7587 u64 64),(R u4 Z554 4)⟩,⟨(R u121 Z1280 121),(R Z5224 u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2221,(R Z6098 u64 64),Z2221,Z2221⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7043,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z710,(R Z4362 u91 91),(R Z7708 u110 110),Z710⟩,⟨(R u32 Z1513 32),Z5386,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2416,(R Z6478 u110 110),Z2416,Z2416⟩,⟨Z3325,Z7179,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3613,Z7304,(R u68 Z168 68)⟩,⟨Z950,Z4632,Z950,Z950⟩,⟨Z1787,Z5562,Z1787,Z1787⟩,⟨(R u53 Z2722 53),Z6798,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z384 u104 104),Z3854,Z7454,(R Z384 u104 104)⟩,⟨Z1129,Z4977,Z1129,Z1129⟩,⟨(R u40 Z2036 40),Z5813,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z2881 u64 64),Z6937,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4230,Z7625,(R u68 Z590 68)⟩,⟨Z1322,(R Z5260 u103 103),Z1322,Z1322⟩,⟨Z2240,Z6206,Z2240,Z2240⟩,⟨(R u124 (R Z3101 u122 122) 124),Z7079,(R u124 (R Z3101 u122 122) 124),(R u124 (R Z3101 u122 122) 124)⟩⟩,⟨⟨Z728,Z4402,Z7738,Z728⟩,⟨(R u32 Z1559 32),(R (R Z5420 u91 91) u103 103),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u48 (R u40 Z2456 40) 48),(R Z6554 u110 110),(R u48 (R u40 Z2456 40) 48),(R u48 (R u40 Z2456 40) 48)⟩,⟨Z3378,Z7200,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3443,Z7230,(R u65 Z24 65)⟩,⟨Z749,Z4490,(R Z7781 u64 64),Z749⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5463 u91 91) u103 103),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2582,Z6646,Z2582,Z2582⟩⟩,⟨⟨(R u65 Z219 65),Z3689,(R (R Z7394 u64 64) u110 110),(R u65 Z219 65)⟩,⟨(R u68 Z1004 68),Z4704,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u68 Z1848 68),Z5672,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2745 117),(R Z6855 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z3930 u103 103),(R Z7488 u64 64),(R (R Z465 u14 14) u42 42)⟩,⟨Z1178,Z5032,Z1178,Z1178⟩,⟨(R u121 Z2121 121),Z5923,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2922 57),Z6983,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z637,Z4282,Z7650,Z637⟩,⟨(R u32 Z1399 32),(R Z5321 u91 91),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2332,Z6338,Z2332,Z2332⟩,⟨(R Z3206 u122 122),Z7118,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3538,Z7255,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u78 Z786 78),(R Z4521 u103 103),Z7824,(R u78 Z786 78)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5501 u91 91),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2660,Z6716,Z2660,Z2660⟩⟩,⟨⟨Z303,Z3756,Z7421,Z303⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4936,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1914 117),Z5703,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2782 117),Z6887,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z515,Z4092,(R Z7566 u64 64),Z515⟩,⟨(R u86 Z1224 86),Z5204,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2196,Z6034,Z2196,Z2196⟩,⟨(R u57 Z2951 57),(R Z7021 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4322 u91 91),Z7685,(R u78 Z695 78)⟩,⟨Z1479,Z5355,Z1479,Z1479⟩,⟨(R u48 Z2404 48),Z6416,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3258,(R Z7151 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3578,(R Z7288 u110 110),(R u4 Z156 4)⟩,⟨(R u86 Z895 86),Z4600,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R Z1736 u42 42),(R Z5537 u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u124 Z2694 124),(R Z6763 u64 64),(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u4 Z345 4),Z3806,(R Z7440 u110 110),(R u4 Z345 4)⟩,⟨(R u86 Z1117 86),(R Z4960 u91 91),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R Z1975 u110 110),(R Z5748 u103 103),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u53 Z2821 53),Z6914,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4194 u91 91),Z7594,(R u4 Z561 4)⟩,⟨Z1300,Z5230,Z1300,Z1300⟩,⟨Z2225,Z6126,Z2225,Z2225⟩,⟨(R u124 Z3083 124),Z7066,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z714,(R Z4367 u91 91),Z7716,Z714⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5392,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2420,Z6494,Z2420,Z2420⟩,⟨Z3339,(R Z7187 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3617,Z7332,(R u68 Z172 68)⟩,⟨(R Z967 u91 91),Z4642,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1805,Z5573,Z1805,Z1805⟩,⟨(R u53 Z2726 53),Z6818,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3873,Z7459,(R u1 Z398 1)⟩,⟨Z1136,Z4994,Z1136,Z1136⟩,⟨(R u40 Z2042 40),Z5827,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z2896,(R Z6942 u110 110),Z2896,Z2896⟩⟩,⟨⟨Z615,Z4237,(R (R Z7629 u64 64) u110 110),Z615⟩,⟨(R Z1336 u122 122),Z5277,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u48 Z2249 48),Z6234,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7084,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z733,Z4407,Z7746,Z733⟩,⟨(R u32 Z1563 32),(R Z5426 u91 91),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u48 (R u40 Z2463 40) 48),(R Z6568 u64 64),(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,⟨Z3385,Z7205,Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39045 ok39045)
